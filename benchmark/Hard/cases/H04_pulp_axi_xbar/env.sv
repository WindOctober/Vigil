module h import types::*; (input logic clk_i,rst_ni,select_watch,input logic [1:0] lane,input s_req_t [2:0] s,input m_resp_t [1:0] t);
s_resp_t [2:0] z; m_req_t [1:0] q;
localparam axi_pkg::xbar_rule_32_t [1:0] map='{ '{idx:1,start_addr:32'h2000,end_addr:32'h4000},'{idx:0,start_addr:0,end_addr:32'h2000}};
// s,z are the initiator-facing request/response. q,t are the target-facing pair.
axi_xbar #(.Cfg(cfg),
  .ATOPs(0),
  .rule_t(axi_pkg::xbar_rule_32_t),
  .slv_aw_chan_t(s_aw_chan_t),
  .slv_b_chan_t(s_b_chan_t),
  .slv_ar_chan_t(s_ar_chan_t),
  .slv_r_chan_t(s_r_chan_t),
  .mst_aw_chan_t(m_aw_chan_t),
  .mst_b_chan_t(m_b_chan_t),
  .mst_ar_chan_t(m_ar_chan_t),
  .mst_r_chan_t(m_r_chan_t),
  .slv_req_t(s_req_t),
  .slv_resp_t(s_resp_t),
  .mst_req_t(m_req_t),
  .mst_resp_t(m_resp_t),
  .w_chan_t(s_w_chan_t)) dut(.clk_i,.rst_ni,.slv_ports_req_i(s),
  .slv_ports_resp_o(z),
  .mst_ports_req_o(q),
  .mst_ports_resp_i(t),
  .addr_map_i(map),
  .en_default_mst_port_i('0),
  .default_mst_port_i('0));
function automatic logic legal(s_ar_chan_t a);
 int unsigned bytes,beats,off,total;
 bytes=1<<a.size;
 beats=1+int'(unsigned'(a.len));
 total=bytes*beats;
 off=a.addr[11:0]&~(bytes-1);
 return a.addr<'h4000 && a.size<=3 && a.burst!=3 && (a.burst==1 || beats<=16) && (a.burst!=1 || off+total<=4096) && (a.burst!=2 || ((beats inside {2,4,8,16}) && (a.addr&(bytes-1))==0)) && (!a.lock || ((total&(total-1))==0 && beats<=16 && total<=128 && (a.addr&(total-1))==0)) && (a.cache[1] || !a.cache[3:2]);endfunction
// live is a saturating difference of accepted ARs and RLASTs, NEVER an ordinal modulo N.
// 4 is the demux per-ID limit; both AR and R bypass the spill flops in this profile.
logic [2:0][3:0][2:0] live;logic [2:0][3:0] bad;
for(genvar m=0;m<3;m++)begin:masters
 ro: assume property (@(posedge clk_i) !s[m].aw_valid && !s[m].w_valid);
 reset_ar: assume property (@(posedge clk_i) !rst_ni |-> !s[m].ar_valid);
 address: assume property (@(posedge clk_i) disable iff(!rst_ni) s[m].ar_valid |-> legal(s[m].ar));
 hold_ar: assume property (@(posedge clk_i) disable iff(!rst_ni) s[m].ar_valid && !z[m].ar_ready |=> s[m].ar_valid && $stable(s[m].ar));
`ifndef FINITE_REPLAY
 accept_r: assume property (@(posedge clk_i) (always (rst_ni && z[m].r_valid)) implies (s_eventually s[m].r_ready));
`endif
 for(genvar id=0;id<4;id++)begin:g
 wire push=s[m].ar_valid && z[m].ar_ready && s[m].ar.id==id;
 wire pop=s[m].r_ready && z[m].r_valid && z[m].r.last && z[m].r.id==id;
 always_ff @(posedge clk_i) if(!rst_ni)begin live[m][id]<=0;bad[m][id]<=0;end else begin
 if((push && !pop && live[m][id]==4)||(pop && live[m][id]==0))bad[m][id]<=1;
 else if(push && !pop)live[m][id]<=live[m][id]+1'b1;else if(pop && !push)live[m][id]<=live[m][id]-1'b1;
 end
 safe_count: assert property (@(posedge clk_i) disable iff(!rst_ni) !bad[m][id]);
 end end
logic armed;logic [1:0] wm,wi;logic [2:0] older;
wire [1:0] id_in=s[lane].ar.id;
// Symbolic pick can skip every earlier occurrence. Nothing drives the DUT from this monitor.
wire start=!armed && select_watch && lane<3 && s[lane].ar_valid && z[lane].ar_ready;
wire co_pop=z[lane].r_valid && s[lane].r_ready && z[lane].r.last && z[lane].r.id==id_in;
wire hit=armed && z[wm].r_valid && s[wm].r_ready && z[wm].r.last && z[wm].r.id==wi;
wire done=hit && older==0 && !bad[wm][wi];
always_ff @(posedge clk_i) begin
 if (!rst_ni) begin
   armed<=0; wm<=0; wi<=0; older<=0;
 end else if (start) begin
   armed<=1; wm<=lane; wi<=id_in;
   // Subtract an older RLAST accepted on the same sampling edge. A retirement
   // from an empty queue poisons this (m,id) via bad above, rather than wrapping.
   older<=live[lane][id_in]-(co_pop && live[lane][id_in]!=0);
 end else if (hit) begin
   if (older!=0) older<=older-1'b1;
   else if (done) armed<=0;
 end
end
for(genvar p=0;p<2;p++)begin:slaves
 no_b: assume property (@(posedge clk_i) !t[p].b_valid);
 reset_r: assume property (@(posedge clk_i) !rst_ni |-> !t[p].r_valid);
 hold_r: assume property (@(posedge clk_i) disable iff(!rst_ni) t[p].r_valid && !q[p].r_ready |=> t[p].r_valid && $stable(t[p].r));
`ifndef FINITE_REPLAY
 accept_ar: assume property (@(posedge clk_i) (always (rst_ni && q[p].ar_valid)) implies (s_eventually t[p].ar_ready));
`endif
 for(genvar j=0;j<16;j++)begin:g
 logic [1:0] rd,wr;logic [2:0] count;logic [7:0] len[4];logic excl[4];
 wire push=q[p].ar_valid && t[p].ar_ready && q[p].ar.id==j;
 wire offer=t[p].r_valid && t[p].r.id==j;wire beat=offer && q[p].r_ready;wire pop=beat && t[p].r.last;
 always_ff @(posedge clk_i) if(!rst_ni)begin rd<=0;wr<=0;count<=0;end else begin
 if(beat && !pop)len[rd]<=len[rd]-1'b1;if(pop)rd<=rd+1'b1;
 // Modulo pointers address physical FIFO entries, not occurrence numbers.
 if(push && (count<4 || pop))begin len[wr]<=q[p].ar.len;excl[wr]<=q[p].ar.lock;wr<=wr+1'b1;end
 if(push && !pop && count<4)count<=count+1'b1;if(pop && !push && count!=0)count<=count-1'b1;
 end
 no_overflow: assert property (@(posedge clk_i) disable iff(!rst_ni) count==4 && !pop |-> !push);
 response: assume property (@(posedge clk_i) disable iff(!rst_ni) offer |-> count!=0 && t[p].r.last==(len[rd]==0) && (excl[rd] || t[p].r.resp!=1));
`ifndef FINITE_REPLAY
 fair_id: assume property (@(posedge clk_i) ((rst_ni && count!=0) and (always (s_eventually (!t[p].r_valid || q[p].r_ready)))) implies (s_eventually (!rst_ni || offer)));
`endif
 end end
`ifndef FINITE_REPLAY
 watched_ar_finishes: assert property (@(posedge clk_i) disable iff(!rst_ni) start |-> s_eventually done);
`endif
endmodule

module h import ariane_pkg::*, wt_cache_pkg::*, cut_types::*; (
 input logic clk,rst_n,flush,enable_cache,skip_init,stall,quiet,mem_ack,ret_valid,mbe,
 input amo_req_t amo,input dcache_req_i_t [3:0] cpu,input dcache_rtrn_t ret);
 dcache_req_o_t [3:0] cpu_rsp; dcache_req_t m; logic offer,flush_ack,empty;
 wt_dcache #(.CVA6Cfg(CVA6Cfg),.NumPorts(4),.dcache_req_i_t(dcache_req_i_t),.dcache_req_o_t(dcache_req_o_t),
 .dcache_req_t(dcache_req_t),.dcache_rtrn_t(dcache_rtrn_t)) dut(.clk_i(clk),.rst_ni(rst_n),.enable_i(enable_cache),
 .flush_i(flush),.flush_ack_o(flush_ack),.stall_i(stall),.init_ni(skip_init),.wbuffer_empty_o(empty),.amo_req_i(amo),.mbe_i(mbe),
 .req_ports_i(cpu),.req_ports_o(cpu_rsp),.mem_rtrn_vld_i(ret_valid),.mem_rtrn_i(ret),.mem_data_req_o(offer),.mem_data_ack_i(mem_ack),.mem_data_o(m));
 operational_reset: assume property (@(posedge clk) rst_n |=> rst_n);
 hold_flush: assume property (@(posedge clk) disable iff(!rst_n) flush && !flush_ack |=> flush);
 // quiet is an existential environment phase, not a DUT signal. Finite
 // trailing submissions are legal; held flush must eventually stop ingress.
 fence_phase: assume property (@(posedge clk) disable iff(!rst_n) flush && quiet && !flush_ack |=> quiet);
 for(genvar p=0;p<4;p++) if(p!=2) begin: quiet_port
   // A request already held without grant need not be withdrawn at the fence.
   fence_inputs: assume property (@(posedge clk) disable iff(!rst_n)
     flush && quiet && !flush_ack && (!cpu[p].data_req || cpu_rsp[p].data_gnt) |=> !cpu[p].data_req);
 end
 store_port: assume property (@(posedge clk) disable iff(!rst_n) !cpu[3].tag_valid && !cpu[3].kill_req && (!cpu[3].data_req || (cpu[3].data_we && |cpu[3].data_be)));
 ack_origin: assume property (@(posedge clk) disable iff(!rst_n) !offer |-> !mem_ack);
 localparam N=1<<CVA6Cfg.MEM_TID_WIDTH;
 typedef logic [CVA6Cfg.MEM_TID_WIDTH-1:0] id_t;
 logic [N-1:0] reads,stores,atomics; logic [N-1:0][CVA6Cfg.MEM_TID_WIDTH-1:0] order;
 id_t push_idx,pop_idx; wire take=offer && mem_ack;
 wire lr=ret_valid && ret.rtype==DCACHE_LOAD_ACK, sr=ret_valid && ret.rtype==DCACHE_STORE_ACK, ar=ret_valid && ret.rtype==DCACHE_ATOMIC_ACK;
 wire inv=ret_valid && ret.rtype==DCACHE_INV_REQ;
 logic self_inv_due;logic [CVA6Cfg.DCACHE_INDEX_WIDTH-1:0] amo_index;
 always_ff @(posedge clk or negedge rst_n)
   if(!rst_n)begin self_inv_due<=0;amo_index<=0;end
   else if(take && m.rtype==DCACHE_ATOMIC_REQ)begin self_inv_due<=1;amo_index<=CVA6Cfg.DCACHE_INDEX_WIDTH'(m.paddr);end
   else if(inv || ar)self_inv_due<=0;
 self_invalidate: assume property (@(posedge clk) disable iff(!rst_n)
   !(self_inv_due && ret.inv.all && ret.inv.idx==amo_index) |-> !inv);
 always_ff @(posedge clk or negedge rst_n) begin
   if(!rst_n)begin reads<='0;stores<='0;atomics<='0;push_idx<=0;pop_idx<=0;order<='0;end else begin
    if(lr) reads[ret.tid]<=0; if(sr) begin stores[ret.tid]<=0;pop_idx<=pop_idx+1'b1;end if(ar) atomics[ret.tid]<=0;
    if(take) case(m.rtype)
     DCACHE_LOAD_REQ: reads[m.tid]<=1; DCACHE_ATOMIC_REQ:atomics[m.tid]<=1;
     DCACHE_STORE_REQ: begin stores[m.tid]<=1;order[push_idx]<=m.tid;push_idx<=push_idx+1'b1;end default:;
    endcase
   end
 end
 load_id: assume property (@(posedge clk) disable iff(!rst_n) !reads[ret.tid] |-> !lr);
 store_id: assume property (@(posedge clk) disable iff(!rst_n) !(stores[ret.tid] && ret.tid==order[pop_idx]) |-> !sr);
 atomic_id: assume property (@(posedge clk) disable iff(!rst_n) !atomics[ret.tid] |-> !ar);
 adapter_type: assume property (@(posedge clk) disable iff(!rst_n) ret_valid |-> ret.rtype inside {DCACHE_LOAD_ACK,DCACHE_STORE_ACK,DCACHE_ATOMIC_ACK,DCACHE_INV_REQ});
 no_id_reuse: assert property (@(posedge clk) disable iff(!rst_n) take && m.rtype==DCACHE_STORE_REQ |-> !stores[m.tid]);
`ifndef FINITE_REPLAY
 end_injection: assume property (@(posedge clk) disable iff(!rst_n) flush |-> s_eventually (!flush || quiet));
 memory_service: assume property (@(posedge clk) disable iff(!rst_n) offer |-> s_eventually (!offer || mem_ack));
 for(genvar i=0;i<N;i++) begin: returns
   read_service: assume property (@(posedge clk) disable iff(!rst_n) reads[i] |-> s_eventually (lr && ret.tid==i));
   write_service: assume property (@(posedge clk) disable iff(!rst_n) stores[i] |-> s_eventually (sr && ret.tid==i));
 end
 for(genvar p=0;p<2;p++) begin: translation
   supply_tag: assume property (@(posedge clk) disable iff(!rst_n) cpu_rsp[p].data_gnt |=> s_eventually (cpu[p].tag_valid || cpu[p].kill_req));
 end
 flush_ack_after_request: assert property (@(posedge clk) disable iff(!rst_n) dut.i_wt_dcache_missunit.state_q==3'd0 && flush |-> s_eventually flush_ack);
`endif
endmodule

`include "bp_common_defines.svh"
`include "bp_me_defines.svh"
module h
  import bp_common_pkg::*;
  import bp_me_pkg::*;
  #(parameter bp_params_e bp_params_p = e_bp_test_multicore_8x1_cfg
    `declare_bp_proc_params(bp_params_p)

    // Derived parameters
    , localparam block_size_in_bytes_lp    = (bedrock_block_width_p/8)
    , localparam lg_num_lce_lp             = `BSG_SAFE_CLOG2(num_lce_p)
    , localparam lg_num_cce_lp             = `BSG_SAFE_CLOG2(num_cce_p)
    , localparam lg_block_size_in_bytes_lp = `BSG_SAFE_CLOG2(block_size_in_bytes_lp)
    , localparam num_way_groups_lp         = `BSG_CDIV(cce_way_groups_p, num_cce_p)
    , localparam lg_num_way_groups_lp      = `BSG_SAFE_CLOG2(num_way_groups_lp)
    , localparam inst_ram_addr_width_lp    = `BSG_SAFE_CLOG2(num_cce_instr_ram_els_p)
    , localparam cfg_bus_width_lp          = `bp_cfg_bus_width(vaddr_width_p, hio_width_p, core_id_width_p, cce_id_width_p, lce_id_width_p, did_width_p)

    // maximal number of tag sets stored in the directory for all LCE types
    , localparam max_tag_sets_lp           = `BSG_CDIV(lce_sets_p, num_cce_p)
    , localparam lg_max_tag_sets_lp        = `BSG_SAFE_CLOG2(max_tag_sets_lp)

    // byte offset bits required per bedrock data channel beat
    , localparam lg_bedrock_data_bytes_lp = `BSG_SAFE_CLOG2(bedrock_fill_width_p/8)

    // interface width
    `declare_bp_bedrock_if_widths(paddr_width_p, lce_id_width_p, cce_id_width_p, did_width_p, lce_assoc_p)

    , localparam counter_max_lp = 512
  )
  (input                                            clk_i
   , input                                          reset_i

   // Config channel
   // Fixed CCE identity and coherent-mode configuration for this instance.

   // LCE-CCE Interface
   // BedRock Burst protocol: ready&valid
   , input [lce_req_header_width_lp-1:0]            lce_req_header_i
   , input [bedrock_fill_width_p-1:0]               lce_req_data_i
   , input                                          lce_req_v_i
   , output logic                                   lce_req_ready_and_o

   , input [lce_resp_header_width_lp-1:0]           lce_resp_header_i
   , input [bedrock_fill_width_p-1:0]               lce_resp_data_i
   , input                                          lce_resp_v_i
   , output logic                                   lce_resp_ready_and_o

   , output logic [lce_cmd_header_width_lp-1:0]     lce_cmd_header_o
   , output logic [bedrock_fill_width_p-1:0]        lce_cmd_data_o
   , output logic                                   lce_cmd_v_o
   , input                                          lce_cmd_ready_and_i

   // CCE-MEM Interface
   // BedRock Stream protocol: ready&valid
   , input [mem_rev_header_width_lp-1:0]            mem_rev_header_i
   , input [bedrock_fill_width_p-1:0]               mem_rev_data_i
   , input                                          mem_rev_v_i
   , output logic                                   mem_rev_ready_and_o

   , output logic [mem_fwd_header_width_lp-1:0]     mem_fwd_header_o
   , output logic [bedrock_fill_width_p-1:0]        mem_fwd_data_o
   , output logic                                   mem_fwd_v_o
   , input                                          mem_fwd_ready_and_i
   );

`declare_bp_bedrock_if(paddr_width_p, lce_id_width_p, cce_id_width_p, did_width_p, lce_assoc_p);
`declare_bp_cfg_bus_s(vaddr_width_p, hio_width_p, core_id_width_p, cce_id_width_p, lce_id_width_p, did_width_p);
localparam bp_cfg_bus_s cfg='{cce_mode:e_cce_mode_normal,icache_mode:e_lce_mode_normal,dcache_mode:e_lce_mode_normal,default:'0};
bp_cce_fsm #(.bp_params_p(bp_params_p)) dut(.cfg_bus_i(cfg),.*);
bp_bedrock_lce_req_header_s req;assign req=lce_req_header_i;
wire req_v=lce_req_v_i;wire req_ready=lce_req_ready_and_o;wire req_take=req_v && req_ready;
wire [4:0] req_total=(lce_req_stream_mask_gp[req.msg_type]) ? ((1<<req.size)/(bedrock_fill_width_p/8) > 1 ? (1<<req.size)/(bedrock_fill_width_p/8) : 1) : 1;
logic [4:0] req_beat;wire req_last=req_beat+1==req_total;wire req_end=req_take && req_last;
always_ff @(posedge clk_i) if(reset_i)req_beat<=0;else if(req_take)req_beat<=req_last?0:req_beat+1'b1;
req_hold: assume property (@(posedge clk_i) disable iff(reset_i) req_v && !req_ready |=> req_v && $stable(req) && (!lce_req_stream_mask_gp[req.msg_type] || $stable(lce_req_data_i)));
bp_bedrock_lce_req_header_s req_saved;always_ff @(posedge clk_i) if(req_take)req_saved<=req;
req_packet: assume property (@(posedge clk_i) disable iff(reset_i) req_beat!=0 && req_v |-> req==req_saved);
`ifndef FINITE_REPLAY
req_tail: assume property (@(posedge clk_i) disable iff(reset_i) req_beat!=0 |-> s_eventually req_v);
`endif
bp_bedrock_lce_resp_header_s resp;assign resp=lce_resp_header_i;
wire resp_v=lce_resp_v_i;wire resp_ready=lce_resp_ready_and_o;wire resp_take=resp_v && resp_ready;
wire [4:0] resp_total=(lce_resp_stream_mask_gp[resp.msg_type]) ? ((1<<resp.size)/(bedrock_fill_width_p/8) > 1 ? (1<<resp.size)/(bedrock_fill_width_p/8) : 1) : 1;
logic [4:0] resp_beat;wire resp_last=resp_beat+1==resp_total;wire resp_end=resp_take && resp_last;
always_ff @(posedge clk_i) if(reset_i)resp_beat<=0;else if(resp_take)resp_beat<=resp_last?0:resp_beat+1'b1;
resp_hold: assume property (@(posedge clk_i) disable iff(reset_i) resp_v && !resp_ready |=> resp_v && $stable(resp) && (!lce_resp_stream_mask_gp[resp.msg_type] || $stable(lce_resp_data_i)));
bp_bedrock_lce_resp_header_s resp_saved;always_ff @(posedge clk_i) if(resp_take)resp_saved<=resp;
resp_packet: assume property (@(posedge clk_i) disable iff(reset_i) resp_beat!=0 && resp_v |-> resp==resp_saved);
`ifndef FINITE_REPLAY
resp_tail: assume property (@(posedge clk_i) disable iff(reset_i) resp_beat!=0 |-> s_eventually resp_v);
`endif
bp_bedrock_lce_cmd_header_s cmd;assign cmd=lce_cmd_header_o;
wire cmd_v=lce_cmd_v_o;wire cmd_ready=lce_cmd_ready_and_i;wire cmd_take=cmd_v && cmd_ready;
wire cmd_is_stream=lce_cmd_stream_mask_gp[cmd.msg_type];
wire [4:0] cmd_total=cmd_is_stream ? ((1<<cmd.size)/(bedrock_fill_width_p/8) > 1 ? (1<<cmd.size)/(bedrock_fill_width_p/8) : 1) : 1;
logic [4:0] cmd_beat;wire cmd_last=!cmd_is_stream || (cmd_beat+1==cmd_total);wire cmd_end=cmd_take && cmd_last;
always_ff @(posedge clk_i) if(reset_i)cmd_beat<=0;else if(cmd_take && cmd_is_stream)cmd_beat<=cmd_last?0:cmd_beat+1'b1;
`ifndef FINITE_REPLAY
cmd_drain: assume property (@(posedge clk_i) (always (!(reset_i) && cmd_v)) implies (s_eventually cmd_ready));
`endif
bp_bedrock_mem_rev_header_s rev;assign rev=mem_rev_header_i;
wire rev_v=mem_rev_v_i;wire rev_ready=mem_rev_ready_and_o;wire rev_take=rev_v && rev_ready;
wire [4:0] rev_total=(mem_rev_stream_mask_gp[rev.msg_type]) ? ((1<<rev.size)/(bedrock_fill_width_p/8) > 1 ? (1<<rev.size)/(bedrock_fill_width_p/8) : 1) : 1;
logic [4:0] rev_beat;wire rev_last=rev_beat+1==rev_total;wire rev_end=rev_take && rev_last;
always_ff @(posedge clk_i) if(reset_i)rev_beat<=0;else if(rev_take)rev_beat<=rev_last?0:rev_beat+1'b1;
rev_hold: assume property (@(posedge clk_i) disable iff(reset_i) rev_v && !rev_ready |=> rev_v && $stable(rev) && (!mem_rev_stream_mask_gp[rev.msg_type] || $stable(mem_rev_data_i)));
bp_bedrock_mem_rev_header_s rev_saved;always_ff @(posedge clk_i) if(rev_take)rev_saved<=rev;
rev_packet: assume property (@(posedge clk_i) disable iff(reset_i) rev_beat!=0 && rev_v |-> rev==rev_saved);
`ifndef FINITE_REPLAY
rev_tail: assume property (@(posedge clk_i) disable iff(reset_i) rev_beat!=0 |-> s_eventually rev_v);
`endif
bp_bedrock_mem_fwd_header_s fwd;assign fwd=mem_fwd_header_o;
wire fwd_v=mem_fwd_v_o;wire fwd_ready=mem_fwd_ready_and_i;wire fwd_take=fwd_v && fwd_ready;
wire [4:0] fwd_total=(mem_fwd_stream_mask_gp[fwd.msg_type]) ? ((1<<fwd.size)/(bedrock_fill_width_p/8) > 1 ? (1<<fwd.size)/(bedrock_fill_width_p/8) : 1) : 1;
logic [4:0] fwd_beat;wire fwd_last=fwd_beat+1==fwd_total;wire fwd_end=fwd_take && fwd_last;
always_ff @(posedge clk_i) if(reset_i)fwd_beat<=0;else if(fwd_take)fwd_beat<=fwd_last?0:fwd_beat+1'b1;
`ifndef FINITE_REPLAY
fwd_drain: assume property (@(posedge clk_i) (always (!(reset_i) && fwd_v)) implies (s_eventually fwd_ready));
`endif
reset_idle: assume property (@(posedge clk_i) reset_i |-> !req_v && !resp_v && !rev_v);
localparam CW=$clog2(bedrock_block_width_p/8);
wire req_is_icache = ~req.payload.src_id[0] && (req.payload.src_id < num_core_p*2);
req_form: assume property (@(posedge clk_i) disable iff(reset_i) req_v |-> req.payload.dst_id==cfg.cce_id && req.payload.src_id<num_lce_p && req.size<=CW && req.msg_type.req inside {e_bedrock_req_rd_miss,e_bedrock_req_wr_miss,e_bedrock_req_uc_rd,e_bedrock_req_uc_wr,e_bedrock_req_uc_amo} && (!req_is_icache || (req.msg_type.req inside {e_bedrock_req_rd_miss,e_bedrock_req_uc_rd})) && ((req.msg_type.req inside {e_bedrock_req_wr_miss,e_bedrock_req_rd_miss}) ? (req.size==CW && req.addr>=dram_base_addr_gp && !(|req.addr[paddr_width_p-1:caddr_width_p])) : (((req.addr & ((paddr_width_p'(1) << req.size) - paddr_width_p'(1))) == '0))));
resp_kind: assume property (@(posedge clk_i) disable iff(reset_i) resp_v |-> resp.payload.src_id<num_lce_p && resp.msg_type.resp inside {e_bedrock_resp_inv_ack,e_bedrock_resp_sync_ack,e_bedrock_resp_coh_ack,e_bedrock_resp_wb,e_bedrock_resp_null_wb});
for(genvar i=0;i<num_lce_p;i++)begin:lce
 for(genvar k=0;k<3;k++)begin:kind // INV, SYNC, WB; coherent completions are indexed by way group below.
 wire issue=cmd_end && (k==0 ? cmd.msg_type.cmd==e_bedrock_cmd_inv && cmd.payload.dst_id==i : k==1 ? cmd.msg_type.cmd==e_bedrock_cmd_sync && cmd.payload.dst_id==i : (cmd.msg_type.cmd inside {e_bedrock_cmd_wb,e_bedrock_cmd_st_wb,e_bedrock_cmd_st_tr_wb}) && cmd.payload.dst_id==i);
 wire offer=resp_v && resp.payload.src_id==i && (k==0 ? resp.msg_type.resp==e_bedrock_resp_inv_ack : k==1 ? resp.msg_type.resp==e_bedrock_resp_sync_ack : resp.msg_type.resp inside {e_bedrock_resp_wb,e_bedrock_resp_null_wb});
 logic debt;logic [paddr_width_p-1:0] addr; logic [cce_id_width_p-1:0] dst;
 always_ff @(posedge clk_i) if(reset_i)begin debt<=0;addr<=0;dst<=0;end else begin if(resp_end && offer)debt<=0;if(issue)begin debt<=1;addr<=cmd.addr;dst<=cmd.payload.src_id;end end
 unique_issue: assert property (@(posedge clk_i) disable iff(reset_i) issue |-> !debt || (resp_end && offer));
 match: assume property (@(posedge clk_i) disable iff(reset_i) offer |-> debt && (k==1 || resp.addr==addr) && resp.payload.dst_id==dst && (resp.msg_type.resp!=e_bedrock_resp_wb || resp.size==CW));
`ifndef FINITE_REPLAY
 fair_reply: assume property (@(posedge clk_i) ((!reset_i && debt) and (always (s_eventually (!resp_v || resp_ready)))) implies (s_eventually (reset_i || offer)));
`endif
 end end
// Coherence completions on DIFFERENT lines may overlap for the same LCE.
// The pending array serializes requests with identical (pre-hash) way-group bits.
// Use all source-index bits before hashing; this is at least as discriminating as its index.
wire transfer_cmd=cmd.msg_type.cmd inside {e_bedrock_cmd_tr,e_bedrock_cmd_st_tr,e_bedrock_cmd_st_tr_wb};
wire coh_issue=cmd_end && (transfer_cmd || cmd.msg_type.cmd inside {e_bedrock_cmd_data,e_bedrock_cmd_st_wakeup});
for(genvar g=0;g<(1<<$clog2(cce_way_groups_p));g++)begin:coh
 wire issue=coh_issue && cmd.addr[CW+:$clog2(cce_way_groups_p)]==g;
 wire offer=resp_v && resp.msg_type.resp==e_bedrock_resp_coh_ack && resp.addr[CW+:$clog2(cce_way_groups_p)]==g;
 logic debt;logic [paddr_width_p-1:0] addr;logic [lce_id_width_p-1:0] src;logic [cce_id_width_p-1:0] dst;
 always_ff @(posedge clk_i) if(reset_i)begin debt<=0;addr<=0;src<=0;dst<=0;end else begin
 if(offer && resp_end)debt<=0;if(issue)begin debt<=1;addr<=cmd.addr;src<=transfer_cmd?cmd.payload.target:cmd.payload.dst_id;dst<=cmd.payload.src_id;end end
 unique_coh_issue: assert property (@(posedge clk_i) disable iff(reset_i) issue |-> !debt || (resp_end && offer));
 coh_match: assume property (@(posedge clk_i) disable iff(reset_i) offer |-> debt && resp.addr==addr && resp.payload.src_id==src && resp.payload.dst_id==dst);
`ifndef FINITE_REPLAY
 fair_coh: assume property (@(posedge clk_i) ((!reset_i && debt) and (always (s_eventually (!resp_v || resp_ready)))) implies (s_eventually (reset_i || offer)));
`endif
end
// Memory echoes a complete forward header. Match the oldest identical outstanding packet.
localparam N=dma_noc_max_credits_p+2;logic [N-1:0] pending,older[N];bp_bedrock_mem_fwd_header_s saved[N];
logic [N-1:0] candidates,winner;int free_slot;
always_comb begin free_slot=-1;for(int j=0;j<N;j++)begin if(!pending[j])free_slot=j;candidates[j]=pending[j] && saved[j]==rev;end
 for(int j=0;j<N;j++)winner[j]=candidates[j] && !(|(older[j]&candidates)); end
for(genvar j=0;j<N;j++)begin:mem
 always_ff @(posedge clk_i) if(reset_i)begin saved[j]<='0;older[j]<=0;pending[j]<=0;end else begin
 if(rev_end)begin older[j]<=older[j]&~winner;if(winner[j])pending[j]<=0;end
 if(fwd_end && free_slot==j)begin saved[j]<=fwd;pending[j]<=1;older[j]<=pending & ~(rev_end?winner:'0);end end
`ifndef FINITE_REPLAY
 fair_mem: assume property (@(posedge clk_i) ((!reset_i && pending[j]) and (always (s_eventually (!rev_v || rev_ready)))) implies (s_eventually (reset_i || (rev_v && winner[j]))));
`endif
end
mem_capacity: assert property (@(posedge clk_i) disable iff(reset_i) fwd_end |-> free_slot!=-1);
mem_match: assume property (@(posedge clk_i) disable iff(reset_i) rev_v |-> |winner);
`ifndef FINITE_REPLAY
 invalidation_wave_finishes: assert property (@(posedge clk_i) disable iff(reset_i) dut.phase.emit |-> s_eventually (!dut.phase.emit && !dut.phase.ack));
`endif
endmodule

module phase_obs(input logic emit,ack);endmodule
bind bp_cce_fsm phase_obs phase(.emit(state_r==e_inv_cmd),.ack(state_r==e_inv_ack));

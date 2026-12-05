module h import types::*; (input logic select_watch,
input  logic                  clk_i,
input  logic                  rst_ni,
output logic                  mshr_empty_o,
output logic                  mshr_full_o,
input  logic                  cfg_prefetch_updt_sel_victim_i,
input  logic                  mshr_check_i,
input  hpdcache_req_offset_t  mshr_check_offset_i,
input  hpdcache_nline_t       mshr_check_nline_i,
output logic                  mshr_check_hit_o,
output logic                  mshr_alloc_ready_o,
input  logic                  mshr_alloc_i,
input  logic                  mshr_alloc_cs_i,
input  hpdcache_nline_t       mshr_alloc_nline_i,
output logic                  mshr_alloc_full_o,
output logic                  mshr_alloc_cbuf_full_o,
input  hpdcache_req_tid_t     mshr_alloc_tid_i,
input  hpdcache_req_sid_t     mshr_alloc_sid_i,
input  hpdcache_word_t        mshr_alloc_word_i,
input  hpdcache_way_vector_t  mshr_alloc_victim_way_i,
input  logic                  mshr_alloc_need_rsp_i,
input  logic                  mshr_alloc_is_prefetch_i,
input  logic                  mshr_alloc_wback_i,
input  logic                  mshr_alloc_dirty_i,
input  hpdcache_req_data_t    mshr_alloc_wdata_i,
input  hpdcache_req_be_t      mshr_alloc_be_i,
input  logic                  refill_req_ready_i,
output logic                  refill_req_valid_o,
output logic                  refill_is_error_o,
output logic                  refill_busy_o,
output logic                  refill_updt_sel_victim_o,
output hpdcache_set_t         refill_set_o,
output hpdcache_way_vector_t  refill_way_o,
output hpdcache_dir_entry_t   refill_dir_entry_o,
output logic                  refill_write_dir_o,
output logic                  refill_write_data_o,
output hpdcache_refill_data_t refill_data_o,
output hpdcache_word_t        refill_word_o,
output hpdcache_nline_t       refill_nline_o,
output logic                  refill_updt_rtab_o,
output logic                  inval_check_dir_o,
output logic                  inval_write_dir_o,
output hpdcache_nline_t       inval_nline_o,
input  logic                  inval_hit_i,
output logic                  refill_core_rsp_valid_o,
output hpdcache_rsp_t         refill_core_rsp_o,
input  logic                  mem_req_ready_i,
output logic                  mem_req_valid_o,
output hpdcache_mem_req_t     mem_req_o,
output logic                  mem_resp_ready_o,
input  logic                  mem_resp_valid_i,
input  hpdcache_mem_resp_r_t  mem_resp_i,
input  logic                  mem_resp_inval_i,
input  hpdcache_nline_t       mem_resp_inval_nline_i);
    hpdcache_miss_handler #(
        .HPDcacheCfg                        (Cfg),
        .hpdcache_nline_t                   (hpdcache_nline_t),
        .hpdcache_set_t                     (hpdcache_set_t),
        .hpdcache_tag_t                     (hpdcache_tag_t),
        .hpdcache_word_t                    (hpdcache_word_t),
        .hpdcache_way_vector_t              (hpdcache_way_vector_t),
        .hpdcache_way_t                     (hpdcache_way_t),
        .hpdcache_dir_entry_t               (hpdcache_dir_entry_t),
        .hpdcache_refill_data_t             (hpdcache_access_data_t),
        .hpdcache_req_data_t                (hpdcache_req_data_t),
        .hpdcache_req_be_t                  (hpdcache_req_be_t),
        .hpdcache_req_offset_t              (hpdcache_req_offset_t),
        .hpdcache_req_sid_t                 (hpdcache_req_sid_t),
        .hpdcache_req_tid_t                 (hpdcache_req_tid_t),
        .hpdcache_req_t                     (hpdcache_req_t),
        .hpdcache_rsp_t                     (hpdcache_rsp_t),
        .hpdcache_mem_id_t                  (hpdcache_mem_id_t),
        .hpdcache_mem_req_t                 (hpdcache_mem_req_t),
        .hpdcache_mem_resp_r_t              (hpdcache_mem_resp_r_t)
    ) dut(.*);
wire alloc=mshr_alloc_i && mshr_alloc_ready_o; wire issue=mem_req_valid_o && mem_req_ready_i;
wire data_offer=mem_resp_valid_i && !mem_resp_inval_i; wire take=data_offer && mem_resp_ready_o;
wire [3:0] rid=mem_resp_i.mem_resp_r_id; logic [3:0] remaining[16]; logic burst;logic [3:0] owner;
always_ff @(posedge clk_i) if(!rst_ni) begin burst<=0;owner<=0;end else if(take) begin burst<=!mem_resp_i.mem_resp_r_last;owner<=rid;end
logic st0,eligible; hpdcache_nline_t checked; hpdcache_set_t set0;
always_ff @(posedge clk_i) if(!rst_ni)begin st0<=0;eligible<=0;checked<=0;set0<=0;end else begin
 st0<=mshr_check_i && !alloc;set0<=mshr_check_offset_i >> Cfg.clOffsetWidth;
 eligible<=st0 && set0==hpdcache_set_t'(mshr_check_nline_i) && !mshr_check_hit_o && !mshr_alloc_full_o;
 checked<=mshr_check_nline_i;end
 no_reset_traffic: assume property (@(posedge clk_i) !rst_ni |-> !mshr_alloc_i && !mem_resp_valid_i);
 alloc_slot: assume property (@(posedge clk_i) disable iff(!rst_ni) (!eligible || !mshr_alloc_ready_o || mshr_alloc_full_o) |-> !mshr_alloc_i);
 alloc_fields: assume property (@(posedge clk_i) disable iff(!rst_ni) mshr_alloc_i |-> mshr_alloc_cs_i && checked==mshr_alloc_nline_i && $onehot(mshr_alloc_victim_way_i));
 dirty_space: assume property (@(posedge clk_i) disable iff(!rst_ni) mshr_alloc_cbuf_full_o && mshr_alloc_i |-> !mshr_alloc_dirty_i);
 single_port: assume property (@(posedge clk_i) disable iff(!rst_ni) refill_req_valid_o && refill_req_ready_i |-> !mshr_alloc_i && !mshr_check_i);
 resp_hold: assume property (@(posedge clk_i) disable iff(!rst_ni) mem_resp_valid_i && !mem_resp_ready_o |=> mem_resp_valid_i && $stable(mem_resp_inval_i) && (mem_resp_inval_i ? $stable(mem_resp_inval_nline_i) : $stable(mem_resp_i)));
 burst_order: assume property (@(posedge clk_i) disable iff(!rst_ni) burst && data_offer |-> rid==owner);
 for(genvar j=0;j<16;j++)begin:g
 always_ff @(posedge clk_i) if(!rst_ni) remaining[j]<=0;else begin
 if(take && rid==j)remaining[j]<=remaining[j]-1'b1;
 if(issue && mem_req_o.mem_req_id==j) remaining[j]<=1+mem_req_o.mem_req_len;
 end
 id_unused: assert property (@(posedge clk_i) disable iff(!rst_ni) issue && mem_req_o.mem_req_id==j |-> !remaining[j]);
 legal_beat: assume property (@(posedge clk_i) disable iff(!rst_ni) data_offer && rid==j |-> remaining[j]!=0 && mem_resp_i.mem_resp_r_last==(remaining[j]==1));
`ifndef FINITE_REPLAY
 fair_beat: assume property (@(posedge clk_i) ((rst_ni && remaining[j]!=0) and (always (s_eventually (!mem_resp_valid_i || mem_resp_ready_o)))) implies (s_eventually (!rst_ni || (data_offer && rid==j))));
`endif
 end
 // Follow a single allocation epoch, not an externally unique SID/TID pair.
 // For this build every line fits one refill chunk and the core FIFO is feedthrough.
 logic armed,await_slot,issued_watch,seen_tail,tagged_refill,poison;
 hpdcache_nline_t watched_line; logic [2:0] slot; logic [8:0] watched;
 wire start=!armed && select_watch && dut.mshr_alloc && mshr_alloc_need_rsp_i;
 wire dispatch=await_slot && seen_tail && dut.mshr_ack && dut.mshr_ack_way==slot;
 wire done=armed && !poison && tagged_refill && refill_core_rsp_valid_o && {refill_core_rsp_o.sid,refill_core_rsp_o.tid}==watched;
 always_ff @(posedge clk_i) if(!rst_ni)begin armed<=0;await_slot<=0;issued_watch<=0;watched_line<=0;seen_tail<=0;tagged_refill<=0;poison<=0;slot<=0;watched<=0;end else begin
 if(start)begin armed<=1;await_slot<=1;issued_watch<=0;watched_line<=mshr_alloc_nline_i;seen_tail<=0;poison<=0;slot<=dut.mshr_alloc_way_d;watched<={mshr_alloc_sid_i,mshr_alloc_tid_i};end
 // MISS_REQ_SEND serializes issues: the first accepted read following this allocation
 // must be its line and memory slot. A later equal identifier cannot repair a mismatch.
 if(await_slot && !issued_watch && issue)begin
   issued_watch<=1;
   if(mem_req_o.mem_req_id!=slot || (mem_req_o.mem_req_addr>>Cfg.clOffsetWidth)!=watched_line)poison<=1;
 end
 if(await_slot && issued_watch && take && rid==slot && mem_resp_i.mem_resp_r_last)seen_tail<=1;
 if(await_slot && dut.mshr_alloc && dut.mshr_alloc_way_d==slot)poison<=1;
 if(dispatch)await_slot<=0;
 if(dispatch)tagged_refill<=1; else if(dut.refill_fifo_resp_data_r)tagged_refill<=0;
 if(done)armed<=0;
 end
`ifndef FINITE_REPLAY
 mem_accept: assume property (@(posedge clk_i) (always (rst_ni && mem_req_valid_o)) implies (s_eventually mem_req_ready_i));
 refill_accept: assume property (@(posedge clk_i) (always (rst_ni && refill_req_valid_o)) implies (s_eventually refill_req_ready_i));
 allocated_miss_returns: assert property (@(posedge clk_i) disable iff(!rst_ni) start |-> s_eventually done);
`endif
endmodule

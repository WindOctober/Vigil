module h import ariane_pkg::*,cut_types::*; (input logic clk,rst_n,flush,stop_issue,pick,lane,
 input logic halt,single_step,cache_flush,lsu_ready,no_stores,tlb_busy,amo_done,input exception_t csr_ex,input logic [CVA6Cfg.NrIssuePorts-1:0] alu2,
 input scoreboard_entry_t [CVA6Cfg.NrIssuePorts-1:0] decode,input logic [CVA6Cfg.NrIssuePorts-1:0] dv,ia,input logic [1:0] ca,input bp_resolve_t branch_info,
 input logic [3:0] wb,input logic [3:0][CVA6Cfg.TRANS_ID_BITS-1:0] ids,
 input exception_t [3:0] exceptions,input logic [3:0][CVA6Cfg.XLEN-1:0] data);
 typedef logic [CVA6Cfg.TRANS_ID_BITS-1:0] id_t;
 scoreboard_entry_t [1:0] head;logic [1:0] drop;id_t [1:0] cp;
 localparam I=CVA6Cfg.NrIssuePorts;logic [I-1:0] da,iv;id_t [I-1:0] ip;
 scoreboard #(.CVA6Cfg(CVA6Cfg),.bp_resolve_t(bp_resolve_t),.exception_t(exception_t),.scoreboard_entry_t(scoreboard_entry_t),
 .forwarding_t(forwarding_t),.writeback_t(writeback_t),.rs3_len_t(rs3_len_t)) dut(.clk_i(clk),.rst_ni(rst_n),.flush_i(flush),.flush_unissued_instr_i(stop_issue),
 .decoded_instr_i(decode),.orig_instr_i('0),.decoded_instr_valid_i(dv),.decoded_instr_ack_o(da),.issue_instr_valid_o(iv),.issue_ack_i(ia),
 .commit_ack_i(ca),.commit_instr_o(head),.commit_drop_o(drop),.rvfi_issue_pointer_o(ip),.rvfi_commit_pointer_o(cp),
 .resolved_branch_i(branch_info),.trans_id_i(ids),.wt_valid_i(wb),.wbdata_i(data),.ex_i(exceptions),
 .x_transaction_accepted_i(1'b0),.x_issue_writeback_i(1'b0),.x_id_i('0),.x_we_i(1'b0),.x_rd_i('0));
 // Upper envelope of port eligibility, evaluated by the actual commit RTL.
 // The peer can delay either port; no resource is assumed immediately ready.
 logic [1:0] eligible[2];
 for(genvar best=0;best<2;best++) begin: commit_modes
 amo_resp_t can_amo;always_comb begin can_amo='0;can_amo.ack=best || amo_done;end
 commit_stage #(.CVA6Cfg(CVA6Cfg),.exception_t(exception_t),.scoreboard_entry_t(scoreboard_entry_t)) commit_rule(
 .clk_i(clk),.rst_ni(rst_n),.commit_instr_i(head),.commit_drop_i(drop),.commit_ack_o(eligible[best]),.halt_i(!best && halt),
 .flush_dcache_i(!best && cache_flush),.single_step_i(!best && single_step),.amo_resp_i(can_amo),.csr_rdata_i('0),.csr_exception_i(best ? exception_t'('0) : csr_ex),.commit_lsu_ready_i(best || lsu_ready),
 .no_st_pending_i(best || no_stores),.shared_tlb_flush_busy_i(!best && tlb_busy),.sdtrig_commit_icount_valid_i(1'b0),.sdtrig_commit_icount_nr_instr_i('0),
 .sdtrig_commit_action_i('0),.sdtrig_commit_std_exception_valid_i(1'b0));
 end
 wire [I-1:0] alloc=dv & da & {I{!stop_issue}};
 operational_reset: assume property (@(posedge clk) rst_n |=> rst_n);
 if(I==2) issue_prefix: assume property (@(posedge clk) disable iff(!rst_n) ia[1] |-> ia[0]);
 for(genvar j=0;j<I;j++) begin: ingress
   issue_offer: assume property (@(posedge clk) disable iff(!rst_n) !iv[j] |-> !ia[j]);
   decode_shape: assume property (@(posedge clk) disable iff(!rst_n) dv[j] |-> decode[j].valid==decode[j].ex.valid && !decode[j].is_double_rd_macro_instr &&
       (decode[j].ex.valid || decode[j].fu inside {NONE,LOAD,STORE,ALU,CTRL_FLOW,MULT,CSR,FPU,AES}));
 end
 commit_ports: assume property (@(posedge clk) disable iff(!rst_n) (ca & ~eligible[0])==0 && (!ca[1] || ca[0]));
 // The outstanding FU ticket denotes a physical issued operation. Selective
 // cancellation kills retirement, not that operation; full flush kills both.
 localparam N=CVA6Cfg.NR_SB_ENTRIES;
 logic [N-1:0] owed,live;fu_t owner[N];logic [N-1:0] on_alu2;logic [N-1:0] returned;
 always_comb begin returned='0;for(int p=0;p<4;p++)if(wb[p])returned[ids[p]]=1;end
 always_ff @(posedge clk or negedge rst_n) begin
   if(!rst_n)begin owed<='0;live<='0;end else if(flush)begin owed<='0;live<='0;end else begin
     for(int p=0;p<4;p++)if(wb[p])owed[ids[p]]<=0;
     for(int j=0;j<2;j++)if(ca[j])begin owed[cp[j]]<=0;live[cp[j]]<=0;end
     for(int j=0;j<I;j++)begin
       if(alloc[j])begin live[ip[j]]<=1;owner[ip[j]]<=decode[j].fu;on_alu2[ip[j]]<=CVA6Cfg.SuperscalarEn && alu2[j];owed[ip[j]]<=!decode[j].ex.valid && decode[j].fu!=NONE;end
     end
   end
 end
 function automatic bit routes(fu_t f,bit secondary,int p);
  case(p) FLU_WB:return (f inside {CTRL_FLOW,MULT,CSR,AES}) || (f==ALU && !secondary);STORE_WB:return f==STORE;LOAD_WB:return f==LOAD;
   FPU_WB:return f==FPU || (f==ALU && secondary);default:return 0;endcase
 endfunction
 for(genvar p=0;p<4;p++)begin: writebacks
   wb_origin: assume property (@(posedge clk) disable iff(!rst_n) !(owed[ids[p]] && routes(owner[ids[p]],on_alu2[ids[p]],p)) |-> !wb[p]);
   for(genvar k=0;k<p;k++)begin
     unique_return: assume property (@(posedge clk) disable iff(!rst_n) wb[p] && wb[k] |-> ids[p]!=ids[k]);
   end
 end
 branch_origin: assume property (@(posedge clk) disable iff(!rst_n) !(wb[FLU_WB] && owner[ids[FLU_WB]]==CTRL_FLOW) |-> !branch_info.valid);
 global_stops_issue: assume property (@(posedge clk) disable iff(!rst_n) flush |-> stop_issue);
 mispredict_stops_issue: assume property (@(posedge clk) disable iff(!rst_n) branch_info.is_mispredict |-> stop_issue);
 for(genvar j=0;j<I;j++) begin
   no_overwrite: assert property (@(posedge clk) disable iff(!rst_n) alloc[j] |-> !live[ip[j]]);
 end
 for(genvar s=0;s<N;s++) begin: membership
   residency: assert property (@(posedge clk) disable iff(!rst_n) live[s]==dut.mem_q[s].issued);
 end
 logic used,watch;id_t slot;
 wire sel_lane=CVA6Cfg.SuperscalarEn && lane;
 wire start=pick && !used && alloc[sel_lane];
 wire commits=watch && ((ca[0] && !drop[0] && cp[0]==slot)||(ca[1] && !drop[1] && cp[1]==slot));
 wire squashes=(start && flush) || (watch && !commits && (flush || dut.mem_q[slot].cancelled));
 logic [I-1:0] alias_lane;for(genvar j=0;j<I;j++)assign alias_lane[j]=alloc[j] && ip[j]==slot;
 wire alias_write=watch && |alias_lane;
 always_ff @(posedge clk or negedge rst_n) begin
   if(!rst_n)begin used<=0;watch<=0;slot<=0;end else if(start)begin used<=1;watch<=!flush;slot<=ip[sel_lane];end
   else if(commits || squashes || alias_write)watch<=0; // alias without resolve permanently loses; no later reuse can pass
 end
`ifndef FINITE_REPLAY
 for(genvar s=0;s<N;s++)begin: fu_service
   return_ticket: assume property (@(posedge clk) disable iff(!rst_n) owed[s] |-> s_eventually (returned[s] || flush));
 end
 accept_head: assume property (@(posedge clk) disable iff(!rst_n) eligible[1][0] |-> s_eventually (!eligible[1][0] || ca[0] || flush));
 trap_redirect: assume property (@(posedge clk) disable iff(!rst_n) head[0].valid && head[0].ex.valid && !drop[0] |-> s_eventually (flush || drop[0] || !head[0].valid || !head[0].ex.valid));
 issued_occurrence_resolves: assert property (@(posedge clk) disable iff(!rst_n) start |-> s_eventually (commits || squashes));
`endif
endmodule

module h import pwrmgr_pkg::*; (input logic clk,rst_n,rst_main_n,wake,reset_req,ack,down,
 input logic keep_power,lp_core,lp_io,lp_usb,active_usb,usb_status,clear_req,input pwr_ast_rsp_t ast);
 pwr_ast_req_t en; logic req,down_ack;
 pwrmgr_slow_fsm dut(.clk_i(clk),.rst_ni(rst_n),.rst_main_ni(rst_main_n),.wakeup_i(wake),
   .reset_req_i(reset_req),.req_pwrup_o(req),.ack_pwrup_i(ack),.req_pwrdn_i(down),.ack_pwrdn_o(down_ack),
   .clr_req_i(clear_req),.usb_ip_clk_status_i(usb_status),.main_pd_ni(keep_power),.main_clk_en_i(lp_core),
   .io_clk_en_i(lp_io),.usb_clk_en_lp_i(lp_usb),.usb_clk_en_active_i(active_usb),.ast_i(ast),.ast_o(en));
 wire launch=dut.state_q==SlowPwrStateLowPower && wake;
 logic waking;
 always_ff @(posedge clk or negedge rst_n)
   if(!rst_n) waking<=0; else if(launch) waking<=1; else if(dut.state_q==SlowPwrStateIdle) waking<=0;
 operational_reset: assume property (@(posedge clk) rst_n |=> rst_n);
 quiet_wake: assume property (@(posedge clk) disable iff(!rst_n) (launch || (waking && dut.state_q!=SlowPwrStateIdle)) |-> !reset_req);
 // Model return-to-zero latency: an ack may linger after the request drops.
 ack_origin: assume property (@(posedge clk) disable iff(!rst_n) !req |-> !$rose(ack));
 ack_hold: assume property (@(posedge clk) disable iff(!rst_n) req && ack |=> !req || ack);
 // Main reset is an asynchronous input to the POK capture flop. Its falling
 // edge must respect powered-on stability even between slow-clock samples.
 main_reset_fall: assume property (@(negedge rst_main_n) disable iff(!rst_n) !en.main_pd_n);
 wire [4:0] enable_mask={en.main_pd_n,en.main_pd_n,en.core_clk_en,en.io_clk_en,en.usb_clk_en};
 wire [4:0] response={rst_main_n,ast.main_pok,ast.core_clk_val,ast.io_clk_val,ast.usb_clk_val};
 for(genvar i=0;i<5;i++) begin: services
   stable_on: assume property (@(posedge clk) disable iff(!rst_n) enable_mask[i] && response[i] |=> !enable_mask[i] || response[i]);
`ifndef FINITE_REPLAY
   turn_on: assume property (@(posedge clk) disable iff(!rst_n) enable_mask[i] |-> s_eventually (!enable_mask[i] || response[i]));
`endif
 end
`ifndef FINITE_REPLAY
 ack_service: assume property (@(posedge clk) disable iff(!rst_n) req |-> s_eventually (!req || ack));
 release_stale: assume property (@(posedge clk) disable iff(!rst_n) req && down |-> s_eventually (!req || !down));
 wake_reaches_idle: assert property (@(posedge clk) disable iff(!rst_n) launch |-> s_eventually (dut.state_q==SlowPwrStateIdle));
`endif
endmodule

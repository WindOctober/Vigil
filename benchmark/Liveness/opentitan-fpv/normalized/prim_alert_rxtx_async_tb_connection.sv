module vigil_prim_alert_rxtx_async_tb (
  input clk_i, rst_ni, ping_err_pi, ping_err_ni,
  input [1:0] ping_skew_i,
  input ack_err_pi, ack_err_ni,
  input [1:0] ack_skew_i,
  input alert_err_pi, alert_err_ni,
  input [1:0] alert_skew_i,
  input alert_test_i, alert_req_i,
  input prim_mubi_pkg::mubi4_t init_trig_i,
  input ping_req_i,
  output logic alert_ack_o, alert_state_o, ping_ok_o, integ_fail_o, alert_o
);
  prim_alert_rxtx_async_tb prim_alert_rxtx_async_fpv (.*);
endmodule

bind prim_alert_rxtx_async_tb prim_alert_rxtx_async_assert_fpv u_fpv (.*);
bind vigil_prim_alert_rxtx_async_tb vigil_fpv_environment u_vigil_env (.rst_ni);

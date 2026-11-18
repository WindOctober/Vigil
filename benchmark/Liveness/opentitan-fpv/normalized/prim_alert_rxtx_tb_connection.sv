// Preserve the upward instance name used by the unmodified upstream checker.
module vigil_prim_alert_rxtx_tb (
  input clk_i, rst_ni, ping_err_pi, ping_err_ni, ack_err_pi, ack_err_ni,
  input alert_err_pi, alert_err_ni, alert_test_i, alert_req_i,
  input prim_mubi_pkg::mubi4_t init_trig_i,
  input ping_req_i,
  output logic alert_ack_o, alert_state_o, ping_ok_o, integ_fail_o, alert_o
);
  prim_alert_rxtx_tb prim_alert_rxtx_fpv (.*);
endmodule

bind prim_alert_rxtx_tb prim_alert_rxtx_assert_fpv u_fpv (.*);
bind vigil_prim_alert_rxtx_tb vigil_fpv_environment u_vigil_env (.rst_ni);

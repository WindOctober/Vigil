module vigil_prim_esc_rxtx_tb (
  input clk_i, rst_ni, resp_err_pi, resp_err_ni, esc_err_pi, esc_err_ni,
  input esc_req_i, ping_req_i,
  output logic ping_ok_o, integ_fail_o, esc_req_o
);
  prim_esc_rxtx_tb prim_esc_rxtx_fpv (.*);
endmodule

bind prim_esc_rxtx_tb prim_esc_rxtx_assert_fpv #(.TimeoutCntDw(TimeoutCntDw)) u_fpv (.*);
bind vigil_prim_esc_rxtx_tb vigil_fpv_environment u_vigil_env (.rst_ni);

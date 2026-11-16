// SPDX-License-Identifier: Apache-2.0
// Source: upstream/arb/fpv/br_arb_multi_rr_fpv.jg.tcl, standard task.
// Retain the embedded req_hold_until_grant_a assumptions. The special task
// disables no_deadlock_a and is not the task selected by these cases.
module vigil_br_arb_multi_rr_tcl_environment #(
    parameter int GrantWidth = 1
) (
    input logic clk, rst,
    input logic [GrantWidth-1:0] grant
);
    // This check applies during reset; do not disable it with rst.
    fv_rst_check_grant: assert property (@(posedge clk) rst |-> grant == 'd0);
    // Running samples follow the Tcl reset / deassert_rst startup protocol.
    ResetReleased: assume property (@(posedge clk) !rst);
endmodule

bind br_arb_multi_rr vigil_br_arb_multi_rr_tcl_environment #(
    .GrantWidth($bits(grant))
) u_vigil_tcl_environment (.clk(clk), .rst(rst), .grant(grant));

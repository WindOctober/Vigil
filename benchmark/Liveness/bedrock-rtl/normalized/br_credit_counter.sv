// SPDX-License-Identifier: Apache-2.0
// Source: upstream/credit/fpv/br_credit_counter_fpv.jg.tcl.
// The bounded startup phase is configured in case.json.
module vigil_br_credit_counter_tcl_environment #(
    parameter int MaxValueWidth = 32,
    parameter int ValueWidth = 1,
    parameter logic [MaxValueWidth-1:0] MaxValue = 1
) (
    input logic clk, rst,
    input logic [ValueWidth-1:0] initial_value
);
    initial_value_during_reset: assume property (@(posedge clk)
        rst |-> initial_value <= MaxValue);
    // Running samples follow the Tcl reset / deassert_rst startup protocol.
    ResetReleased: assume property (@(posedge clk) !rst);
endmodule

bind br_credit_counter vigil_br_credit_counter_tcl_environment #(
    .MaxValueWidth(MaxValueWidth), .ValueWidth(ValueWidth), .MaxValue(MaxValue)
) u_vigil_tcl_environment (
    .clk(clk), .rst(rst), .initial_value(initial_value)
);

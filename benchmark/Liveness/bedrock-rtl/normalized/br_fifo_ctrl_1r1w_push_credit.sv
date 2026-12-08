// SPDX-License-Identifier: Apache-2.0
// Source: upstream/fifo/fpv/br_fifo/br_fifo_ctrl_1r1w_push_credit_fpv.jg.tcl.
// The bounded startup phase is configured in case.json.
// Reset checks intentionally have no disable iff.
module vigil_br_fifo_ctrl_1r1w_push_credit_tcl_environment #(
    parameter int MaxCredit = 1,
    parameter int CreditWidth = 1
) (
    input logic clk, rst, push_valid, pop_valid, ram_wr_valid, ram_rd_addr_valid, push_sender_in_reset, ram_rd_data_valid, push_credit,
    input logic [CreditWidth-1:0] credit_initial_push
);
    initial_value_during_reset: assume property (@(posedge clk)
        rst | push_sender_in_reset |->
        (credit_initial_push <= MaxCredit) && $stable(credit_initial_push));
    no_ram_rd_data_valid_during_reset: assume property (@(posedge clk)
        rst | push_sender_in_reset |-> ram_rd_data_valid == 'd0);
    no_push_valid_during_reset: assume property (@(posedge clk)
        rst | push_sender_in_reset |-> push_valid == 'd0);
    fv_rst_check_push_credit: assert property (@(posedge clk)
        rst | push_sender_in_reset |-> push_credit == 'd0);
    fv_rst_check_pop_valid: assert property (@(posedge clk)
        rst | push_sender_in_reset |-> pop_valid == 'd0);
    fv_rst_check_ram_wr_valid: assert property (@(posedge clk)
        rst | push_sender_in_reset |-> ram_wr_valid == 'd0);
    fv_rst_check_ram_rd_addr_valid: assert property (@(posedge clk)
        rst | push_sender_in_reset |-> ram_rd_addr_valid == 'd0);
    // Running phase follows the Tcl reset / deassert_rst startup protocol;
    // hold rst deasserted continuously so inter-sample glitches cannot trigger
    // asynchronous disable-iff clauses without clocking synchronous reset.
    always_comb ResetReleased: assume (rst === 1'b0);
endmodule

bind br_fifo_ctrl_1r1w_push_credit vigil_br_fifo_ctrl_1r1w_push_credit_tcl_environment #(
    .MaxCredit(MaxCredit), .CreditWidth(CreditWidth)
) u_vigil_tcl_environment (
    .clk(clk),
    .rst(rst),
    .push_valid(push_valid),
    .pop_valid(pop_valid),
    .ram_wr_valid(ram_wr_valid),
    .ram_rd_addr_valid(ram_rd_addr_valid),
    .push_sender_in_reset(push_sender_in_reset),
    .ram_rd_data_valid(ram_rd_data_valid),
    .push_credit(push_credit),
    .credit_initial_push(credit_initial_push)
);

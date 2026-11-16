// SPDX-License-Identifier: Apache-2.0
// Source: upstream/fifo/fpv/br_fifo/br_fifo_flops_push_credit_fpv.jg.tcl.
// Bounded startup is configured in case.json.
// Reset checks intentionally have no disable iff.
module vigil_br_fifo_flops_push_credit_tcl_environment #(
    parameter int MaxCredit = 1,
    parameter int CreditWidth = 1,
    parameter int Depth = 2, Width = 1, RamDepth = 2,
    parameter int FlopRamDepthTiles = 1, FlopRamWidthTiles = 1
) (
    input logic clk, rst, push_valid, pop_valid, push_sender_in_reset, ram_rd_data_valid, push_credit,
    input logic [CreditWidth-1:0] credit_initial_push,
    input logic [$clog2(Width)-1:0] magic_bit_index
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
    // Running samples follow the Tcl reset / deassert_rst startup protocol.
    ResetReleased: assume property (@(posedge clk) !rst);
    wire ram_invariant_disable = rst || push_sender_in_reset;
    `define VIG_RAM_HOST br_fifo_flops_push_credit
    `include "br_ram_invariant.svh"
    `undef VIG_RAM_HOST
endmodule

bind br_fifo_flops_push_credit vigil_br_fifo_flops_push_credit_tcl_environment #(
    .MaxCredit(MaxCredit), .CreditWidth(CreditWidth),
    .Depth(Depth), .Width(Width), .RamDepth(RamDepth),
    .FlopRamDepthTiles(FlopRamDepthTiles), .FlopRamWidthTiles(FlopRamWidthTiles)
) u_vigil_tcl_environment (
    .clk(clk),
    .rst(rst),
    .push_valid(push_valid),
    .pop_valid(pop_valid),
    .push_sender_in_reset(push_sender_in_reset),
    .ram_rd_data_valid(ram_rd_data_valid),
    .push_credit(push_credit),
    .credit_initial_push(credit_initial_push),
    .magic_bit_index(monitor.magic_bit_index)
);

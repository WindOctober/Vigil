// SPDX-License-Identifier: Apache-2.0
// Source: upstream/fifo/fpv/br_fifo/br_fifo_flops_fpv.jg.tcl.
// Clocked startup is configured in case.json.
// Reset checks intentionally have no disable iff.
module vigil_br_fifo_flops_tcl_environment #(
    parameter int Depth = 2, Width = 1, RamDepth = 2,
    parameter int FlopRamDepthTiles = 1, FlopRamWidthTiles = 1
) (
    input logic clk, rst, push_valid, pop_valid,
    input logic [$clog2(Width)-1:0] magic_bit_index
);
    no_push_valid_during_reset: assume property (@(posedge clk)
        rst |-> push_valid == 'd0);
    fv_rst_check_pop_valid: assert property (@(posedge clk)
        rst |-> pop_valid == 'd0);
    // Running samples follow the Tcl reset / deassert_rst startup protocol.
    ResetReleased: assume property (@(posedge clk) !rst);
    wire ram_invariant_disable = rst;
    `define VIG_RAM_HOST br_fifo_flops
    `include "br_ram_invariant.svh"
    `undef VIG_RAM_HOST
endmodule

bind br_fifo_flops vigil_br_fifo_flops_tcl_environment #(
    .Depth(Depth), .Width(Width), .RamDepth(RamDepth),
    .FlopRamDepthTiles(FlopRamDepthTiles), .FlopRamWidthTiles(FlopRamWidthTiles)
) u_vigil_tcl_environment (
    .clk(clk),
    .rst(rst),
    .push_valid(push_valid),
    .pop_valid(pop_valid),
    .magic_bit_index(monitor.magic_bit_index)
);

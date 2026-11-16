// SPDX-License-Identifier: Apache-2.0
// Source: upstream/fifo/fpv/br_fifo/br_fifo_ctrl_1r1w_fpv.jg.tcl.
// Clocked startup is configured in case.json.
// Reset checks intentionally have no disable iff.
module vigil_br_fifo_ctrl_1r1w_tcl_environment (
    input logic clk, rst, push_valid, pop_valid, ram_wr_valid, ram_rd_addr_valid
);
    no_push_valid_during_reset: assume property (@(posedge clk)
        rst |-> push_valid == 'd0);
    fv_rst_check_pop_valid: assert property (@(posedge clk)
        rst |-> pop_valid == 'd0);
    fv_rst_check_ram_wr_valid: assert property (@(posedge clk)
        rst |-> ram_wr_valid == 'd0);
    fv_rst_check_ram_rd_addr_valid: assert property (@(posedge clk)
        rst |-> ram_rd_addr_valid == 'd0);
    // Running samples follow the Tcl reset / deassert_rst startup protocol.
    ResetReleased: assume property (@(posedge clk) !rst);
endmodule

bind br_fifo_ctrl_1r1w vigil_br_fifo_ctrl_1r1w_tcl_environment u_vigil_tcl_environment (
    .clk(clk),
    .rst(rst),
    .push_valid(push_valid),
    .pop_valid(pop_valid),
    .ram_wr_valid(ram_wr_valid),
    .ram_rd_addr_valid(ram_rd_addr_valid)
);

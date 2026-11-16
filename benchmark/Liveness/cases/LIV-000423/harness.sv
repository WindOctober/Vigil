// Implements the environment documented beside FORMAL_DUMMY_FAIR_RECURRENCE.
module ibex_dummy_instr_harness(input logic clk_i, rst_ni, service);
    always_comb ResetReleased: assume (rst_ni === 1'b1);
    ibex_dummy_instr dut (
        .clk_i(clk_i), .rst_ni(rst_ni),
        .dummy_instr_en_i(rst_ni), .dummy_instr_mask_i(3'd7),
        .dummy_instr_seed_en_i(1'b0), .dummy_instr_seed_i(32'd0),
        .dummy_instr_16regs_i(1'b0), .insert_hold_i(1'b0),
        .fetch_valid_i(service), .id_in_ready_i(service),
        .insert_dummy_instr_o(), .dummy_instr_data_o()
    );
endmodule

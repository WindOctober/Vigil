// SPDX-License-Identifier: Apache-2.0
// Source: upstream/fifo/fpv/br_ram_invariant.tcl.
// Included in a bound FIFO environment; VIG_RAM_HOST selects its enclosing DUT.
// RamDepth is the DUT's elaborated value, identical to the Tcl calculation.
localparam int TileDepth = (RamDepth + FlopRamDepthTiles - 1) / FlopRamDepthTiles;
localparam int TileWidth = (Width + FlopRamWidthTiles - 1) / FlopRamWidthTiles;
localparam int InvariantDepth = (Depth > RamDepth) ? Depth : RamDepth;
wire [InvariantDepth-1:0] magic_column;

for (genvar r = 0; r < FlopRamDepthTiles; r++) begin : ram_rows
    for (genvar c = 0; c < FlopRamWidthTiles; c++) begin : ram_columns
        for (genvar d = 0; d < TileDepth; d++) begin : ram_words
            // Expand the Tcl whole-array zero comparison into per-word constraints.
            // This is a sampled reset-release assumption, not a storage assignment.
            init_ram_to_0: assume property (@(posedge clk)
                $fell(rst) |->
                `VIG_RAM_HOST.br_ram_flops.gen_row[r].gen_col[c].br_ram_flops_tile.mem[d] == '0);
        end
    end
end
// Whole-signal combinational drivers avoid partial-net writes in the adapter.
for (genvar d = 0; d < InvariantDepth; d++) begin : magic_words
    wire color;
    wire [d:0] prefix;
    if (d < RamDepth) begin : retained
        for (genvar k = 0; k < FlopRamWidthTiles * TileWidth; k++) begin : terms
            localparam int C = k / TileWidth;
            localparam int B = k % TileWidth;
            wire selected_bit =
                ((magic_bit_index / TileWidth) == C && (magic_bit_index % TileWidth) == B) ?
                `VIG_RAM_HOST.br_ram_flops.gen_row[d/TileDepth].gen_col[C].br_ram_flops_tile.mem[d%TileDepth][0][B] : 1'b0;
            wire combined;
            if (k == 0) assign combined = selected_bit;
            else assign combined = terms[k-1].combined | selected_bit;
        end
        assign color = terms[FlopRamWidthTiles*TileWidth-1].combined;
    end else begin : unused_word
        assign color = 1'b0;
    end
    if (d == 0) assign prefix = color;
    else assign prefix = {color, magic_words[d-1].prefix};
end
assign magic_column = magic_words[InvariantDepth-1].prefix;

// A proof obligation, never an assumed invariant.
fv_invariant_at_most_two_ones: assert property (@(posedge clk)
    !(ram_invariant_disable) |-> $countones(magic_column) <= 2);

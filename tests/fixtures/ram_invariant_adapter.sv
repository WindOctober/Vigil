// A constant tiled memory isolates the imported Tcl-to-SVA adapter from FIFO RTL.
module br_fifo_flops #(
    parameter int Depth = 6, Width = 6, RamDepth = 6,
    parameter int FlopRamDepthTiles = 2, FlopRamWidthTiles = 2,
    parameter logic [5:0][5:0] Contents = '0
) (input logic clk, rst, input logic [2:0] index);
    wire push_valid = 1'b0;
    wire pop_valid = 1'b0;
    if (1) begin : monitor
        wire [2:0] magic_bit_index = index;
    end
    if (1) begin : br_ram_flops
        for (genvar r = 0; r < 2; r++) begin : gen_row
            for (genvar c = 0; c < 2; c++) begin : gen_col
                if (1) begin : br_ram_flops_tile
                    localparam logic [0:0][2:0] mem[3] = '{
                        Contents[r*3][c*3+:3],
                        Contents[r*3+1][c*3+:3],
                        Contents[r*3+2][c*3+:3]
                    };
                end
            end
        end
    end
endmodule

module lowering_structure #(
  parameter int W = 8
) (
  input logic clk,
  input logic rst_n,
  input logic valid,
  input logic signed [W:1] data,
  output logic [W-1:0] q,
  output wire [W-1:0] swapped,
  output wire [15:0] selected
);
  timeunit 10ps;
  timeprecision 1ps;
  localparam logic [7:0] LUT [2:0] = '{8'h12, 8'h34, 8'h56};
  localparam logic [69:0] START = {2'bxz, 64'hfedcba9876543210, 4'bz10x};
  logic [69:0] marker = START;
  wire signed [W:1] shifted = data >>> 2;
  wire active = valid & rst_n;
  assign swapped = {<<4{data}};
  assign selected = {>>{LUT with [2:1]}};

  function automatic logic [W-1:0] step(input logic [W-1:0] current);
    logic [W-1:0] result;
    result = current;
    result ^= W'(3);
    return result;
  endfunction

  always_ff @(posedge clk or negedge rst_n) begin : reg_update
    if (!rst_n) q <= '0;
    else if (active) q <= step(data);
  end

  logic choice;
  always_comb begin
    unique casez (data)
      8'b1???????: choice = 1;
      default: choice = 0;
    endcase
  end

  Past_A: assert property (@(posedge clk) disable iff (!rst_n)
    valid |=> $past(data, 2, valid) == data)
    else $error("past mismatch at %0t", $time);
  Live_A: assert property (@(posedge clk) disable iff (!rst_n)
    s_eventually active);
  initial begin
    Init_A: assert (marker[69] === 1'bx) else $error("initial value lost");
  end
endmodule

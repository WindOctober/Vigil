module index_and_ranges (
  input  logic        clk_i,
  input  logic        rst_ni,
  input  logic [31:0] word_i,
  input  logic [4:0]  bit_index_i,
  input  logic [4:0]  base_i,
  input  logic        write_enable_i,
  input  logic        write_value_i,
  output logic        selected_bit_o,
  output logic [7:0]  fixed_range_o,
  output logic [3:0]  indexed_range_o,
  output logic [31:0] bits_q
);
  // Dynamic selects carry index edges; fixed selects retain exact ranges.
  assign selected_bit_o  = word_i[bit_index_i];
  assign fixed_range_o   = word_i[15:8];
  assign indexed_range_o = word_i[base_i +: 4];

  // Only the selected bit changes; all other bits hold.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni)
      bits_q <= '0;
    else if (write_enable_i)
      bits_q[bit_index_i] <= write_value_i;
  end
endmodule

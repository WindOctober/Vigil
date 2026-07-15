module procedural_lvalue_overlap_unsupported (
  input  logic       clk_i,
  input  logic [1:0] comb_i,
  input  logic [1:0] seq_i,
  output logic       comb_o,
  output logic       seq_o
);
  always_comb begin : p_blocking_overlap
    {comb_o, comb_o} = comb_i;
  end

  always_ff @(posedge clk_i) begin : p_nba_overlap
    {seq_o, seq_o} <= seq_i;
  end
endmodule

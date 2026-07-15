module nba_old_state (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic [7:0] data_i,
  output logic [7:0] first_q,
  output logic [7:0] second_q
);
  // Both right-hand sides use the state sampled before the clock event.
  // Expected lowering:
  //   first_q'  = data_i
  //   second_q' = first_q
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      first_q  <= '0;
      second_q <= '0;
    end else begin
      first_q  <= data_i;
      second_q <= first_q;
    end
  end
endmodule

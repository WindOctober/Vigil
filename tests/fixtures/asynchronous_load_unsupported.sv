module asynchronous_load_unsupported (
  input  logic clk_i,
  input  logic load_i,
  input  logic data_i,
  output logic q_o
);
  always_ff @(posedge clk_i or posedge load_i) begin
    if (load_i)
      q_o <= data_i;
    else
      q_o <= ~q_o;
  end
endmodule

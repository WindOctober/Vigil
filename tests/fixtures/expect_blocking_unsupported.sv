module expect_blocking_unsupported (
  input  logic clk_i,
  input  logic data_i,
  output logic done_o
);
  initial begin : p_expect
    Wait_E: expect (@(posedge clk_i) data_i);
    done_o = 1'b1;
  end
endmodule

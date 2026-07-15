module always_star_no_read_unsupported (
  output logic q_o
);
  always @* begin : p_no_read
    q_o = 1'b1;
  end
endmodule

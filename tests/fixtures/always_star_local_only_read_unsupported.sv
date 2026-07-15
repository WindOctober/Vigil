module always_star_local_only_read_unsupported (
  output logic q_o
);
  always @* begin : p_local_only
    automatic logic local_value;
    local_value = 1'b1;
    q_o = local_value;
  end
endmodule

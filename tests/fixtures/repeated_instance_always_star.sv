module repeated_instance_always_star_child (
  input  logic data_i,
  output logic data_o
);
  always @* begin : p_comb
    data_o = data_i;
  end
endmodule

module repeated_instance_always_star (
  input  logic left_i,
  input  logic right_i,
  output logic left_o,
  output logic right_o
);
  repeated_instance_always_star_child u_left (
    .data_i(left_i),
    .data_o(left_o)
  );

  repeated_instance_always_star_child u_right (
    .data_i(right_i),
    .data_o(right_o)
  );
endmodule

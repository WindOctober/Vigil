module fixed_array_structural_child (
  input  logic [3:0] values_i [0:1],
  output logic       selected_o
);
  always_comb selected_o = values_i[1][2];
endmodule

module fixed_array_structural_uses (
  input  logic [3:0] values_i [0:1],
  output logic       local_selected_o,
  output logic       port_selected_o
);
  always_comb local_selected_o = values_i[0][1];

  fixed_array_structural_child u_child (
    .values_i(values_i),
    .selected_o(port_selected_o)
  );
endmodule

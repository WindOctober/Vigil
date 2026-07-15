module final_procedure_unsupported (
  input  logic data_i,
  output logic q_o
);
  final begin : p_final
    q_o = data_i;
    Final_A: assert (q_o === data_i);
  end
endmodule

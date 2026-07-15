module selected_immediate_read_before_write_unsupported (
  input  logic first_i,
  input  logic later_i,
  output logic [1:0] observed_o
);
  always_comb begin : p_selected_preentry
    observed_o[0] = first_i;
    Selected_M: assume (observed_o[1]);
    observed_o[1] = later_i;
  end
endmodule

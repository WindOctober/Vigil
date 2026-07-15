module always_comb_read_before_write_unsupported (
  input  logic a_i,
  output logic b_o,
  output logic c_o
);
  // c_o observes b_o at procedure entry. Because b_o is also written by this
  // always_comb, the later write does not retrigger the procedure.
  always_comb begin : p_ordered_preentry
    c_o = b_o;
    b_o = a_i;
  end
endmodule

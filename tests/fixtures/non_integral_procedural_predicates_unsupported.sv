module non_integral_procedural_predicates_unsupported (
  input  logic data_i,
  output logic real_literal_o,
  output logic real_cast_o,
  output logic string_o,
  output logic real_compare_o,
  output logic embedded_real_o
);
  always_comb begin : p_predicates
    if (0.5)
      real_literal_o = data_i;
    else
      real_literal_o = !data_i;

    if (real'(data_i))
      real_cast_o = data_i;
    else
      real_cast_o = !data_i;

    if ("x")
      string_o = data_i;
    else
      string_o = !data_i;

    // The comparison result is integral, but its bound operand subtree is
    // real and is outside Vigil's fixed-integral executable expression IR.
    if (1.5 > 1.0)
      real_compare_o = data_i;
    else
      real_compare_o = !data_i;
  end

  // Assignment-context conversion can make the outer expression integral;
  // the bound real cast underneath must still fail closed.
  assign embedded_real_o = real'(data_i);
endmodule

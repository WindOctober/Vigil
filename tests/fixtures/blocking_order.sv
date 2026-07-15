module blocking_order (
  input  logic [7:0] a_i,
  input  logic [7:0] b_i,
  output logic [7:0] first_o,
  output logic [7:0] second_o
);
  logic [7:0] temporary;

  // Blocking assignments update the procedural environment immediately.
  // first_o depends on a_i; second_o depends on b_i.
  always_comb begin
    temporary = a_i;
    first_o   = temporary;
    temporary = b_i;
    second_o  = temporary;
  end
endmodule

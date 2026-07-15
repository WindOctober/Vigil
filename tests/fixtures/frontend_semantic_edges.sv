module frontend_semantic_child (
  input  logic in_i,
  output logic out_o
);
  assign out_o = in_i;
endmodule

module frontend_semantic_edges #(
  parameter int COUNT = 2
) (
  input  logic             clk_i,
  input  logic             rst_ni,
  input  logic             enable_i,
  input  logic signed [3:0] signed_i,
  input  logic [0:3]       ascending_i,
  input  logic [7:0]       unpacked_i [2:5],
  output logic [COUNT-1:0] q_o,
  output logic signed [3:0] signed_o,
  output logic             connected_o
);
  assign signed_o = signed_i;
  frontend_semantic_child u_child (
    .in_i  (ascending_i[0]),
    .out_o (connected_o)
  );

  for (genvar i = 0; i < COUNT; i++) begin : gen_state
    logic q;

    // Reset appears first, proving that classification is semantic rather
    // than based on event-list position. The clock event also retains iff.
    always_ff @(negedge rst_ni or posedge clk_i iff enable_i) begin : p_state
      if (!rst_ni)
        q <= 1'b0;
      else
        q <= ascending_i[i];
    end

    assign q_o[i] = q;
  end

  if (COUNT == 0) begin : gen_inactive
    logic must_not_exist;
    assign must_not_exist = signed_i[0];
  end

  CoverConnected_C: cover property (@(posedge clk_i) connected_o);
  restrict property (@(posedge clk_i) enable_i);
endmodule

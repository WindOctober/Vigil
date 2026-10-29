module Load_Store (input clk, input rst, output reg sig);
    localparam N = 100000;
    localparam CBITS = 17;
    reg [CBITS-1:0] vol;
    reg m;
    always @(posedge clk) begin
        if (rst) begin m = 0; vol = 0; sig = 0;
        end else begin
            if (m) begin
                if (vol >= N) m = 0; else vol = vol + 1;
            end else begin
                if (vol <= 0) m = 1; else vol = vol - 1;
            end
            if (vol >= N) begin
                sig = 1;
                vol = N;
            end
            else
                sig = 0; 
        end 
    end

  // Vigil property: begin
  // RTL source: neuralmc/upstream/Benchmarks/load_store_14.sv
  // Property source: neuralmc/upstream/NeurIPS25/Experiments/Liveness/1_load_store.py
  // Upstream LTL: LTLSPEC F G (Verilog.Load_Store.rst = FALSE) -> G F (Verilog.Load_Store.sig = TRUE)
  // Upstream SVSpec: (@(posedge clk) s_eventually !rst -> sig)
  // Existing LTL translation; equivalence to upstream SVSpec is not established.
  liveness_a: assert property (@(posedge clk)
      (s_eventually always !rst) implies (always s_eventually sig));
  // Vigil property: end
endmodule
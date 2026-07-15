// Standard IEEE SVA templates corresponding to NeuralMC source-level LTL.
// These modules are semantic property templates; DUT-specific bind wrappers
// should connect the listed source signals for each parameterized design.

module vigil_neuralmc_pwm_spc1 (
    input logic clk,
    input logic pulse_red
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (always s_eventually !pulse_red);
endmodule

module vigil_neuralmc_blink_spc1 (
    input logic clk,
    input logic rst,
    input logic led
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies (always s_eventually led));
endmodule

module vigil_neuralmc_delay_spc1 (
    input logic clk,
    input logic rst,
    input logic sig
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies (always s_eventually sig));
endmodule

module vigil_neuralmc_delay_spc2 (
    input logic clk,
    input logic rst,
    input logic sig
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies
      (always s_eventually (sig and s_nexttime !sig)));
endmodule

module vigil_neuralmc_gray_spc1 (
    input logic clk,
    input logic rst,
    input logic sig
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies (always s_eventually sig));
endmodule

module vigil_neuralmc_gray_spc2 (
    input logic clk,
    input logic rst,
    input logic sig
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies
      (always s_eventually (sig and s_nexttime !sig)));
endmodule

module vigil_neuralmc_gray_spc3 (
    input logic clk,
    input logic rst,
    input logic sig
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies
      (always s_eventually (sig and s_eventually !sig)));
endmodule

module vigil_neuralmc_i2c_spc1 (
    input logic clk,
    input logic rst,
    input logic scl_not_ena,
    input logic stretch
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always (!rst && !scl_not_ena)) implies
      (always s_eventually stretch));
endmodule

module vigil_neuralmc_lcd_spc1 (
    input logic clk,
    input logic lcd_enable,
    input logic [1:0] state
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always lcd_enable) implies
      (always s_eventually (state == 2'b10)));
endmodule

module vigil_neuralmc_load_store_spc1 (
    input logic clk,
    input logic rst,
    input logic sig
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies (always s_eventually sig));
endmodule

module vigil_neuralmc_seven_seg_spc1 (
    input logic clk,
    input logic rst,
    input logic digit_select
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies
      (always s_eventually digit_select));
endmodule

module vigil_neuralmc_seven_seg_spc2 (
    input logic clk,
    input logic rst,
    input logic digit_select
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies
      ((always s_eventually !digit_select) and
       (always s_eventually digit_select)));
endmodule

module vigil_neuralmc_thermocouple_spc1 (
    input logic clk,
    input logic rst,
    input logic [1:0] state
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies
      (always s_eventually (state == 2'b01)));
endmodule

module vigil_neuralmc_uart_transmit_spc1 (
    input logic clk,
    input logic rst,
    input logic tx_state
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies (always s_eventually !tx_state));
endmodule

module vigil_neuralmc_vga_spc1 (
    input logic clk,
    input logic rst,
    input logic disp_ena
);
  default clocking cb @(posedge clk); endclocking
  liveness_a: assert property (
      (s_eventually always !rst) implies (always s_eventually disp_ena));
endmodule

// Module-scope binds from hw/ip/uart/dv/sva/uart_bind.sv, lifted to the
// compilation unit because the explicit uart top does not instantiate uart_bind.
bind uart tlul_assert #(.EndpointType("Device")) tlul_assert_device
    (.clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o));
bind uart uart_csr_assert_fpv uart_csr_assert
    (.clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o));
bind uart vigil_fpv_environment u_vigil_reset (.rst_ni);

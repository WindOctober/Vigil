// Both original binds from hw/ip/sysrst_ctrl/dv/sva/sysrst_ctrl_bind.sv.
bind sysrst_ctrl tlul_assert #(.EndpointType("Device")) tlul_assert_device
    (.clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o));
bind sysrst_ctrl sysrst_ctrl_csr_assert_fpv sysrst_ctrl_csr_assert
    (.clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o));
bind sysrst_ctrl vigil_fpv_environment u_vigil_reset (.rst_ni);
bind sysrst_ctrl vigil_fpv_environment u_vigil_aon_reset (.rst_ni(rst_aon_ni));

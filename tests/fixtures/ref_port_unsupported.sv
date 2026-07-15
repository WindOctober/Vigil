module ref_port_leaf (ref logic shared);
endmodule

module ref_port_unsupported;
  logic shared;
  ref_port_leaf u_leaf (.shared(shared));
endmodule

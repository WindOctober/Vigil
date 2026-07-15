# NeuralMC Standard SVA Normalization

`property_templates.sv` contains one standard IEEE SVA checker module for each
of the 15 family/property combinations represented by the 219 NeuralMC tasks.
Parameterized design variants share a template.

The templates preserve the source experiment-driver LTL rather than reverse
engineering optimized internal `nodeNNN` signals from generated SMV. They are
not yet DUT bindings: a generated bind wrapper must connect the source clock,
reset, output, and any referenced internal state signal.

The global reset premise is represented explicitly:

```systemverilog
(s_eventually always !rst) implies (...)
```

It is intentionally not replaced with `disable iff (rst)`, which would change
the semantics on executions where reset recurs forever.


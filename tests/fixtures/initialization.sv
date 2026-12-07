module declaration_defaults(input logic clk, input logic [3:0] d);
    logic [3:0] q;
    bit [3:0] b;
    logic [3:0] explicit_value = 4'ha;
    always_ff @(posedge clk) begin
        q <= d;
        b <= d;
        explicit_value <= d;
    end
endmodule

module reset_low(input logic clk, input logic rst_n, input logic [3:0] d);
    logic [3:0] q = 4'h3;
    logic flag;
    logic [3:0] untouched = 4'h5;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) q <= 4'ha;
        else q <= d;
    end
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) flag <= 1'b1;
        else flag <= d[0];
    end
endmodule

module reset_high(input logic clk, input logic rst, input logic [3:0] d);
    logic [3:0] q;
    always_ff @(negedge clk or posedge rst)
        if (rst) q <= 4'h6;
        else q <= d;
endmodule

module partial_reset(input logic clk, input logic rst_n, input logic [3:0] d);
    logic [3:0] q;
    logic [3:0] r = 4'h6;
    always_ff @(posedge clk or negedge rst_n) begin
        if (!rst_n) q <= 0;
        else begin q <= d; r <= d; end
    end
endmodule

module runtime_reset(input logic clk, input logic rst_n, input logic [3:0] d);
    logic [3:0] q;
    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) q <= d;
        else q <= q + 1'b1;
endmodule

module synchronous_reset(input logic clk, input logic rst_n, input logic [3:0] d);
    logic [3:0] q;
    always_ff @(posedge clk)
        if (!rst_n) q <= 0;
        else q <= d;
endmodule

module reset_domains(input logic clk, input logic ra_n, input logic rb_n);
    logic a, b;
    always_ff @(posedge clk or negedge ra_n)
        if (!ra_n) a <= 0;
        else a <= b;
    always_ff @(posedge clk or negedge rb_n)
        if (!rb_n) b <= 1;
        else b <= a;
endmodule

module executable_initial(input logic clk);
    logic q;
    initial q = 1;
    always @(posedge clk) q <= ~q;
endmodule

// Zero-time source initialization, including sequential substitution and case.
module initial_statements(input logic clk, choose);
    logic [3:0] q = 2, copied, branch;
    initial begin
        q += 4'd1;
        copied = q;
        q = 7;
        case (choose)
            1'b0: branch = copied;
            1'b1: branch = q;
            default: branch = 4'ha;
        endcase
        assume (copied == 3);
    end
    always @(posedge clk) q <= q + 1;
endmodule

module initial_order(input logic clk, rst_n);
    logic [3:0] q;
    initial begin
        q = 1;
        assume (q == 1);
        q = 2;
    end
    initial assume (!rst_n);
    always @(posedge clk) if (rst_n) q <= q + 1;
endmodule

module initial_cross_race(input logic clk);
    logic [3:0] q = 0, r;
    initial q = 1;
    initial r = q;
    always @(posedge clk) q <= q + 1;
endmodule

module initial_write_race;
    logic q;
    initial q = 0;
    initial q = 1;
endmodule

module initial_nba;
    logic q;
    initial q <= 1;
endmodule

module initial_delay;
    logic q;
    initial #1 q = 1;
endmodule

module initial_comb_read;
    logic q;
    wire d = 1'b1;
    initial q = d;
endmodule

// A two-cycle synchronous initialization sequence, with an untouched register.
module protocol_counter(input bit clk, rst, input bit [3:0] data);
    bit [3:0] q;
    bit [3:0] untouched;
    always @(posedge clk)
        if (rst) q <= data;
        else q <= q + 1;
endmodule

module random_sram #(parameter SimInit = "none");
    logic [31:0] mem[2];
    initial case (SimInit)
        "random": begin
            mem[0] = $urandom();
            mem[1] = $urandom;
        end
        "replicated": mem[0] = {32{$urandom()}};
        default: ;
    endcase
endmodule

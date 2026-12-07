module symbolic_inside(input logic signed [2:0] v,
                       output logic member, in_range, at_most, at_least,
                       output logic [1:0] branch, from_function, z_branch, z_function);
    assign member = v inside {3'b101, 3'b1?1};
    assign in_range = v inside {[-3'sd3:-3'sd1]};
    assign at_most = v inside {[$:-3'sd1]};
    assign at_least = v inside {[3'sd1:$]};

    always_comb begin
        case (v) inside
            3'b101, 3'b1?1: branch = 1;
            [3'd4:3'd7]:    branch = 2;
            default:        branch = 0;
        endcase
    end
    function automatic logic [1:0] classify(input logic signed [2:0] a);
        case (a) inside
            3'b101, 3'b1?1: return 1;
            [3'd4:3'd7]:    return 2;
            default:        return 0;
        endcase
    endfunction
    assign from_function = classify(v);

    always_comb begin
        unique casez (v)
            3'b1?0: z_branch = 1;
            3'bx?0: z_branch = 2;
            default: z_branch = 0;
        endcase
    end
    function automatic logic [1:0] classify_z(input logic [2:0] a);
        casez (a)
            3'b1?0: return 1;
            3'bx?0: return 2;
            default: return 0;
        endcase
    endfunction
    assign z_function = classify_z(v);
endmodule

// Hierarchical design with a false combinational loop (TheoremV Fig. 4 stress test)
// Submodule `const_adder` has output `x` independent of `a`, and `y = a + b`.
// Parent feeds `u1.x` back into `u1.a`, which creates a false cycle under monolithic evaluation
// but is completely acyclic under per-output dependency splitting.

module const_adder (
    input  [15:0] a,
    input  [15:0] b,
    output [15:0] x,
    output [15:0] y
);
    assign x = 16'h0011;
    assign y = a + b;
endmodule

module false_loop_hier (
    input         clk,
    input         rst,
    input  [15:0] b,
    input  [15:0] c,
    output [15:0] y1,
    output [15:0] y2,
    output [15:0] acc_out
);
    wire [15:0] x1_wire;
    wire [15:0] x2_wire;
    reg  [15:0] acc;

    // False loop: u1.x feeds u1.a!
    const_adder u1 (
        .a(x1_wire),
        .b(b),
        .x(x1_wire),
        .y(y1)
    );

    // Second instance of const_adder to verify hierarchy reuse across instances
    const_adder u2 (
        .a(y1),
        .b(c ^ x2_wire),
        .x(x2_wire),
        .y(y2)
    );

    always @(posedge clk) begin
        if (rst)
            acc <= 16'd0;
        else
            acc <= acc + y2;
    end

    assign acc_out = acc;
endmodule

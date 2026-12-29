// Phase 2 controlled benchmark (SystemVerilog): 8-bit multi-cycle restoring unsigned divider.
// Computes (quotient, remainder) over 8 synchronous cycles after `start` is asserted.
// Division by zero yields quotient = 8'hFF and remainder = dividend (RISC-V DIVU/REMU convention).
module restoring_div (
    input  logic       clk,
    input  logic       rst,
    input  logic       start,
    input  logic [7:0] dividend,
    input  logic [7:0] divisor,
    output logic       done,
    output logic [7:0] quotient,
    output logic [7:0] remainder
);
    logic       busy;
    logic [3:0] cnt;
    logic [8:0] rem;
    logic [7:0] q;
    logic [7:0] d;

    logic [8:0] next_rem;
    assign next_rem  = {rem[7:0], q[7]};
    assign quotient  = q;
    assign remainder = rem[7:0];

    always_ff @(posedge clk) begin
        if (rst) begin
            busy <= 1'b0;
            done <= 1'b0;
            cnt  <= 4'd0;
            rem  <= 9'd0;
            q    <= 8'd0;
            d    <= 8'd0;
        end else if (busy) begin
            if (next_rem >= {1'b0, d}) begin
                rem <= next_rem - {1'b0, d};
                q   <= {q[6:0], 1'b1};
            end else begin
                rem <= next_rem;
                q   <= {q[6:0], 1'b0};
            end
            if (cnt == 4'd1) begin
                busy <= 1'b0;
                done <= 1'b1;
                cnt  <= 4'd0;
            end else begin
                cnt  <= cnt - 4'd1;
            end
        end else if (start) begin
            busy <= 1'b1;
            done <= 1'b0;
            cnt  <= 4'd8;
            rem  <= 9'd0;
            q    <= dividend;
            d    <= divisor;
        end else begin
            done <= 1'b0;
        end
    end
endmodule

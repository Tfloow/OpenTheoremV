-- Phase 2 controlled benchmark (VHDL-2008): 8-bit multi-cycle shift-and-add multiplier.
-- Computes product = a * b over 8 synchronous cycles after `start` is asserted.
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity shift_add_mul_vhdl is
    port (
        clk     : in  std_logic;
        rst     : in  std_logic;
        start   : in  std_logic;
        a       : in  std_logic_vector(7 downto 0);
        b       : in  std_logic_vector(7 downto 0);
        done    : out std_logic;
        product : out std_logic_vector(15 downto 0)
    );
end entity shift_add_mul_vhdl;

architecture rtl of shift_add_mul_vhdl is
    signal busy   : std_logic := '0';
    signal done_r : std_logic := '0';
    signal cnt    : unsigned(3 downto 0) := (others => '0');
    signal acc    : unsigned(15 downto 0) := (others => '0');
    signal mcand  : unsigned(15 downto 0) := (others => '0');
    signal mplier : unsigned(7 downto 0) := (others => '0');
begin
    done    <= done_r;
    product <= std_logic_vector(acc);

    process (clk)
    begin
        if rising_edge(clk) then
            if rst = '1' then
                busy   <= '0';
                done_r <= '0';
                cnt    <= (others => '0');
                acc    <= (others => '0');
                mcand  <= (others => '0');
                mplier <= (others => '0');
            elsif busy = '1' then
                if mplier(0) = '1' then
                    acc <= acc + mcand;
                end if;
                mcand  <= shift_left(mcand, 1);
                mplier <= shift_right(mplier, 1);
                if cnt = to_unsigned(1, 4) then
                    busy   <= '0';
                    done_r <= '1';
                    cnt    <= (others => '0');
                else
                    cnt <= cnt - to_unsigned(1, 4);
                end if;
            elsif start = '1' then
                busy   <= '1';
                done_r <= '0';
                cnt    <= to_unsigned(8, 4);
                acc    <= (others => '0');
                mcand  <= resize(unsigned(a), 16);
                mplier <= unsigned(b);
            else
                done_r <= '0';
            end if;
        end if;
    end process;
end architecture rtl;

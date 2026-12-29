-- Synthesizable VHDL-2008 16-bit unsigned multiply-accumulate unit for Phase 1 validation
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity mac_vhdl is
    port (
        clk     : in  std_logic;
        rst     : in  std_logic;
        en      : in  std_logic;
        a       : in  std_logic_vector(15 downto 0);
        b       : in  std_logic_vector(15 downto 0);
        acc_out : out std_logic_vector(31 downto 0);
        valid   : out std_logic
    );
end entity mac_vhdl;

architecture rtl of mac_vhdl is
    signal acc_reg   : unsigned(31 downto 0) := (others => '0');
    signal valid_reg : std_logic := '0';
begin
    process(clk)
        variable prod : unsigned(31 downto 0);
    begin
        if rising_edge(clk) then
            if rst = '1' then
                acc_reg   <= (others => '0');
                valid_reg <= '0';
            elsif en = '1' then
                prod      := unsigned(a) * unsigned(b);
                acc_reg   <= acc_reg + prod;
                valid_reg <= '1';
            else
                valid_reg <= '0';
            end if;
        end if;
    end process;

    acc_out <= std_logic_vector(acc_reg);
    valid   <= valid_reg;
end architecture rtl;

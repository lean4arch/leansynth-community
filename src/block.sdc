# Native V66 constraints. ns and pF; ideal interconnect and clock.
create_clock -name native_clk -period 20.000000
set_clock_uncertainty -setup 0.200000 [get_clocks native_clk]
set_clock_uncertainty -hold 0.050000 [get_clocks native_clk]
set_input_delay -clock native_clk -max 2.000000 [all_inputs]
set_input_delay -clock native_clk -min 0.000000 [all_inputs]
set_input_transition 0.100000 [all_inputs]
set_output_delay -clock native_clk -max 2.000000 [all_outputs]
set_output_delay -clock native_clk -min 0 [all_outputs]
set_load 0.020000 [all_outputs]

# Optional independent vectorless TT estimate. Run inside OpenSTA.
set root $::env(DESIGN_DIR)
read_liberty $::env(TT_LIBERTY)
read_verilog [file join $root mapped.v]
link_design $::env(TOP)
read_sdc [file join $root technology applied.sdc]
set_power_activity -input -activity 0.1 -duty 0.5 -clock native_clk
report_power -digits 9

# Isolated Tcl evaluator. Expose a small set of SDC collection constructors
# and record constraint commands in evaluation order. No filesystem aliases.
proc collect {op args} {
 set row [list $op]
 foreach a $args {lappend row [binary encode hex [encoding convertto utf-8 $a]]}
 lappend ::ops [join $row ","]
}
proc select77 {op args} {
 return "@$op:[join $args { }]"
}
set ops {}
set f [open [lindex $argv 0] r]
set s [read $f 1048577]
close $f
if {[string length $s]>1048576} {error "SDC too long"}
set i [interp create -safe]
interp limit $i command -value 100000
interp limit $i time -seconds [expr {[clock seconds]+4}]
foreach name {open source file exec interp after rename socket chan encoding vwait catch try puts package} {
 if {[$i eval [list info commands $name]] ne ""} {interp hide $i $name}
}
foreach k {create_clock set_clock_uncertainty set_clock_transition set_input_delay set_output_delay set_load set_input_transition set_max_transition set_max_capacitance set_max_fanout} {
 interp alias $i $k {} collect $k
}
foreach k {all_clocks get_clocks all_inputs all_outputs get_ports current_design} {
 interp alias $i $k {} select77 $k
}
$i eval $s
foreach r $ops {puts $r}


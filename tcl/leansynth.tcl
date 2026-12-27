# Tcl 8.6 interface to the same CLI used by the Python client.
namespace eval ::leansynth {
    variable version
    set f [open [file join [file dirname [info script]] .. VERSION] r]
    try {set version [string trim [read $f]]} finally {close $f; unset f}
    variable cli [file normalize [file join [file dirname [info script]] .. src cli.py]]
    variable python python3
    if {[info exists ::env(PYTHON)] && $::env(PYTHON) ne ""} {
        set python $::env(PYTHON)
    }
    variable diagnostics stderr
    variable commands {
        doctor prepare synth explore run report sta verify candidate optimize resume compare block train
    }
    variable pattern {\s*("(?:[^"\\\x00-\x1f]|\\["\\/bfnrt]|\\u[0-9a-fA-F]{4})*"|[{}\[\],:]|true|false|null|-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)}
}

# Read only JSON from the CLI. Never evaluate the response as Tcl code.
proc ::leansynth::_next {text cursorVar} {
    upvar 1 $cursorVar cursor
    variable pattern
    if {![regexp -indices -start $cursor -- $pattern $text span item] ||
        [lindex $span 0] != $cursor} {
        error "Invalid LeanSynth JSON at character $cursor"
    }
    set cursor [expr {[lindex $span 1] + 1}]
    return [string range $text {*}$item]
}

proc ::leansynth::_string {token} {
    if {[string index $token 0] ne "\""} {
        error "Expected a JSON string"
    }
    return [subst -nocommands -novariables [string range $token 1 end-1]]
}

proc ::leansynth::_decode {text token cursorVar} {
    upvar 1 $cursorVar cursor
    switch -exact -- $token {
        "\{" {
            set object [dict create]
            set item [_next $text cursor]
            if {$item eq "\}"} {return $object}
            while {1} {
                set key [_string $item]
                if {[_next $text cursor] ne ":"} {error "Expected a JSON field"}
                dict set object $key [_decode $text [_next $text cursor] cursor]
                set item [_next $text cursor]
                if {$item eq "\}"} {return $object}
                if {$item ne ","} {error "Missing JSON field separator"}
                set item [_next $text cursor]
            }
        }
        "\[" {
            set values [list]
            set item [_next $text cursor]
            if {$item eq "\]"} {return $values}
            while {1} {
                lappend values [_decode $text $item cursor]
                set item [_next $text cursor]
                if {$item eq "\]"} {return $values}
                if {$item ne ","} {error "Missing JSON array separator"}
                set item [_next $text cursor]
            }
        }
        true {return 1}
        false {return 0}
        null {return ""}
        default {
            if {[string index $token 0] eq "\""} {return [_string $token]}
            if {[string is double -strict $token]} {return $token}
            error "Invalid JSON value"
        }
    }
}

proc ::leansynth::decode {text} {
    set cursor 0
    set first [_next $text cursor]
    if {$first ne "\{"} {error "Expected a LeanSynth JSON object"}
    set result [_decode $text $first cursor]
    if {[string trim [string range $text $cursor end]] ne ""} {
        error "Unexpected data after LeanSynth JSON"
    }
    return $result
}

proc ::leansynth::json {command args} {
    variable cli
    variable python
    variable diagnostics
    variable commands
    if {$command ni $commands} {error "Unknown LeanSynth command $command"}
    set argv [list $python -B -X utf8 $cli --json $command {*}$args]
    # Tcl's pipeline syntax recognizes redirection even in a list of arguments.
    foreach arg $argv {
        if {[regexp {^(\||[<>]|2>|&>)} $arg] || [string first "\0" $arg] >= 0} {
            error "Unsafe pipeline argument. Prefix unusual file names with ./"
        }
    }
    set stream [open [list | {*}$argv 2>@ $diagnostics] r]
    try {
        fconfigure $stream -encoding utf-8 -translation lf
        set raw [read $stream]
    } finally {
        if {[catch {close $stream} message options]} {
            set code [dict get $options -errorcode]
            if {[lindex $code 0] eq "CHILDSTATUS"} {
                set status [lindex $code 2]
                dict set options -errorcode [list LEANSYNTH EXIT $status]
                set message "leansynth $command exited with status $status"
                if {[info exists raw]} {
                    dict set options -leansynth-json $raw
                    if {![catch {decode $raw} result]} {
                        dict set options -leansynth-result $result
                        if {[dict exists $result error]} {
                            append message " " [dict get $result error]
                        }
                    }
                }
            }
            return -options $options $message
        }
    }
    return $raw
}

proc ::leansynth::call {command args} {
    return [decode [json $command {*}$args]]
}

# Construct a reusable list of CLI arguments. Each Liberty file is a distinct
# argument even when file names contain spaces or Tcl metacharacters.
proc ::leansynth::technology {mode args} {
    if {![llength $args]} {error "Supply technology, Liberty or macro files, or named corners"}
    set result {}
    switch -exact -- $mode {
        from_file {
            if {[llength $args] != 1 || [string trim [lindex $args 0]] eq ""} {
                error "Expected one technology TOML file"
            }
            lappend result --technology [lindex $args 0]
        }
        from_liberty {
            foreach path $args {
                if {[string trim $path] eq ""} {error "Expected a Liberty file"}
                lappend result --liberty $path
            }
        }
        from_macros {
            foreach path $args {
                if {![regexp -nocase {\.(lib(\.gz)?|json)$} $path]} {
                    error "Expected a .lib, .lib.gz or .json macro file"
                }
                lappend result --macro $path
            }
        }
        from_corners {
            if {[llength $args] % 2} {error "Expected corner-name and Liberty-path pairs"}
            foreach {name path} $args {
                if {![regexp {^[A-Za-z0-9_][A-Za-z0-9_.+-]{0,95}$} $name]} {
                    error "Invalid corner name"
                }
                if {[string trim $path] eq ""} {error "Expected a Liberty file"}
                lappend result --corner "$name=$path"
            }
        }
        default {error "Choose from_file, from_liberty, from_corners or from_macros"}
    }
    return $result
}

foreach ::leansynth::cmd $::leansynth::commands {
    interp alias {} ::leansynth::$::leansynth::cmd {} ::leansynth::call $::leansynth::cmd
}
unset ::leansynth::cmd
if {[info exists ::leansynth::_requested]} {
    package provide leansynth $::leansynth::_requested
} else {
    package provide leansynth $::leansynth::version
}

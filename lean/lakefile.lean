import Lake
open Lake DSL
package leaneda where
  version := v!"0.76.0"
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"
lean_lib LeanEDA
@[default_target]
lean_exe leaneda_native_v76 where
  root := `NativeMainV76
  moreLeancArgs := #["-O1"]


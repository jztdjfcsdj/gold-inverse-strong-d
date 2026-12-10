import Lake
open Lake DSL

package goldStrongD

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "0c200c9b54fe785fbaeea52be8f47c60245788bc"

@[default_target]
lean_lib GoldStrongD

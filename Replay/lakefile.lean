import Lake
open Lake DSL

package replay where

require leancert from git "https://github.com/alerad/leancert.git" @ "v4.33.0"
require BoundedGaps from git "https://github.com/frenzymath/FormalPantheon.git" @
  "ffbb65c21afc8a36ace67720f1b0df1c63d26bd1" / "BoundedGaps"
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.0"

lean_lib ErdosProblems
lean_lib Util
lean_lib Replay

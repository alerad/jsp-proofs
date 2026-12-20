import Replay.P126.Negative
import ErdosProblems.Erdos118.Positive

open Ordinal Erdos118

namespace JSP126

theorem problem591 : Arrow (ω ^ (ω ^ (2 : Ordinal.{0}))) 3 :=
  (arrow_iff lambda 3).mpr positive_three

theorem problem118 :
    ¬ ∀ α : Ordinal.{0}, Arrow α 3 → ∀ n : ℕ, 3 ≤ n → Arrow α n :=
  fun h => implication_excludes_591 h problem591

end JSP126

open Lean in
run_elab do
  for name in [``JSP126.problem591, ``JSP126.problem118] do
    let deps ← collectAxioms name
    logInfo m!"{name}: {deps}"
    for d in deps do
      unless [`propext, `Quot.sound, `Classical.choice].contains d do
        throwError "unexpected dependency: {d}"

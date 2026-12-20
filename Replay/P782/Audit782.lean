import Replay.P782.Complete
import Replay.P782.Statement

theorem Check782.eventual : ∃ N : ℕ, ∀ n ≥ N, Check782.Representation n := by
  obtain ⟨N, h⟩ := exact_three_powerful
  exact ⟨N, fun n hn => Check782.of_triple (h n hn)⟩

open Lean in
run_elab do
  for name in [``exact_three_powerful, ``Check782.eventual] do
    let deps ← collectAxioms name
    logInfo m!"{name}: {deps}"
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected dependency: {dep}"

import Lean
import JSP.P000532.Proof

open Lean JustinSunPrize.JSP000532
open scoped Classical

/-- State the counterexample without assuming anything about the witness set. -/
theorem diagonalCounterexample :
    ∃ A : Set ℕ,
      (∀ N : ℕ, 5 ≤ N → N ≤ 6 * ((Finset.range N).filter (· ∈ A)).card) ∧
      ∀ B : Set ℕ, B.Infinite → B ⊆ A → ∀ t : ℤ,
        ¬ ∀ x ∈ B, ∀ y ∈ B, ∃ a ∈ A, (a : ℤ) = x + (y : ℤ) + t :=
  ⟨blocks, prefix_bound, fun _ hi hs => no_unrestricted hi hs⟩

run_elab do
  for name in [``diagonalCounterexample, ``prefix_bound, ``diagonal_bound, ``no_unrestricted] do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "Expected a theorem: {name}"
    let dependencies ← collectAxioms thm.name
    logInfo m!"{name}: {dependencies}"
    for dep in dependencies do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"

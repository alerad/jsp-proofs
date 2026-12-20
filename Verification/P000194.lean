import Lean
import JSP.P000194.Proof

open Lean JustinSunPrize.JSP000194
open scoped Classical

/-- Unfold the incidence test, axis and ordinary-line counting convention. -/
theorem axisMinimum (m : ℕ) (hm : 3 ≤ m) :
    IsLeast {k : ℕ | ∃ S : Finset (ℝ × ℝ), S.card = 2*m ∧
      m ≤ (S.filter (fun p => p.2 = 0)).card ∧
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
        (p.1-q.1)*(r.2-q.2) ≠ (r.1-q.1)*(p.2-q.2)) ∧
      (((S ×ˢ S).filter (fun t =>
        t.1 ∈ S ∧ t.2 ∈ S ∧ t.1 ≠ t.2 ∧
        ∀ r ∈ S, (t.1.1-t.2.1)*(r.2-t.2.2) = (r.1-t.2.1)*(t.1.2-t.2.2) →
          r = t.1 ∨ r = t.2)).image
            (fun t => ({t.1,t.2} : Finset (ℝ × ℝ)))).card = k} m := by
  convert! JustinSunPrize.JSP000194.minimum m hm using 1
  ext k
  unfold lines Ordinary Aligned baseline
  congr! 12

run_elab do
  for name in [``axisMinimum, ``mem_lines, ``boroczky, ``baseline_lower,
      ``JustinSunPrize.JSP000194.minimum] do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "Expected a theorem: {name}"
    let dependencies ← collectAxioms thm.name
    logInfo m!"{name}: {dependencies}"
    for dep in dependencies do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"

import Lean
import JSP.P000205.Proof

open Lean MeasureTheory Metric Filter

namespace Audit205

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def upper (A : Set E) : ℝ :=
  limsup (fun r : ℝ =>
    (volume (A ∩ ball 0 r)).toReal / (volume (ball (0 : E) r)).toReal) atTop

/-- The actual maximum exists and is at most one third. -/
theorem planarMaximum :
    ∃ A : Set E, MeasurableSet A ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) ∧ upper A ≤ 1 / 3 ∧
      ∀ B : Set E, NullMeasurableSet B volume →
        (∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1) → upper B ≤ upper A := by
  obtain ⟨A, hm, hf, _, h⟩ := JustinSunPrize.JSP000205.maximum
  exact ⟨A, hm, hf, JustinSunPrize.JSP000205.third hm.nullMeasurableSet hf, h⟩

run_elab do
  for name in [``planarMaximum, ``JustinSunPrize.JSP000205.maximum,
      ``JustinSunPrize.JSP000205.uniform, ``JustinSunPrize.JSP000205.third] do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "Expected a theorem: {name}"
    let dependencies ← collectAxioms thm.name
    logInfo m!"{name}: {dependencies}"
    for dep in dependencies do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"

end Audit205

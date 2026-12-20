import Lean
import JSP.P000404.Proof

open Lean JustinSunPrize.JSP000404
open scoped Real

/-- Restate the threshold using the principal argument of a quotient of displacements. -/
theorem smallPlanarMinimax {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 6) :
    IsGreatest {a : ℝ | ∀ S : Finset ℂ, S.card = n →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ y ∧ x ≠ z ∧
        a ≤ |Complex.arg ((x-y)/(z-y))|} (π - 2 * π / n) := by
  have e (x y z : ℂ) (h : x ≠ y) (k : z ≠ y) :
      (dir (x-y) - dir (z-y)).toReal = Complex.arg ((x-y)/(z-y)) := by
    unfold dir
    rw [← Complex.arg_div_coe_angle (sub_ne_zero.mpr h) (sub_ne_zero.mpr k)]
    exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _)
  obtain ⟨hl,hr⟩ := minimax hn hu
  constructor
  · intro S hc
    obtain ⟨x,hx,y,hy,z,hz,h,k,l,m⟩ := hl S hc
    rw [e x y z h k] at m
    exact ⟨x,hx,y,hy,z,hz,h,k,l,m⟩
  · intro a ha
    apply hr
    intro S hc
    obtain ⟨x,hx,y,hy,z,hz,h,k,l,m⟩ := ha S hc
    rw [← e x y z h k] at m
    exact ⟨x,hx,y,hy,z,hz,h,k,l,m⟩

run_elab do
  for name in [``smallPlanarMinimax, ``minimax, ``lower, ``upper, ``six_or_more] do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "Expected a theorem: {name}"
    let dependencies ← collectAxioms thm.name
    logInfo m!"{name}: {dependencies}"
    for dep in dependencies do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"

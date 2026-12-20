import Lean
import JSP.P000704.Proof

open Lean Filter JustinSunPrize.JSP000704
open scoped Topology

private noncomputable def freq704 (S : Set ℕ) (N : ℕ) : ℝ :=
  ((S ∩ Set.Iio N).ncard : ℝ) / (Set.Iio N).ncard

theorem check704 :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r : ℕ,
      1 - ε ≤ liminf (freq704 {m | ∃ k n : ℕ, 2^k + n = m ∧ n.primeFactors.card ≤ r}) atTop) ↔
    ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      Tendsto (freq704 {m | ∃ k n : ℕ, 2^k + n = m ∧ n.primeFactors.card ≤ g m})
        atTop (𝓝 1) := by
  have e : freq704 = fraction := by
    funext S N
    exact (fraction_eq S N).symm
  rw [e]
  simpa only [Approx, sums, Set.mem_Ioo, and_imp, and_comm (a := _ = _)] using power_two_iff

theorem checkModel704 :
    ∃ A : ℕ → Set ℕ, Monotone A ∧ (∀ n, ∃ r, n ∈ A r) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r, 1 - ε ≤ liminf (freq704 (A r)) atTop) ∧
      ∀ r, ¬ Tendsto (freq704 (A r)) atTop (𝓝 1) := by
  have e : freq704 = fraction := by
    funext S N
    exact (fraction_eq S N).symm
  rw [e]
  exact ⟨model, separation.1, separation.2.1,
    fun ε h h' => separation.2.2.1 ε ⟨h,h'⟩, separation.2.2.2⟩

run_elab do
  for name in [``check704, ``checkModel704, ``moving_iff, ``power_two_iff, ``separation] do
    let dependencies ← collectAxioms name
    logInfo m!"{name}: {dependencies}"
    for dep in dependencies do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains dep do
        throwError "{name} depends on {dep}"

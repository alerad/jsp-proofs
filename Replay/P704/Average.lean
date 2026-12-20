import ErdosProblems.Erdos851.SingularAverage

open Lean Filter Erdos851

/-- Uniform in the upper prime cutoff and number of shifts, including J = 0. -/
theorem uniform_average851 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ y J : ℕ,
      (∑ k ∈ Finset.range J, ∑ l ∈ Finset.range J with k ≠ l,
        singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) ≤
        (J : ℝ)^2 * (1 + ε) := by
  filter_upwards [eventually_ge_atTop 2, romanoffTail_tendsto_zero.eventually
    (gt_mem_nhds he)] with z hz htail
  intro y J
  exact (orderedOffDiagonal_singularFactor_le z y J hz).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right htail.le 1) (sq_nonneg _))

run_elab do
  let ax ← collectAxioms ``uniform_average851
  logInfo m!"uniform_average851: {ax}"
  for a in ax do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "uniform_average851 depends on {a}"

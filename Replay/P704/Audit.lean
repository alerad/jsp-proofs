import Replay.P704.Average
import Replay.P704.Complete
import Replay.P704.Positive

open Lean Filter Erdos851 JustinSunPrize.JSP000704
open scoped Topology

/-- The precise Formal Conjectures target, spelling out the arithmetic set. -/
theorem original851 (ε : ℝ) (he : ε ∈ Set.Ioo 0 1) :
    ∃ r : ℕ, 1 - ε ≤ ({m | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2^k + n = m} :
      Set ℕ).lowerDensity := by
  obtain ⟨r,h⟩ := erdos_851 ε he
  have e : TwoPowAddSet r = {m | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2^k + n = m} :=
    Set.ext fun _ => mem_twoPowAddSet
  exact ⟨r,e ▸ h⟩

theorem arithmetic851 : Approx sums := by
  intro ε he
  obtain ⟨r,hr⟩ := original851 ε he
  have eq (S : Set ℕ) : S.partialDensity Set.univ = fraction S := by
    funext N
    simp [Set.partialDensity, fraction_eq]
  exact ⟨r, by simpa only [Set.lowerDensity, eq, sums] using hr⟩

theorem positive851 (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    Tendsto (fraction {m | ∃ k n : ℕ, 0 < n ∧ n.primeFactors.card ≤ g m ∧ 2^k + n = m})
      atTop (𝓝 1) :=
  positive_moving arithmetic851 g hg

run_elab do
  for n in [``erdos_851, ``original851, ``moving851, ``arithmetic851, ``positive851] do
    let ax ← collectAxioms n
    logInfo m!"{n}: {ax}"
    for a in ax do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on {a}"

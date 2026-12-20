import Replay.P704.Bridge
import ErdosProblems.Erdos851.Basic

open Filter Erdos851 JustinSunPrize.JSP000704
open scoped Topology

theorem transfer851
    (price : ∀ ε : ℝ, ε ∈ Set.Ioo 0 1 → ∃ r, 1 - ε ≤ (TwoPowAddSet r).lowerDensity)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun N => ({n | n ∈ TwoPowAddSet (g n)} : Set ℕ).partialDensity Set.univ N)
      atTop (𝓝 1) := by
  have eq (S : Set ℕ) : S.partialDensity Set.univ = fraction S := by
    funext N
    simp [Set.partialDensity, fraction_eq]
  have hs (r : ℕ) : TwoPowAddSet r = sums r := by
    ext n
    exact mem_twoPowAddSet
  rw [eq]
  simp only [hs]
  apply power_two_iff.mp _ g hg
  intro ε he
  obtain ⟨r,hr⟩ := price ε he
  exact ⟨r, by simpa only [Set.lowerDensity, eq, hs] using hr⟩

#print axioms transfer851

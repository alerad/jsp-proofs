import Replay.P704.Transfer
import ErdosProblems.Erdos851

open Filter Erdos851
open scoped Topology

theorem moving851 (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun N => ({n | n ∈ TwoPowAddSet (g n)} : Set ℕ).partialDensity Set.univ N)
      atTop (𝓝 1) :=
  transfer851 erdos_851 g hg

#print axioms moving851

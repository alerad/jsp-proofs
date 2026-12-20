module

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice

/-! JSP-000532 (Erdős 656): the distinctness condition is essential when B ⊆ A.
The gap around twice each block grows with the block, absorbing any fixed shift. -/

@[expose] public section

open scoped Classical
namespace JustinSunPrize.JSP000532

def blocks : Set ℕ := {n | ∃ k : ℕ, 3 * 4^k ≤ n ∧ n < 5 * 4^k}

/-- A whole block, then as much of the next block as fits, supplies ≥ N/6 points. -/
theorem prefix_bound (N : ℕ) (hN : 5 ≤ N) :
    6 * ((Finset.range N).filter (· ∈ blocks)).card ≥ N := by
  let k := Nat.log 4 (N / 5)
  let q := 4^k
  have hlo : q ≤ N / 5 := Nat.pow_log_le_self 4 (by omega)
  have hhi : N / 5 < q * 4 := by
    rw [show q * 4 = 4^(k+1) by rfl]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let s := Finset.Ico (3*q) (5*q)
  let t := Finset.Ico (12*q) N
  have hd : Disjoint s t := by
    simp only [Finset.disjoint_left, s, t, Finset.mem_Ico]
    omega
  have hsub : s ∪ t ⊆ (Finset.range N).filter (· ∈ blocks) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range]
    simp only [s, t, Finset.mem_union, Finset.mem_Ico] at hn
    rcases hn with h | h
    · exact ⟨by omega, k, h⟩
    · refine ⟨h.2, k+1, ?_⟩
      rw [pow_succ]
      change 3 * (q * 4) ≤ n ∧ n < 5 * (q * 4)
      omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  simp only [s, t, Nat.card_Ico] at hc
  omega

/-- For any fixed shift, even one diagonal return forces an explicit size bound. -/
theorem diagonal_bound {b a : ℕ} (hb : b ∈ blocks) (ha : a ∈ blocks)
    (t : ℤ) (he : (a : ℤ) = b + (b : ℤ) + t) : b < 5 * t.natAbs := by
  obtain ⟨i, hi, hi'⟩ := hb
  obtain ⟨j, hj, hj'⟩ := ha
  by_cases h : j ≤ i
  · have : (4:ℕ)^j ≤ 4^i := Nat.pow_le_pow_right (by decide) h
    omega
  · have : (4:ℕ)^(i+1) ≤ 4^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at this
    omega

theorem no_unrestricted {B : Set ℕ} (hB : B.Infinite) (hsub : B ⊆ blocks) (t : ℤ) :
    ¬ ∀ x ∈ B, ∀ y ∈ B, ∃ a ∈ blocks, (a : ℤ) = x + (y : ℤ) + t := by
  intro h
  apply hB
  apply (Set.finite_Iio (5 * t.natAbs)).subset
  intro b hb
  obtain ⟨a, ha, he⟩ := h b hb b hb
  exact diagonal_bound (hsub hb) ha t he

end JustinSunPrize.JSP000532

import Replay.P704.Bridge
open Filter Finset
open scoped Topology Classical
namespace JustinSunPrize.JSP000704

/-- Exclude zero residuals as in the paper, but count distinct prime factors. -/
def positive (r : ℕ) : Set ℕ :=
  {m | ∃ k n : ℕ, 0 < n ∧ n.primeFactors.card ≤ r ∧ 2^k + n = m}

theorem replace_zero {m r : ℕ} (hm : 1 < m) (h : m ∈ sums r) :
    m ∈ positive (max r 1) := by
  obtain ⟨k,n,hn,rfl⟩ := h
  by_cases hz : n = 0
  · subst n
    cases k with
    | zero => simp at hm
    | succ k =>
      refine ⟨k,2^k,by positivity,?_,by rw [pow_succ, mul_two, add_zero]⟩
      apply le_trans _ (le_max_right r 1)
      cases k with
      | zero => simp
      | succ k => simp [Nat.primeFactors_pow_succ, Nat.prime_two.primeFactors]
  exact ⟨k,n,Nat.pos_of_ne_zero hz,hn.trans (le_max_left _ _),rfl⟩

theorem positive_approx (h : Approx sums) : Approx positive := by
  intro ε he
  have hhalf : 0 < ε / 2 := by linarith [he.1]
  obtain ⟨r,hr⟩ := h (ε / 2) ⟨hhalf,by linarith [he.2]⟩
  refine ⟨max r 1, le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fraction_le _)) ?_⟩
  have ha := eventually_lt_of_lt_liminf (lt_of_lt_of_le
    (show 1 - 3 * ε / 4 < 1 - ε / 2 by linarith) hr)
    (show IsBoundedUnder (· ≥ ·) atTop (fraction (sums r)) from
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n => by unfold fraction; positivity)⟩)
  filter_upwards [ha, (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually
    (gt_mem_nhds (show 0 < ε / 4 by linarith))] with N hN hsmall
  have hc : ((range N).filter (· ∈ sums r)).card ≤
      ((range N).filter (· ∈ positive (max r 1))).card + (range 2).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    by_cases h : 1 < n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,replace_zero h hn'⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  rw [card_range] at hc
  have hl : fraction (sums r) N ≤ fraction (positive (max r 1)) N + 2 / (N:ℝ) := by
    unfold fraction
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  linarith

theorem positive_moving (h : Approx sums) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    Tendsto (fraction {n | n ∈ positive (g n)}) atTop (𝓝 1) := by
  refine moving ?_ (positive_approx h) hg
  rintro r s hrs m ⟨k,n,hp,hn,h⟩
  exact ⟨k,n,hp,hn.trans hrs,h⟩

#print axioms positive_moving
end JustinSunPrize.JSP000704

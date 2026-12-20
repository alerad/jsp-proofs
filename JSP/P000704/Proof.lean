module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Filter Finset
open scoped Topology Classical
namespace JustinSunPrize.JSP000704

noncomputable def fraction (S : Set ℕ) (N : ℕ) : ℝ :=
  ((range N).filter (· ∈ S)).card / (N : ℝ)

def Approx (A : ℕ → Set ℕ) : Prop :=
  ∀ ε : ℝ, ε ∈ Set.Ioo 0 1 → ∃ r, 1 - ε ≤ liminf (fraction (A r)) atTop

theorem fraction_le (S : Set ℕ) (N : ℕ) : fraction S N ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (card_filter_le _ _).trans_eq (card_range N)

theorem moving {A : ℕ → Set ℕ} (hm : Monotone A) (ha : Approx A)
    {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    Tendsto (fraction {n | n ∈ A (g n)}) atTop (𝓝 1) := by
  apply tendsto_order.2
  refine ⟨?_, fun _ h => Eventually.of_forall fun N => (fraction_le _ N).trans_lt h⟩
  intro a ha'
  obtain ⟨δ, hd, hd'⟩ := exists_between (show (0:ℝ) < min 1 ((1-a)/4) by
    exact lt_min zero_lt_one (by linarith))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hd'
  obtain ⟨r, hr⟩ := ha δ ⟨hd,h1⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hg.eventually (eventually_ge_atTop r))
  have hev := eventually_lt_of_lt_liminf (lt_of_lt_of_le
    (show 1-2*δ < 1-δ by linarith) hr)
    (show IsBoundedUnder (· ≥ ·) atTop (fraction (A r)) from
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n => by unfold fraction; positivity)⟩)
  filter_upwards [hev, (tendsto_const_div_atTop_nhds_zero_nat (M:ℝ)).eventually
    (gt_mem_nhds hd)] with N hN hsmall
  have hc : ((range N).filter (· ∈ A r)).card ≤
      ((range N).filter (fun n => n ∈ A (g n))).card + M := by
    rw [← card_range M]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    by_cases h : M ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, hm (hM n h) hn'⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have hl : fraction (A r) N ≤ fraction {n | n ∈ A (g n)} N + M / (N:ℝ) := by
    unfold fraction
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  linarith

/-- If approximation fails, choose bad prefixes of length at least r.
At each n allow only the first r whose bad prefix reaches n. -/
theorem moving_iff {A : ℕ → Set ℕ} (hm : Monotone A) :
    Approx A ↔ ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      Tendsto (fraction {n | n ∈ A (g n)}) atTop (𝓝 1) := by
  refine ⟨fun ha _ hg => moving hm ha hg, ?_⟩
  intro h ε he
  by_contra! hb
  have bad (r : ℕ) : ∃ N ≥ r, fraction (A r) N < 1 - ε := by
    by_contra! hn
    exact (hb r).not_ge (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fraction_le _))
      (eventually_atTop.mpr ⟨r,hn⟩))
  choose N hN hf using bad
  have ex (n : ℕ) : ∃ r, n ≤ N r := ⟨n,hN n⟩
  let g := fun n => Nat.find (ex n)
  have hg : Tendsto g atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_gt_atTop ((range b).sup N)] with n hn
    by_contra! hlt
    exact hn.not_ge ((Nat.find_spec (ex n)).trans (le_sup (f := N) (mem_range.mpr hlt)))
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((h g hg).eventually
    (lt_mem_nhds (show 1 - ε < 1 by linarith [he.1])))
  apply (hf r).not_ge
  refine (hr (N r) (hN r)).le.trans ?_
  unfold fraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, hn'⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,hm (show g n ≤ r from
    Nat.find_min' (ex n) (mem_range.mp hn).le) hn'⟩

def sums (r : ℕ) : Set ℕ :=
  {m | ∃ k n : ℕ, n.primeFactors.card ≤ r ∧ 2^k + n = m}

theorem power_two_iff :
    Approx sums ↔ ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      Tendsto (fraction {m | ∃ k n : ℕ, n.primeFactors.card ≤ g m ∧ 2^k + n = m})
        atTop (𝓝 1) := by
  apply moving_iff (A := sums)
  rintro r s hrs m ⟨k,n,hn,h⟩
  exact ⟨k,n,hn.trans hrs,h⟩

def model (r : ℕ) : Set ℕ := {n | ¬ 2^r ∣ n+1}

theorem model_fraction (r N : ℕ) (hN : 0 < N) :
    fraction (model r) N = 1 - ((N / 2^r : ℕ) : ℝ) / N := by
  have h := card_filter_add_card_filter_not (s := range N) (fun n => 2^r ∣ n+1)
  rw [Nat.card_multiples, card_range] at h
  unfold fraction
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff (by positivity), one_mul, add_comm]
  have he : ((range N).filter (· ∈ model r)) = ((range N).filter (fun n => ¬ 2^r ∣ n+1)) := by
    ext; simp only [mem_filter]; rfl
  rw [he]
  exact_mod_cast h

/-- Even a nested exhaustion with uniformly small exceptional proportions need
not have a single density-one stage. This is not a counterexample for sums. -/
theorem separation :
    Monotone model ∧ (∀ n, ∃ r, n ∈ model r) ∧ Approx model ∧
    ∀ r, ¬ Tendsto (fraction (model r)) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r s hrs n hn hd
    exact hn (dvd_trans (pow_dvd_pow 2 hrs) hd)
  · intro n
    obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_gt_atTop (n+1))).exists
    exact ⟨r, fun hd => hr.not_ge (Nat.le_of_dvd (by omega) hd)⟩
  · intro ε he
    obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).eventually
      (eventually_gt_atTop (1/ε))).exists
    refine ⟨r, le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fraction_le _)) ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [model_fraction _ _ hN]
    apply sub_le_sub_left
    have h : 1 / (2:ℝ)^r < ε := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ he.1).mp hr
    apply le_trans _ h.le
    apply le_trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity))
    push_cast
    exact le_of_eq (by field_simp)
  · intro r h
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually
      (lt_mem_nhds (show 1 - 1/(2:ℝ)^r < 1 by exact sub_lt_self _ (by positivity))))
    have hpos : 0 < (2:ℕ)^r := by positivity
    have he := hM ((M+1)*2^r) (le_trans (Nat.le_succ M) (Nat.le_mul_of_pos_right _ hpos))
    rw [model_fraction _ _ (by positivity), Nat.mul_div_cancel _ hpos] at he
    push_cast at he
    apply he.ne
    field_simp

/-- Compatibility with partial density relative to the naturals. -/
theorem fraction_eq (S : Set ℕ) (N : ℕ) :
    fraction S N = ((S ∩ Set.Iio N).ncard : ℝ) / (Set.Iio N).ncard := by
  have e : S ∩ Set.Iio N = ↑((range N).filter (· ∈ S)) := by
    ext; simp [and_comm]
  have d : Set.Iio N = ↑(range N) := by ext; simp
  rw [e,d,Set.ncard_coe_finset,Set.ncard_coe_finset,card_range]
  rfl

end JustinSunPrize.JSP000704

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Blumenthal's problem: the exact thresholds through six points. -/

@[expose] public section
noncomputable section
open scoped Real ComplexConjugate
open Real.Angle
namespace JustinSunPrize.JSP000404

def dir (x : ℂ) : Real.Angle := x.arg

def guaranteed (n : ℕ) (a : ℝ) : Prop :=
  ∀ S : Finset ℂ, S.card = n →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ y ∧ x ≠ z ∧ a ≤ |((dir (x - y) - dir (z - y))).toReal|


private lemma wrap {x : ℝ} (hl : -(2 * π) < x) (hu : x ≤ 2 * π) :
    |(x : Real.Angle).toReal| = |x| ∨
    |(x : Real.Angle).toReal| = 2 * π - |x| := by
  rw [toReal_coe]
  have hp := Real.pi_pos
  by_cases h : x ≤ -π
  · right
    rw [← toIocMod_add_right, (toIocMod_eq_self _).mpr ⟨by linarith, by linarith⟩,
      abs_of_nonneg (by linarith : 0 ≤ x + 2 * π), abs_of_nonpos (by linarith : x ≤ 0)]
    ring
  by_cases h' : x ≤ π
  · left
    rw [(toIocMod_eq_self _).mpr ⟨by linarith, by linarith⟩]
  right
  rw [← toIocMod_sub, (toIocMod_eq_self _).mpr ⟨by linarith, by linarith⟩,
      abs_of_nonpos (by linarith : x - 2 * π ≤ 0), abs_of_nonneg (by linarith : 0 ≤ x)]
  ring

/-- Below 120 degrees a pairwise small family of rays lies in one short arc. -/
private lemma cone {S : Finset ℂ} (hS : S.Nonempty) (f : ℂ → Real.Angle)
    {a : ℝ} (ha : 3 * a ≤ 2 * π)
    (h : ∀ x ∈ S, ∀ y ∈ S, |(f x - f y).toReal| < a) :
    ∃ b : Real.Angle, ∀ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ t < a ∧ f x = b + t := by
  obtain ⟨z,hz⟩ := hS
  let g := fun x => (f x - f z).toReal
  obtain ⟨y,hy,hm⟩ := S.exists_min_image g ⟨z,hz⟩
  refine ⟨f y, fun x hx => ⟨g x - g y, sub_nonneg.mpr (hm x hx), ?_, ?_⟩⟩
  · have h₁ : |g x| < a := h x hx z hz
    have h₂ : |g y| < a := h y hy z hz
    have h₃ := hm x hx
    have hu : g x - g y < 2 * a := by linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₂).1]
    have hw : |((↑(g x - g y) : Real.Angle)).toReal| < a := by
      rw [coe_sub, show (g x : Real.Angle) = f x - f z from coe_toReal _,
        show (g y : Real.Angle) = f y - f z from coe_toReal _, sub_sub_sub_cancel_right]
      exact h x hx y hy
    rcases wrap (x := g x - g y) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) with h'|h' <;>
      rw [abs_of_nonneg (sub_nonneg.mpr h₃)] at h' <;> linarith
  · unfold g
    rw [coe_sub, coe_toReal, coe_toReal]
    abel


private lemma spread (S : Finset ℂ) (f : ℂ → ℝ) {d : ℝ} (hd : 0 < d)
    (hs : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d < |f x - f y|) :
    ∃ x ∈ S, ∃ y ∈ S, (S.card : ℝ) * d - d ≤ f y - f x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨z,hz,hm⟩ := S.exists_max_image f hs
    by_cases hc : 1 < S.card
    · have he := Finset.card_erase_of_mem hz
      have ht : (S.erase z).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x,hx,y,hy,hxy⟩ := ih _ (Finset.erase_ssubset hz) ht
        (fun u hu v hv => h u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      have hy' := Finset.mem_of_mem_erase hy
      have hh := h z hz y hy' (Finset.mem_erase.mp hy).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hm y hy'))] at hh
      refine ⟨x, Finset.mem_of_mem_erase hx, z, hz, ?_⟩
      rw [he, Nat.cast_sub (by omega), Nat.cast_one] at hxy
      linarith
    · refine ⟨z,hz,z,hz,?_⟩
      have h' : (S.card : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
      nlinarith

/-- Unwrap at the branch cut and count the final gap as well. -/
private lemma packing (S : Finset ℂ) (f : ℂ → Real.Angle) {d : ℝ} (hd : 0 < d)
    (hc : 1 < S.card)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d < |(f x - f y).toReal|) :
    (S.card : ℝ) * d < 2 * π := by
  have pair (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      d < |(f x).toReal - (f y).toReal| ∧ |(f x).toReal - (f y).toReal| < 2 * π - d := by
    have hh := h x hx y hy hne
    have hx' := (f x).toReal_mem_Ioc
    have hy' := (f y).toReal_mem_Ioc
    let t := (f x).toReal - (f y).toReal
    have e : (t : Real.Angle) = f x - f y := by simp [t]
    have ht := wrap (x := t) (by unfold t; linarith [hx'.1,hy'.2]) (by unfold t; linarith [hx'.2,hy'.1])
    rw [e] at ht
    have hu := (f x - f y).abs_toReal_le_pi
    change d < |t| ∧ |t| < 2 * π - d
    rcases ht with he|he <;> constructor <;> linarith
  obtain ⟨x,hx,y,hy,hl⟩ := spread S (fun x => (f x).toReal) hd
    (Finset.card_pos.mp (by omega)) (fun x hx y hy ne => (pair x hx y hy ne).1)
  have hne : y ≠ x := by
    intro he
    subst y
    have h' : 1 < (S.card : ℝ) := by exact_mod_cast hc
    nlinarith
  linarith [(abs_lt.mp (pair y hy x hx hne).2).2]

theorem lower {n : ℕ} {a : ℝ} (hn : 3 ≤ n) (ha : 0 < a) (hu : 3*a ≤ 2*π)
    (hd : 2*π ≤ n * (π-a)) : guaranteed n a := by
  classical
  intro S hc
  by_contra bad
  have cones (y : ℂ) (hy : y ∈ S) :
      ∃ b : Real.Angle, ∀ x ∈ S.erase y, ∃ t : ℝ, 0 ≤ t ∧ t < a ∧ dir (x-y) = b + t := by
    have he := Finset.card_erase_of_mem hy
    apply cone (Finset.card_pos.mp (by omega)) (fun x => dir (x-y)) hu
    intro x hx z hz
    by_cases e : x = z
    · simpa [e] using ha
    exact lt_of_not_ge fun h => bad ⟨x, Finset.mem_of_mem_erase hx, y, hy, z,
      Finset.mem_of_mem_erase hz, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hz).1, e, h⟩
  choose! f hf using cones
  have ht := packing S f (d := π-a) (by linarith) (by omega)
  rw [← hc] at hd
  apply (not_lt.mpr hd) (ht ?_)
  intro x hx y hy ne
  obtain ⟨u,hu₁,hu₂,eu⟩ := hf x hx y (Finset.mem_erase.mpr ⟨ne.symm,hy⟩)
  obtain ⟨v,hv₁,hv₂,ev⟩ := hf y hy x (Finset.mem_erase.mpr ⟨ne,hx⟩)
  have he : dir (y-x) = dir (x-y) + π := by
    rw [← neg_sub x y]
    exact Complex.arg_neg_coe_angle (sub_ne_zero.mpr ne)
  rw [eu,ev] at he
  have eq : f x - f y = ↑(π + v - u) := by
    rw [coe_sub, coe_add, eq_sub_iff_add_eq.mpr he]
    abel
  rw [eq]
  rcases wrap (x := π + v - u) (by linarith) (by linarith) with h|h <;>
    rw [abs_of_pos (by linarith : 0 < π + v - u)] at h <;> linarith


/-- On the unit circle conjugation sends a point to its reciprocal. -/
private lemma chord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ne : x ≠ y) :
    dir (x-y) + dir (x-y) = dir x + dir y - π := by
  have h₁ : x * conj x = 1 := by simp [Complex.mul_conj', hx]
  have h₂ : y * conj y = 1 := by simp [Complex.mul_conj', hy]
  have h : x * y * conj (x-y) = -(x-y) := by
    rw [map_sub]
    calc
      _ = y * (x * conj x) - x * (y * conj y) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  have hx' : x ≠ 0 := by intro e; simp [e] at hx
  have hy' : y ≠ 0 := by intro e; simp [e] at hy
  have hn := sub_ne_zero.mpr ne
  have hc : conj (x-y) ≠ 0 := by rw [ne_eq, map_eq_zero_iff _ (starRingEnd ℂ).injective]; exact hn
  have eq := congrArg dir h
  unfold dir at *
  rw [Complex.arg_mul_coe_angle (mul_ne_zero hx' hy') hc, Complex.arg_mul_coe_angle hx' hy',
    Complex.arg_conj_coe_angle, Complex.arg_neg_coe_angle hn] at eq
  conv_lhs => lhs; rw [eq_sub_iff_add_eq.mpr eq.symm]
  abel

/-- A chord at y makes angle at most (π-d)/2 with the inward radius. -/
private lemma base {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ne : x ≠ y) {d : ℝ} (hs : d ≤ |(dir x - dir y).toReal|) :
    ∃ t : ℝ, |t| ≤ (π-d)/2 ∧ dir (x-y) = dir (-y) + t := by
  have hy' : y ≠ 0 := by intro e; simp [e] at hy
  let t := ((x-y)/(-y)).arg
  have ht : |t| ≤ π / 2 := by
    apply Complex.abs_arg_le_pi_div_two_iff.mpr
    rw [show (x-y)/(-y) = 1 - x/y by field_simp; ring, Complex.sub_re, Complex.one_re]
    have h := Complex.re_le_norm (x/y)
    rw [norm_div,hx,hy,div_one] at h
    linarith
  have e : dir (x-y) = dir (-y) + t := by
    unfold t dir
    rw [Complex.arg_div_coe_angle (sub_ne_zero.mpr ne) (neg_ne_zero.mpr hy')]
    abel
  refine ⟨t, ?_, e⟩
  have h := chord hx hy ne
  rw [e, show dir (-y) = dir y + π from Complex.arg_neg_coe_angle hy'] at h
  have e' : (↑(π + 2*t) : Real.Angle) = dir x - dir y := by
    have hp : (π : Real.Angle) + π = 0 := by rw [← coe_add, ← two_mul, coe_two_pi]
    rw [two_mul,coe_add,coe_add]
    calc
      _ = (dir y + π + t + (dir y + π + t)) - dir y - dir y + π - (π + π : Real.Angle) := by abel
      _ = _ := by rw [h,hp]; abel
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have hw := wrap (x := π + 2*t) (by linarith [Real.pi_pos]) (by linarith)
  rw [e', abs_of_nonneg (by linarith : 0 ≤ π + 2*t)] at hw
  have hu := (dir x - dir y).abs_toReal_le_pi
  rcases hw with he|he <;> apply abs_le.mpr <;> constructor <;> linarith

private def vertex (d : ℝ) (i : ℕ) := Complex.exp (((i:ℝ)*d : ℝ) * Complex.I)

private lemma sep {d : ℝ} {n : ℕ} (hd : 0 < d) (he : n * d = 2 * π)
    (i j : ℕ) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    d ≤ |(dir (vertex d i) - dir (vertex d j)).toReal| := by
  have e (k : ℕ) : dir (vertex d k) = ↑((k:ℝ)*d) := by
    unfold vertex dir
    rw [Complex.arg_exp_mul_I, ← toReal_coe, coe_toReal]
  rw [e,e,← coe_sub,← sub_mul]
  have hh : 1 ≤ |(i:ℝ)-j| ∧ |(i:ℝ)-j| ≤ (n:ℝ)-1 := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h))]
      constructor <;> linarith [show (i:ℝ)+1 ≤ j by exact_mod_cast h,
        show (j:ℝ)+1 ≤ n by exact_mod_cast hj, Nat.cast_nonneg (α := ℝ) i]
    · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h))]
      constructor <;> linarith [show (j:ℝ)+1 ≤ i by exact_mod_cast h,
        show (i:ℝ)+1 ≤ n by exact_mod_cast hi, Nat.cast_nonneg (α := ℝ) j]
  have hu : |((i:ℝ)-j)*d| ≤ 2*π-d := by
    rw [abs_mul, abs_of_pos hd]
    linarith [mul_le_mul_of_nonneg_right hh.2 hd.le]
  rcases wrap (x := ((i:ℝ)-j)*d) (by linarith [(abs_le.mp hu).1])
    (by linarith [(abs_le.mp hu).2]) with h|h
  · rw [h,abs_mul,abs_of_pos hd]
    linarith [mul_le_mul_of_nonneg_right hh.1 hd.le]
  · linarith


/-- The regular polygon gives an upper bound at *every* cardinality. -/
theorem upper {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (h : guaranteed n a) :
    a ≤ π - 2 * π / n := by
  classical
  let d := 2 * π / n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by unfold d; positivity
  have he : (n:ℝ)*d = 2*π := mul_div_cancel₀ _ hn'.ne'
  let S := (Finset.range n).image (vertex d)
  have hc : S.card = n := by
    unfold S
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    by_contra ne
    have hs := sep hd he i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ne
    rw [e,sub_self,toReal_zero,abs_zero] at hs
    exact hd.not_ge hs
  have unit (x : ℂ) (hx : x ∈ S) : ‖x‖ = 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨x,hx,y,hy,z,hz,hxy,hzy,hxz,ha⟩ := h S hc
  have gap (u : ℂ) (hu : u ∈ S) (ne : u ≠ y) : d ≤ |(dir u - dir y).toReal| := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact sep hd he i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (fun e => ne (congrArg _ e))
  obtain ⟨u,hu,eu⟩ := base (unit x hx) (unit y hy) hxy (gap x hx hxy)
  obtain ⟨v,hv,ev⟩ := base (unit z hz) (unit y hy) hzy (gap z hz hzy)
  rw [eu,ev,add_sub_add_left_eq_sub,← coe_sub] at ha
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  rw [toReal_coe_eq_self_iff.mpr (by constructor <;> linarith)] at ha
  change a ≤ π - d
  exact ha.trans (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Exact guaranteed angle for three through six points, including the pentagon exception. -/
theorem minimax {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 6) :
    IsGreatest {a : ℝ | guaranteed n a} (π - 2 * π / n) := by
  refine ⟨lower hn ?_ ?_ ?_, fun _ h => upper hn h⟩
  · have h₁ : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_pos, div_lt_iff₀ (by linarith : 0 < (n:ℝ))]
    nlinarith [Real.pi_pos]
  · have h₁ : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : (n:ℝ) ≤ 6 := by exact_mod_cast hn'
    have h₃ : π / 3 ≤ 2 * π / n := by
      rw [le_div_iff₀ (by linarith : 0 < (n:ℝ))]
      nlinarith [Real.pi_pos]
    linarith
  · rw [sub_sub_cancel, mul_div_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))]

/-- The packing bound saturates at 120 degrees. -/
theorem six_or_more {n : ℕ} (hn : 6 ≤ n) : guaranteed n (2 * π / 3) := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  apply lower (by omega) (by positivity) (by linarith)
  nlinarith [Real.pi_pos]

#print axioms six_or_more
#print axioms lower
#print axioms upper
#print axioms minimax

end JustinSunPrize.JSP000404


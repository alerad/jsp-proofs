module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! An affine version of the Böröczky construction for ordinary lines. -/

public noncomputable section
namespace JustinSunPrize.JSP000194
open Real Finset
abbrev Point := ℝ × ℝ

def Aligned (p q r : Point) : Prop :=
  (p.1 - q.1) * (r.2 - q.2) = (r.1 - q.1) * (p.2 - q.2)

variable {n : ℕ} [NeZero n]

private def a (i : ZMod n) := (i.val + 1/4 : ℝ) * π / n
private def b (i : ZMod n) := (i.val + 1/2 : ℝ) * π / n

private theorem zero (m : ℤ) :
    sin (m * π / n) = 0 ↔ (m : ZMod n) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sin_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [eq_div_iff hn] at hk
    have e : (m : ℝ) = n * (k : ℝ) := by
      apply mul_right_cancel₀ pi_ne_zero
      linear_combination -hk
    exact_mod_cast e
  · rintro ⟨k, rfl⟩
    use k
    push_cast
    field_simp

private theorem sb (i : ZMod n) : sin (b i) ≠ 0 := by
  intro h
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold b at hk
  rw [eq_div_iff hn] at hk
  have e : 2 * ((k : ℝ) * n) = 2 * i.val + 1 := by
    apply mul_right_cancel₀ pi_ne_zero
    linear_combination 2 * hk
  have : 2 * (k * (n : ℤ)) = 2 * (i.val : ℤ) + 1 := by exact_mod_cast e
  omega

private def C (i : ZMod n) : Point :=
  (sin (2*a i) / (2 + cos (2*a i)), 1 / (2 + cos (2*a i)))
private def D (i : ZMod n) : Point := (-cos (b i) / sin (b i), 0)

private theorem pos (x : ℝ) : 0 < 2 + cos x := by linarith [neg_one_le_cos x]

omit [NeZero n] in
private theorem sep (i j : ZMod n) : C i ≠ D j := by
  intro h
  have e := congrArg Prod.snd h
  exact (one_div_pos.mpr (pos _)).ne' (show 1 / (2 + cos (2*a i)) = 0 from e)

private theorem di : Function.Injective (D (n := n)) := by
  intro i j h
  have e : -cos (b i) / sin (b i) = -cos (b j) / sin (b j) := congrArg Prod.fst h
  rw [div_eq_div_iff (sb i) (sb j)] at e
  have f : sin (b i - b j) = 0 := by rw [sin_sub]; linarith
  rw [show b i - b j = ((↑i.val - ↑j.val : ℤ) : ℝ) * π / n by
    unfold b; push_cast; ring, zero] at f
  simpa [sub_eq_zero] using f

private theorem chord (i k j : ZMod n) :
    Aligned (C i) (D k) (C j) ↔ i = j ∨ k = i + j := by
  have hi := pos (2*a i)
  have hj := pos (2*a j)
  have hk := sb k
  have key : Aligned (C i) (D k) (C j) ↔
      2 * sin (a i - a j) * sin (b k - (a i + a j)) = 0 := by
    simp only [Aligned, C, D, sub_zero]
    field_simp
    have s := sin_sub_sin (2*a i) (2*a j)
    have c := cos_sub_cos (2*a i) (2*a j)
    rw [show (2*a i - 2*a j)/2 = a i - a j by ring,
        show (2*a i + 2*a j)/2 = a i + a j by ring] at s c
    rw [sin_sub (b k)]
    constructor <;> intro h
    · linear_combination h - sin (b k) * s - cos (b k) * c
    · linear_combination h + sin (b k) * s + cos (b k) * c
  rw [key, show a i - a j = ((↑i.val - ↑j.val : ℤ) : ℝ) * π / n by
    unfold a; push_cast; ring,
    show b k - (a i + a j) = ((↑k.val - (↑i.val + ↑j.val) : ℤ) : ℝ) * π / n by
      unfold a b; push_cast; ring]
  simp only [mul_eq_zero, zero]
  simp [sub_eq_zero]

private theorem ci : Function.Injective (C (n := n)) := by
  intro i j h
  have e : Aligned (C i) (D (i+i)) (C j) := by rw [h]; rfl
  exact ((chord ..).mp e).elim id add_left_cancel

private theorem swap (p q r : Point) : Aligned p q r ↔ Aligned q p r := by
  unfold Aligned
  constructor <;> intro h <;> linear_combination -h

private theorem flip (p q r : Point) : Aligned p q r ↔ Aligned p r q := by
  unfold Aligned
  constructor <;> intro h <;> linear_combination -h

/-- The two defining points uniquely encode an ordinary line. -/
def Ordinary (S : Finset Point) (p q : Point) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ∀ r ∈ S, Aligned p q r → r = p ∨ r = q

def lines (S : Finset Point) : Finset (Finset Point) := by
  classical
  exact ((S ×ˢ S).filter (fun t => Ordinary S t.1 t.2)).image (fun t => {t.1, t.2})

theorem mem_lines {S : Finset Point} {l : Finset Point} :
    l ∈ lines S ↔ ∃ p q, Ordinary S p q ∧ {p,q} = l := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,ht,rfl⟩ := mem_image.mp h
    exact ⟨p,q,(mem_filter.mp ht).2,rfl⟩
  · rintro ⟨p,q,h,rfl⟩
    exact mem_image.mpr ⟨(p,q), mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩, h⟩,rfl⟩

private def config (n : ℕ) [NeZero n] : Finset Point :=
  (univ : Finset (ZMod n)).image C ∪ (univ : Finset (ZMod n)).image D

private theorem mem_config (x : Point) :
    x ∈ config n ↔ (∃ i : ZMod n, C i = x) ∨ (∃ i : ZMod n, D i = x) := by
  simp [config]

private theorem cm (i : ZMod n) : C i ∈ config n := (mem_config _).mpr (.inl ⟨_,rfl⟩)
private theorem dm (i : ZMod n) : D i ∈ config n := (mem_config _).mpr (.inr ⟨_,rfl⟩)

private theorem axis (i k j : ZMod n) : Aligned (C i) (D k) (D j) ↔ j = k := by
  have hn : (C i).2 ≠ 0 := (one_div_pos.mpr (pos (2*a i))).ne'
  change ((C i).1 - (D k).1) * (0 - 0) = ((D j).1 - (D k).1) * ((C i).2 - 0) ↔ _
  simp only [sub_zero, mul_zero, eq_comm (a := (0 : ℝ)), mul_eq_zero, hn, or_false, sub_eq_zero]
  exact ⟨fun h => di (Prod.ext h rfl), fun h => by rw [h]⟩

private theorem mixed (i k : ZMod n) :
    Ordinary (config n) (C i) (D k) ↔ k = i+i := by
  constructor
  · intro h
    have e := h.2.2.2 _ (cm (k-i)) ((chord i k (k-i)).mpr (.inr (by
      rw [add_comm, sub_add_cancel])))
    have t := ci (e.resolve_right (sep _ _))
    exact (sub_eq_iff_eq_add.mp t)
  · rintro rfl
    refine ⟨cm _, dm _, sep _ _, ?_⟩
    intro r hr he
    rcases (mem_config r).mp hr with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have e := ((chord ..).mp he).elim id add_left_cancel
      exact .inl (congrArg C e.symm)
    · exact .inr (congrArg D ((axis ..).mp he))

private def tangent (i : ZMod n) : Finset Point := {C i, D (i+i)}

private theorem ti : Function.Injective (tangent (n := n)) := by
  intro i j h
  have e : C i ∈ tangent j := h ▸ (show C i ∈ tangent i by simp [tangent])
  simp only [tangent, mem_insert, mem_singleton] at e
  exact ci (e.resolve_right (sep _ _))

private theorem classify (hn : 3 ≤ n) :
    lines (config n) = (univ : Finset (ZMod n)).image tangent := by
  ext l
  rw [mem_lines, mem_image]
  constructor
  · rintro ⟨p,q,h,rfl⟩
    rcases (mem_config _).mp h.1 with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases (mem_config _).mp h.2.1 with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have e := h.2.2.2 _ (dm (i+j)) ((flip ..).mp ((chord ..).mpr (.inr rfl)))
      exact False.elim ((sep j _).symm (e.resolve_left (sep i _).symm))
    · rw [(mixed i j).mp h]
      exact ⟨i,mem_univ _,rfl⟩
    · have g : Ordinary (config n) (C j) (D i) :=
        ⟨cm _,dm _,sep _ _,fun r hr e => (h.2.2.2 r hr ((swap ..).mp e)).symm⟩
      rw [(mixed j i).mp g, pair_comm]
      exact ⟨j,mem_univ _,rfl⟩
    · have small : ({i,j} : Finset (ZMod n)).card < (univ : Finset (ZMod n)).card := by
        rw [card_univ, ZMod.card]
        exact lt_of_le_of_lt (card_insert_le ..) (by rw [card_singleton]; omega)
      obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card small
      have e := h.2.2.2 _ (dm k) (by simp [Aligned,D])
      exact False.elim (hk (by simpa only [mem_insert, mem_singleton] using e.imp (fun h => di h) (fun h => di h)))
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,_,(mixed i (i+i)).mpr rfl,rfl⟩

/-- Points on the horizontal axis. -/
def baseline (S : Finset Point) := S.filter (fun p => p.2 = 0)

/-- Every even size at least six admits exactly half as many ordinary lines. -/
theorem boroczky (m : ℕ) (hm : 3 ≤ m) :
    ∃ S : Finset Point, S.card = 2*m ∧ (baseline S).card = m ∧
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ¬ Aligned p q r) ∧ (lines S).card = m := by
  let : NeZero m := ⟨by omega⟩
  refine ⟨config m, ?_, ?_, ?_, ?_⟩
  · have dis : Disjoint ((univ : Finset (ZMod m)).image C) (univ.image (D (n := m))) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,e⟩ := mem_image.mp hy
      exact sep i j e.symm
    rw [config, card_union_of_disjoint dis, card_image_of_injective _ ci,
      card_image_of_injective _ di, card_univ, ZMod.card, two_mul]
  · have eq : baseline (config m) = (univ : Finset (ZMod m)).image D := by
      ext p
      rw [baseline, mem_filter, mem_config]
      constructor
      · rintro ⟨(⟨i,rfl⟩|⟨i,rfl⟩),hp⟩
        · exact False.elim ((one_div_pos.mpr (pos (2*a i))).ne' hp)
        · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact ⟨.inr ⟨i,rfl⟩,rfl⟩
    rw [eq, card_image_of_injective _ di, card_univ, ZMod.card]
  · have : Fact (1 < m) := ⟨by omega⟩
    exact ⟨_,cm (0 : ZMod m),_,dm (0 : ZMod m),_,dm (1 : ZMod m),
      fun h => one_ne_zero ((axis ..).mp h)⟩
  · rw [classify hm, card_image_of_injective _ ti, card_univ, ZMod.card]

private def intercept (p r : Point) : Point :=
  ((p.1 * r.2 - r.1 * p.2) / (r.2 - p.2), 0)

private theorem through {p q r : Point} (hp : p.2 ≠ 0) (hq : q.2 = 0)
    (h : Aligned p q r) (hr : r ≠ p) : intercept p r = q := by
  unfold Aligned at h
  rw [hq, sub_zero, sub_zero] at h
  have e : r.2 ≠ p.2 := by
    intro e
    rw [e] at h
    exact hr (Prod.ext (sub_left_inj.mp
      (mul_right_cancel₀ hp h.symm)) e)
  apply Prod.ext _ hq.symm
  change (_ / (r.2 - p.2)) = q.1
  rw [div_eq_iff (sub_ne_zero.mpr e)]
  linear_combination h

private def good (S : Finset Point) (p : Point) :=
  baseline S \ (((S \ baseline S).erase p).image (intercept p))

private theorem partner {S : Finset Point} {p q : Point} (hp : p ∈ S \ baseline S)
    (hg : q ∈ good S p) : Ordinary S p q := by
  obtain ⟨hq,hbad⟩ := mem_sdiff.mp hg
  have hy : p.2 ≠ 0 := fun e => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,e⟩)
  obtain ⟨hqS,hqy⟩ := mem_filter.mp hq
  refine ⟨(mem_sdiff.mp hp).1,hqS,fun e => hy (e ▸ hqy),?_⟩
  intro r hr he
  by_cases e : r = p
  · exact .inl e
  by_cases y : r.2 = 0
  · right
    unfold Aligned at he
    rw [hqy,y,sub_zero,sub_zero,mul_zero] at he
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hy)) (y.trans hqy.symm)
  exact False.elim (hbad (mem_image.mpr ⟨r,mem_erase.mpr
    ⟨e,mem_sdiff.mpr ⟨hr,fun hb => y (mem_filter.mp hb).2⟩⟩,through hy hqy he e⟩))

/-- With a points on the axis and b off it, there are at least
b · (a − (b − 1)) ordinary lines (truncated subtraction). -/
theorem baseline_lower (S : Finset Point) :
    (S \ baseline S).card * ((baseline S).card - ((S \ baseline S).card - 1))
      ≤ (lines S).card := by
  let B := S \ baseline S
  let L := fun p => (good S p).image (fun q => ({p,q} : Finset Point))
  have dis : (B : Set Point).PairwiseDisjoint L := by
    intro p hp r hr hpr
    rw [Function.onFun, disjoint_left]
    intro l hl he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨t,ht,e⟩ := mem_image.mp he
    have u : p ∈ ({r,t} : Finset Point) := by rw [e]; simp
    simp only [mem_insert,mem_singleton] at u
    exact (mem_sdiff.mp hp).2 ((u.resolve_left hpr).symm ▸ (mem_sdiff.mp ht).1)
  have sub : B.biUnion L ⊆ lines S := by
    intro l hl
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact mem_lines.mpr ⟨_,_,partner hp hq,rfl⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion dis]
  let k := (baseline S).card - (B.card - 1)
  have e : B.card * k = ∑ _p ∈ B, k := by simp
  change B.card * k ≤ _
  rw [e]
  apply sum_le_sum
  intro p hp
  have inj : Set.InjOn (fun q => ({p,q} : Finset Point)) ↑(good S p) := by
    intro q hq r _ he
    dsimp only at he
    have u : q ∈ ({p,r} : Finset Point) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at u
    exact u.resolve_left fun h => (mem_sdiff.mp hp).2 (h ▸ (mem_sdiff.mp hq).1)
  unfold L
  rw [card_image_of_injOn inj]
  apply le_trans _ (le_card_sdiff _ _)
  exact Nat.sub_le_sub_left (card_image_le.trans (card_erase_of_mem hp).le) _

/-- Exact minimum for noncollinear real planar configurations with at least
half their points on the horizontal axis. -/
theorem minimum (m : ℕ) (hm : 3 ≤ m) :
    IsLeast {k : ℕ | ∃ S : Finset Point, S.card = 2*m ∧ m ≤ (baseline S).card ∧
      (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ¬ Aligned p q r) ∧ (lines S).card = k} m := by
  constructor
  · obtain ⟨S,h,e,t,l⟩ := boroczky m hm
    exact ⟨S,h,e.ge,t,l⟩
  · rintro k ⟨S,h,e,⟨p,hp,q,hq,r,hr,ht⟩,rfl⟩
    have sub : baseline S ⊆ S := filter_subset _ _
    have eq := card_sdiff_add_card_eq_card sub
    have b : 1 ≤ (S \ baseline S).card := by
      by_contra! u
      have v : baseline S = S := eq_of_subset_of_card_le sub (by omega)
      have y : ∀ x ∈ S, x.2 = 0 := fun x hx =>
        (mem_filter.mp (show x ∈ baseline S by rw [v]; exact hx)).2
      exact ht (by simp [Aligned,y p hp,y q hq,y r hr])
    refine e.trans (le_trans ?_ (baseline_lower S))
    generalize (baseline S).card = a at *
    generalize (S \ baseline S).card = d at *
    have g : a - (d - 1) = a - d + 1 := by omega
    rw [g,mul_add,mul_one]
    have t := Nat.mul_le_mul_right (a-d) b
    rw [one_mul] at t
    omega

end JustinSunPrize.JSP000194

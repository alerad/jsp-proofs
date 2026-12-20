module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith

/-! # Attainment for the planar unit-distance problem

A *single* Borel set realizes the limsup of the window-by-window suprema.
The numerical value is not determined here. -/

open MeasureTheory Metric Filter Set
open scoped Topology

public section
noncomputable section
namespace JustinSunPrize.JSP000205

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Free (A : Set Plane) : Prop := ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1

def fraction (A : Set Plane) (r : ℝ) : ℝ :=
  volume.real (A ∩ ball 0 r) / volume.real (ball (0 : Plane) r)

def density (A : Set Plane) := limsup (fraction A) atTop

def scores (r : ℝ) : Set ℝ :=
  {d | ∃ A : Set Plane, MeasurableSet A ∧ Free A ∧ fraction A r = d}

def best (r : ℝ) := sSup (scores r)

private theorem nonneg (A : Set Plane) (r : ℝ) : 0 ≤ fraction A r :=
  div_nonneg measureReal_nonneg measureReal_nonneg

private theorem bounded (r : ℝ) : BddAbove (scores r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, _, _, rfl⟩
  exact div_le_one_of_le₀ (measureReal_mono inter_subset_right
    measure_ball_ne_top) measureReal_nonneg

private theorem best_nonneg (r : ℝ) : 0 ≤ best r :=
  (nonneg ∅ r).trans (le_csSup (bounded r)
    ⟨∅, MeasurableSet.empty, by simp [Free], rfl⟩)

private theorem area_grows :
    Tendsto (fun r : ℝ => volume.real (ball (0 : Plane) r)) atTop atTop := by
  have hp : 0 < volume.real (ball (0 : Plane) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_ne_top
  have ht : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  apply (ht.atTop_mul_const hp).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  simp [Measure.real, Measure.addHaar_ball volume _ hr, ENNReal.toReal_ofReal (sq_nonneg r)]

private theorem step (n : ℕ) (s : ℝ) :
    ∃ (r : ℝ) (B : Set Plane), s < r ∧ (n : ℝ) ≤ r ∧ MeasurableSet B ∧ Free B ∧
      B ⊆ ball 0 r \ ball 0 (s + 2) ∧
      limsup best atTop - 2 * (1 / (n + 1 : ℝ)) < fraction B r := by
  let ε := 1 / (n + 1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hf : ∃ᶠ r in atTop, limsup best atTop - ε < best r :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le _ best_nonneg) (by linarith)
  let K := ball (0 : Plane) (s + 2)
  have ht : Tendsto (fun r : ℝ => volume.real K / volume.real (ball (0 : Plane) r))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop area_grows
  obtain ⟨r, hr, hk, hs, hn⟩ := (hf.and_eventually
    ((ht.eventually (gt_mem_nhds he)).and
      ((eventually_gt_atTop s).and (eventually_ge_atTop (n : ℝ))))).exists
  obtain ⟨_, ⟨A, hA, hF, rfl⟩, ha⟩ := exists_lt_of_lt_csSup
    (show (scores r).Nonempty from ⟨_, ∅, MeasurableSet.empty, by simp [Free], rfl⟩) hr
  let B := (A ∩ ball 0 r) \ K
  refine ⟨r, B, hs, hn, (hA.inter measurableSet_ball).diff measurableSet_ball,
    fun x hx y hy => hF x hx.1.1 y hy.1.1, fun _ hx => ⟨hx.1.2, hx.2⟩, ?_⟩
  have inc : A ∩ ball 0 r ⊆ (B ∩ ball 0 r) ∪ K := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inr h
    exact Or.inl ⟨⟨hx, h⟩, hx.2⟩
  have hm := (measureReal_mono (μ := volume) inc
    (measure_union_lt_top (lt_of_le_of_lt (measure_mono inter_subset_right)
      measure_ball_lt_top) measure_ball_lt_top).ne).trans
        (measureReal_union_le _ _)
  have hd := div_le_div_of_nonneg_right hm
    (measureReal_nonneg (μ := volume) (s := ball (0 : Plane) r))
  rw [add_div] at hd
  change fraction A r ≤ fraction B r + _ at hd
  change _ < ε at hk
  change _ - 2 * ε < _
  linarith

private theorem frac_mono {A B : Set Plane} (h : A ⊆ B) (r : ℝ) :
    fraction A r ≤ fraction B r :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter h Subset.rfl)
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne) measureReal_nonneg

/-- Exchange the supremum and limsup, with one Borel witness for the maximum. -/
theorem realize :
    ∃ A : Set Plane, MeasurableSet A ∧ Free A ∧ limsup best atTop ≤ density A := by
  choose next piece hp using step
  let R : ℕ → ℝ := Nat.rec 0 next
  let S (n : ℕ) := piece n (R n)
  have hm : StrictMono R := strictMono_nat_of_lt_succ fun n => (hp n (R n)).1
  have shell (n : ℕ) : S n ⊆ ball 0 (R (n+1)) \ ball 0 (R n + 2) :=
    (hp n (R n)).2.2.2.2.1
  have far {i j : ℕ} (h : i < j) {x y : Plane} (hx : x ∈ S i) (hy : y ∈ S j) :
      dist x y ≠ 1 := by
    have hx' := mem_ball.mp (shell i hx).1
    have hy' := not_lt.mp (mt mem_ball.mpr (shell j hy).2)
    have hij : R (i+1) ≤ R j := hm.monotone h
    intro he
    linarith [dist_triangle y x 0, dist_comm x y]
  let A := ⋃ n, S n
  have hA : MeasurableSet A := MeasurableSet.iUnion fun n => (hp n (R n)).2.2.1
  have hF : Free A := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy i j with h | rfl | h
    · exact far h hi hj
    · exact (hp i (R i)).2.2.2.1 x hi y hj
    · rw [dist_comm]; exact far h hj hi
  refine ⟨A, hA, hF, le_limsup_of_le (isBoundedUnder_of_eventually_le (a := 1)
    (Eventually.of_forall fun r => (div_le_one_of_le₀ (measureReal_mono inter_subset_right measure_ball_ne_top) measureReal_nonneg))) ?_⟩
  intro b hb
  have ht : Tendsto (fun n => R (n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hp n (R n)).2.1) tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => limsup best atTop - 2 * (1 / (n + 1 : ℝ)))
      atTop (𝓝 (limsup best atTop)) := by
    simpa using (tendsto_const_nhds (x := limsup best atTop)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul 2)
  apply le_of_tendsto ht'
  filter_upwards [ht.eventually hb] with n hn
  exact ((hp n (R n)).2.2.2.2.2.le.trans
    (frac_mono (subset_iUnion S n) (R (n+1)))).trans hn

private theorem le_best {A : Set Plane} (hA : NullMeasurableSet A volume)
    (hf : Free A) (r : ℝ) : fraction A r ≤ best r := by
  obtain ⟨B, hs, hm, he⟩ := hA.exists_measurable_subset_ae_eq
  refine le_csSup (bounded r) ⟨B, hm, fun x hx y hy => hf x (hs hx) y (hs hy), ?_⟩
  have eq : volume (B ∩ ball 0 r) = volume (A ∩ ball 0 r) := by
    apply measure_congr
    filter_upwards [he] with x hx
    exact congrArg (fun p : Prop => p ∧ x ∈ ball (0 : Plane) r) hx
  simp only [fraction, Measure.real, eq]

private theorem best_bounded : IsBoundedUnder (· ≤ ·) atTop best := by
  apply isBoundedUnder_of_eventually_le (a := 1)
  refine Eventually.of_forall fun r => csSup_le
    ⟨_, ∅, MeasurableSet.empty, by simp [Free], rfl⟩ ?_
  rintro _ ⟨A, _, _, rfl⟩
  exact div_le_one_of_le₀ (measureReal_mono inter_subset_right measure_ball_ne_top)
    measureReal_nonneg

/-- One Borel set attains the maximum among all Lebesgue-measurable competitors. -/
theorem maximum :
    ∃ A : Set Plane, MeasurableSet A ∧ Free A ∧ density A = limsup best atTop ∧
      ∀ B : Set Plane, NullMeasurableSet B volume → Free B → density B ≤ density A := by
  have upper (B : Set Plane) (hm : NullMeasurableSet B volume) (hf : Free B) :
      density B ≤ limsup best atTop :=
    limsup_le_limsup (Eventually.of_forall (le_best hm hf))
      (isCoboundedUnder_le_of_le _ (nonneg B)) best_bounded
  obtain ⟨A, hm, hf, hd⟩ := realize
  exact ⟨A, hm, hf, le_antisymm (upper A hm.nullMeasurableSet hf) hd,
    fun B hB h => (upper B hB h).trans hd⟩

/-- A strict density bound forces one radius threshold working for every competitor. -/
theorem uniform {c : ℝ}
    (h : ∀ A : Set Plane, MeasurableSet A → Free A → density A < c) :
    ∀ᶠ r in atTop, ∀ B : Set Plane, NullMeasurableSet B volume → Free B → fraction B r < c := by
  obtain ⟨A, hm, hf, hd⟩ := realize
  filter_upwards [eventually_lt_of_limsup_lt (hd.trans_lt (h A hm hf)) best_bounded] with r hr
  exact fun B hB hF => (le_best hB hF r).trans_lt hr


private theorem triangle :
    ∃ u v : Plane, dist 0 u = 1 ∧ dist 0 v = 1 ∧ dist u v = 1 := by
  refine ⟨!₂[1, 0], !₂[1/2, Real.sqrt 3/2], ?_, ?_, ?_⟩ <;>
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, div_pow,
      Real.sq_sqrt]

private theorem pack {A : Set Plane} (hm : MeasurableSet A) (hf : Free A) (r : ℝ) :
    3 * volume.real (A ∩ ball 0 r) ≤ volume.real (ball (0 : Plane) (r+1)) := by
  obtain ⟨u, v, hu, hv, huv⟩ := triangle
  let S := A ∩ ball 0 r
  let T (w : Plane) := (w + ·) ⁻¹' S
  have mes (w) : MeasurableSet (T w) :=
    (hm.inter measurableSet_ball).preimage (measurable_const.add measurable_id)
  have same (w) : volume (T w) = volume S := measure_preimage_add _ _ _
  have fin (w) : volume (T w) ≠ ⊤ := by
    rw [same]
    exact measure_ne_top_of_subset inter_subset_right measure_ball_ne_top
  have sep {w z : Plane} (h : dist w z = 1) : Disjoint (T w) (T z) := by
    refine disjoint_left.mpr fun x hx hy => hf (w+x) hx.1 (z+x) hy.1 ?_
    rwa [dist_add_right]
  have inc {w : Plane} (hw : dist 0 w ≤ 1) : T w ⊆ ball 0 (r+1) := by
    intro x hx
    have h := mem_ball.mp hx.2
    have h' : dist x (w+x) ≤ 1 := by simpa using
      (show dist (0+x) (w+x) ≤ 1 by rwa [dist_add_right])
    apply mem_ball.mpr
    linarith [dist_triangle x (w+x) 0]
  have all := union_subset (union_subset (inc (w := 0) (by simp)) (inc hu.le)) (inc hv.le)
  have h := measureReal_mono (μ := volume) all measure_ball_ne_top
  rw [measureReal_union (disjoint_union_left.mpr ⟨sep hv, sep huv⟩) (mes v)
    (measure_union_lt_top (fin 0).lt_top (fin u).lt_top).ne (fin v),
    measureReal_union (sep hu) (mes u) (fin 0) (fin u)] at h
  simp only [Measure.real, same, S] at h
  unfold Measure.real
  linarith

private theorem third_borel {A : Set Plane} (hm : MeasurableSet A) (hf : Free A) :
    density A ≤ 1 / 3 := by
  have ht : Tendsto (fun r : ℝ => (1 + 1/r)^2 / 3) atTop (𝓝 (1/3 : ℝ)) := by
    have h : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((h.const_add 1).pow 2).div_const 3)
  rw [← ht.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_le _ (nonneg A)) ht.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h := pack hm hf r
  have h' : 0 < 1 + 1/r := by positivity
  have he : r + 1 = (1 + 1/r) * r := by rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  rw [he, Measure.real, Measure.real, Measure.addHaar_ball_mul_of_pos volume _ h' r,
    ENNReal.toReal_mul] at h
  simp only [Plane, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  unfold fraction
  apply (div_le_iff₀ (ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_ne_top)).mpr
  unfold Measure.real
  linarith

/-- An elementary upper bound via three pairwise disjoint translates. -/
theorem third {A : Set Plane} (hm : NullMeasurableSet A volume) (hf : Free A) :
    density A ≤ 1 / 3 := by
  obtain ⟨B, hB, hF, _, hmax⟩ := maximum
  exact (hmax A hm hf).trans (third_borel hB hF)

end JustinSunPrize.JSP000205

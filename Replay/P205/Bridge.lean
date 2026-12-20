import ErdosProblems.Erdos232.PlaneReduction
import Replay.P205.Study

open MeasureTheory Filter Metric Erdos232 JustinSunPrize.JSP000205
namespace Closure205

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The upstream real-valued fraction agrees even at nonpositive radii. -/
theorem sameBall (A : Set Erdos232.Plane) (r : ℝ) :
    fraction A r = ballDensity A r := rfl

theorem sameDensity (A : Set Erdos232.Plane) :
    density A = upperDensity A := rfl

theorem sameFree (A : Set Erdos232.Plane) : Free A ↔ UnitDistanceFree A :=
  ⟨fun h _ hx _ hy => h _ hx _ hy, fun h _ hx _ hy => h hx hy⟩

/-- The upstream Borel supremum equals our window limit without a numerical premise. -/
theorem sameMaximum : Erdos232.m1 = limsup best atTop := by
  obtain ⟨A, hA, hf, hd, hm⟩ := JustinSunPrize.JSP000205.maximum
  have hub : ∀ x ∈ admissibleDensities, x ≤ density A := by
    rintro _ ⟨B, hb, hfree, rfl⟩
    exact hm B hb.nullMeasurableSet ((sameFree B).mpr hfree)
  rw [← hd]
  exact le_antisymm (csSup_le admissibleDensities_nonempty hub)
    (le_csSup (show BddAbove admissibleDensities from ⟨_, hub⟩)
      ⟨A, hA, (sameFree A).mp hf, rfl⟩)

/-- Exact statement of the one torus input, with Haar probability on each circle. -/
def TorusBound : Prop :=
  ∀ {S : Set SquareTorus}, MeasurableSet S → ∀ {L : ℝ}, 0 < L →
    TorusUnitDistanceFree L S → volume.real S ≤ (246993028 / 1000000000 : ℝ)

/-- Borel maximizer among Lebesgue competitors and a strict uniform disk estimate. -/
def Conclusion : Prop :=
  (∃ A : Set Erdos232.Plane, MeasurableSet A ∧ Free A ∧
    density A = limsup best atTop ∧ density A ≤ (246993028 / 1000000000 : ℝ) ∧
    ∀ B, NullMeasurableSet B volume → Free B → density B ≤ density A) ∧
  (∀ B, NullMeasurableSet B volume → Free B → density B < 1 / 4) ∧
  (∀ᶠ r in atTop, ∀ B, NullMeasurableSet B volume → Free B → fraction B r < 1 / 4)

/-- Reduce the full conclusion to the periodic certificate, not a planar estimate. -/
theorem transfer (cert : TorusBound) : Conclusion := by
  obtain ⟨A, hA, ha, hd, hm⟩ := JustinSunPrize.JSP000205.maximum
  have h : density A ≤ (246993028 / 1000000000 : ℝ) := by
    rw [sameDensity]
    apply upperDensity_le_of_all_local_bounds hA (by norm_num)
    intro c r hr
    have hL : 0 < 2 * (r + 1) := by linarith
    have hc := cert (measurableSet_torusCrop hA c r) hL
      (torusCrop_unitDistanceFree ((sameFree A).mp ha) c hr)
    rw [volumeReal_torusCrop hA c hr] at hc
    exact (div_le_iff₀ (sq_pos_of_pos hL)).mp hc
  have q : density A < 1 / 4 := h.trans_lt (by norm_num)
  exact ⟨⟨A, hA, ha, hd, h, hm⟩, fun B hb hf => (hm B hb hf).trans_lt q,
    JustinSunPrize.JSP000205.uniform fun B hb hf =>
      (hm B hb.nullMeasurableSet hf).trans_lt q⟩

end Closure205

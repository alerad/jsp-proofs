import ErdosProblems.Erdos118.Ordinal

open Cardinal Ordinal Erdos118

namespace JSP126

/-- Blue unordered pairs. Values on loops are ignored. Red must contain an
order-embedded copy, not merely an equinumerous subset. -/
def Arrow (α : Ordinal.{0}) (n : ℕ) : Prop :=
  ∀ B : Set (Sym2 α.ToType),
    (∃ e : α.ToType ↪o α.ToType, ∀ x y, x ≠ y → s(e x, e y) ∉ B) ∨
    ∃ S : Set α.ToType, #S = n ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x,y) ∈ B

theorem arrow_iff (α : Ordinal.{0}) (n : ℕ) : Arrow α n ↔ Partition α α n := by
  rw [partition_iff_orderEmbedding]
  constructor
  · intro h G hf
    rcases h G.edgeSet with red | ⟨S, card, blue⟩
    · exact red
    · exact ((cliqueFree_iff_no_cardinal_clique G n).mp hf
        ⟨S, fun _ hx _ hy hne => blue _ hx _ hy hne, card⟩).elim
  · intro h B
    let G := SimpleGraph.fromEdgeSet B
    by_cases hf : G.CliqueFree n
    · obtain ⟨e, he⟩ := h G hf
      exact Or.inl ⟨e, fun x y ne hb => he x y ne
        ⟨hb, e.injective.ne ne⟩⟩
    · rw [cliqueFree_iff_no_cardinal_clique] at hf
      obtain ⟨S, clique, card⟩ := not_not.mp hf
      exact Or.inr ⟨S, card, fun _ hx _ hy ne =>
        (clique hx hy ne).1⟩

end JSP126

namespace JSP126

/-- Exact translation of the pinned pair into a countably infinite
ordinal witness with all blue sizes ≥ 5 ruled out. -/
theorem witness_iff :
    (Partition lambda lambda 3 ∧ ¬ Partition lambda lambda 5) ↔
    (let α : Ordinal.{0} := ω ^ (ω ^ (2 : Ordinal))
     α.card = ℵ₀ ∧ ω < α ∧ Arrow α 3 ∧ ∀ n : ℕ, 5 ≤ n → ¬ Arrow α n) := by
  constructor
  · rintro ⟨pos, neg⟩
    exact ⟨card_lambda, omega_lt_lambda, (arrow_iff lambda 3).mpr pos,
      fun n hn a => neg (partition_mono_finite hn ((arrow_iff lambda n).mp a))⟩
  · rintro ⟨_, _, pos, neg⟩
    exact ⟨(arrow_iff lambda 3).mp pos, fun h => neg 5 le_rfl ((arrow_iff lambda 5).mpr h)⟩

theorem universal_iff :
    (¬ ∀ α : Ordinal.{0}, Arrow α 3 → ∀ n : ℕ, 3 ≤ n → Arrow α n) ↔
    (¬ ∀ α : Ordinal.{0}, Partition α α 3 → ∀ n : ℕ, 3 ≤ n → Partition α α n) := by
  simp only [arrow_iff]

end JSP126

open Lean in
run_elab do
  for name in [``JSP126.arrow_iff, ``JSP126.witness_iff, ``JSP126.universal_iff] do
    let deps ← collectAxioms name
    logInfo m!"{name}: {deps}"
    for d in deps do
      unless [`propext, `Quot.sound, `Classical.choice].contains d do
        throwError "unexpected dependency: {d}"

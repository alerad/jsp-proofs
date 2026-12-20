import Lean
import JSP.P000126.Proof

open Lean JustinSunPrize.JSP000126

/-- Use symmetric functions and explicitly injective cliques, without naming the graph. -/
theorem infiniteGraphCounterexample :
    ∃ (V : Type) (_ : ℕ ↪ V) (E : V → V → Prop),
      (∀ x y, E x y ↔ E y x) ∧ (∀ x, ¬ E x x) ∧
      (∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
        ∃ (d : Bool) (f : Fin 3 ↪ V), ∀ i j, i ≠ j → E (f i) (f j) ∧ c (f i) (f j) = d) ∧
      ∃ c : V → V → Bool, (∀ x y, c x y = c y x) ∧
        ¬ ∃ (d : Bool) (f : Fin 4 ↪ V), ∀ i j, i ≠ j → E (f i) (f j) ∧ c (f i) (f j) = d := by
  obtain ⟨V, inf, E, sym, irr, tri, c, bad⟩ := graph_counterexample
  refine ⟨V, inf, E, fun x y => ⟨sym x y, sym y x⟩, irr, ?_, fun x y => c s(x,y),
    fun _ _ => congrArg c Sym2.eq_swap, ?_⟩
  · intro g hg
    obtain ⟨d, f, hf⟩ := tri (Sym2.lift ⟨g, hg⟩)
    have inj : Function.Injective f := by
      intro i j e
      by_contra ne
      exact irr (f j) (e ▸ (hf i j ne).1)
    exact ⟨d, ⟨f, inj⟩, hf⟩
  · rintro ⟨d, f, hf⟩
    exact bad ⟨d, f, hf⟩

run_elab do
  for name in [``infiniteGraphCounterexample, ``forces_three, ``avoids_four, ``graph_counterexample] do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "Expected a theorem: {name}"
    let dependencies ← collectAxioms thm.name
    logInfo m!"{name}: {dependencies}"
    for dep in dependencies do
      unless [`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on {dep}"

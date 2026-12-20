import Replay.P126.Transport
import ErdosProblems.Erdos118.NegativeFive

open Cardinal Ordinal Erdos118

namespace JSP126

/-- The explicit ordinal has countable cardinality, yet the negative arrow
is for copies of its order type, not copies of ω. -/
theorem larson :
    let α : Ordinal.{0} := ω ^ (ω ^ (2 : Ordinal))
    α.card = ℵ₀ ∧ ω < α ∧ ¬ Arrow α 5 := by
  exact ⟨card_lambda, omega_lt_lambda, fun h => negative_five ((arrow_iff lambda 5).mp h)⟩

/-- Includes the six-clique obstruction from the original implication. -/
theorem no_larger (n : ℕ) (hn : 5 ≤ n) :
    ¬ Arrow (ω ^ (ω ^ (2 : Ordinal.{0}))) n :=
  fun a => negative_five (partition_mono_finite hn ((arrow_iff lambda n).mp a))

/-- Once the negative arrow is known, the universal implication itself
would refute the positive instance in problem 591. -/
theorem implication_excludes_591 :
    (∀ α : Ordinal.{0}, Arrow α 3 → ∀ n : ℕ, 3 ≤ n → Arrow α n) →
    ¬ Arrow (ω ^ (ω ^ (2 : Ordinal.{0}))) 3 := by
  intro h p
  exact larson.2.2 (h lambda p 5 (by decide))

end JSP126

open Lean in
run_elab do
  for name in [``JSP126.arrow_iff, ``JSP126.larson, ``JSP126.no_larger, ``JSP126.implication_excludes_591] do
    let deps ← collectAxioms name
    logInfo m!"{name}: {deps}"
    for d in deps do
      unless [`propext, `Quot.sound, `Classical.choice].contains d do
        throwError "unexpected dependency: {d}"

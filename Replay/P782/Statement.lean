import Replay.P782.Exact

namespace Check782

/-- Three entries, each nonzero and square-full. Repetitions are allowed. -/
def Representation (n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = 3 ∧ l.sum = n ∧
    ∀ x ∈ l, x ≠ 0 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ x → p * p ∣ x

open JustinSunPrize.JSP000782 in
theorem of_triple {n : ℕ}
    (h : ∃ a b c : ℕ, Good a ∧ Good b ∧ Good c ∧ a + b + c = n) :
    Representation n := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h
  refine ⟨[a,b,c], rfl, by simp [add_assoc], ?_⟩
  intro x hx
  have hg : Good x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  exact ⟨Nat.ne_of_gt hg.1, fun p hp hd => by simpa only [pow_two] using hg.2 p hp hd⟩

end Check782

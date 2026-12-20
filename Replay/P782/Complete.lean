import Replay.P782.Exact
import ErdosProblems.Erdos941.FinalAssembly
import ErdosProblems.Erdos941.SphereMass

open Erdos941 JustinSunPrize.JSP000782

/-- Exactly three positive powerful integers, repetitions allowed. -/
theorem exact_three_powerful :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a b c : ℕ,
      (0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p^2 ∣ a) ∧
      (0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p^2 ∣ b) ∧
      (0 < c ∧ ∀ p : ℕ, p.Prime → p ∣ c → p^2 ∣ c) ∧ a+b+c=n := by
  refine assemble (abundance spherePoints (fun _ _ h => mem_spherePoints.mp h)
    (exists_sphereCount_lower_four_free (δ:=1/4) (by norm_num)))
    exists_eventually_representable ?_ ?_ ?_
  · intro m hm
    obtain ⟨x,y,z,h⟩ := three_squares_four_free (n:=2*m) (by omega) (by omega) (by omega)
    exact four_mul_form_of_two_mul_squares (A:=x) (B:=y) (C:=z) (by simpa using h)
  · obtain ⟨A,_,ha⟩ := exists_large_five_sphere_target
    obtain ⟨B,_,hb⟩ := exists_large_thirteen_sphere_target
    refine ⟨A+B,fun n hn h8 h3 => ?_⟩
    have h8' : (n:ℤ)%8 = 7 := by omega
    rcases odd_seven_mod_eight_three_unit h8 h3 with u|u
    · obtain ⟨v,h,k⟩ := ha (5*n) (by omega) (by omega) (by omega) (by omega) (dvd_mul_right _ _)
      have e : norm3 v.1 v.2.1 v.2.2 = 5*(n:ℤ) := by simpa [tripleNorm] using h
      obtain ⟨x,y,z,f⟩ := sphere_five_to_form e k
      exact fiveOrThirteen f h8' (.inl rfl)
    · obtain ⟨v,h,k⟩ := hb (13*n) (by omega) (by omega) (by omega) (by omega) (dvd_mul_right _ _)
      have e : norm3 v.1 v.2.1 v.2.2 = 13*(n:ℤ) := by simpa [tripleNorm] using h
      obtain ⟨x,y,z,f⟩ := sphere_thirteen_to_form e k
      exact fiveOrThirteen f h8' (.inr rfl)
  · obtain ⟨A,_,ha⟩ := exists_large_seven_sphere_target
    obtain ⟨B,_,hb⟩ := exists_large_fourteen_sphere_target
    refine ⟨3*(A+B),fun n hn h8 h3 h9 => ?_⟩
    have eq : (3:ℤ)*((n/3:ℕ):ℤ) = n := by omega
    rcases odd_seven_mod_eight_exactly_one_three h8 h3 h9 with u|u
    · obtain ⟨v,h,k⟩ := ha (7*(n/3)) (by omega) (by omega) (by omega) (dvd_mul_right _ _)
      have e : norm3 v.1 v.2.1 v.2.2 = 7*((n/3:ℕ):ℤ) := by simpa [tripleNorm] using h
      obtain ⟨x,y,z,f⟩ := seven_target_to_form e k
      rw [eq] at f
      exact seven f (by omega)
    · obtain ⟨v,h,k⟩ := hb (14*(n/3)) (by omega) (by omega) (by omega) (by omega)
      have e : norm3 v.1 v.2.1 v.2.2 = 14*((n/3:ℕ):ℤ) := by simpa [tripleNorm] using h
      obtain ⟨x,y,z,f⟩ := fourteen_target_to_form e k
      rw [eq] at f
      exact fourteen f (by omega)

#print axioms exact_three_powerful

open Lean in
run_elab do
  for dep in ← collectAxioms ``exact_three_powerful do
    unless [`propext, `Quot.sound, `Classical.choice].contains dep do
      throwError "Unexpected dependency: {dep}"

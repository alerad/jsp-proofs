module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Exact positive summands for the ternary forms of Erdős 941. -/
@[expose] public section
namespace JustinSunPrize.JSP000782

def P (x : ℤ) := 0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x.natAbs → p^2 ∣ x.natAbs
def Three (n : ℤ) := ∃ x y z, P x ∧ P y ∧ P z ∧ x + y + z = n

theorem mul {x y : ℤ} (a : P x) (b : P y) : P (x*y) := by
  refine ⟨mul_pos a.1 b.1, fun p hp h => ?_⟩
  rw [Int.natAbs_mul] at h ⊢
  rcases hp.dvd_mul.mp h with h|h
  · exact dvd_mul_of_dvd_left (a.2 p hp h) _
  · exact dvd_mul_of_dvd_right (b.2 p hp h) _

theorem sq {x : ℤ} (h : x ≠ 0) : P (x^2) := by
  refine ⟨sq_pos_of_ne_zero h, fun p hp d => ?_⟩
  rw [Int.natAbs_pow] at d ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) _

theorem cube {x : ℤ} (h : 0 < x) : P (x^3) := by
  refine ⟨pow_pos h _, fun p hp d => ?_⟩
  rw [Int.natAbs_pow] at d ⊢
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) 2).trans (pow_dvd_pow _ (by decide))

theorem scale {m n : ℤ} (h : P m) (t : Three n) : Three (m*n) := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := t
  exact ⟨_,_,_,mul h u,mul h v,mul h w,by ring⟩

theorem p4 : P 4 := sq (x:=2) (by decide)
theorem p8 : P 8 := cube (x:=2) (by decide)

theorem split8 {a b : ℤ} (h : P a) (k : P b) : Three (a+8*b) :=
  ⟨_,_,_,h,mul p4 k,mul p4 k,by ring⟩

theorem split9 {x y : ℤ} (a : x ≠ 0) (b : y ≠ 0) (d : 3 ∣ x) :
    Three (x^2+y^2) := by
  obtain ⟨t,rfl⟩ := d
  have ht := sq (x:=t) (by intro e; simp [e] at a)
  exact ⟨_,_,_,ht,mul p8 ht,sq b,by ring⟩

private theorem turn {x y : ℤ} (d : 3 ∣ x+y) (h : x+y ≠ 0)
    (a : x ≠ 2*y) (b : y ≠ 2*x) : Three (x^2+y^2) := by
  obtain ⟨t,ht⟩ := d
  refine ⟨_,_,_,sq (x:=x-2*t) (by omega),sq (x:=y-2*t) (by omega),
    sq (x:=2*t) (by omega),?_⟩
  linear_combination -4*t*ht

theorem pair {x y : ℤ} (a : x ≠ 0) (b : y ≠ 0) (u : x^2 ≠ y^2)
    (v : x^2 ≠ 4*y^2) (w : y^2 ≠ 4*x^2) : Three (x^2+y^2) := by
  by_cases h : 3 ∣ x
  · exact split9 a b h
  by_cases k : 3 ∣ y
  · rw [add_comm]; exact split9 b a k
  have aux (z : ℤ) (e : z^2 = y^2) (d : 3 ∣ x+z) : Three (x^2+y^2) := by
    rw [← e]
    apply turn d
    · intro f; apply u; rw [show x = -z by omega, neg_sq, e]
    · intro f; apply v; rw [f, mul_pow, e]; ring
    · intro f; apply w; rw [← e,f,mul_pow]; ring
  by_cases d : 3 ∣ x+y
  · exact aux y rfl d
  have rx : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have ry : y % 3 = 1 ∨ y % 3 = 2 := by omega
  exact aux (-y) (neg_sq _) (by rcases rx with r|r <;> rcases ry with s|s <;> omega)



open Classical in
private noncomputable def root (n : ℤ) : ℤ :=
  if h : ∃ t : ℤ, t^2 = n then h.choose else 0

private noncomputable def exceptional (n : ℤ) : Finset ℤ :=
  {0, root n, -root n, root (n/2), -root (n/2),
    root (n/5), -root (n/5), root (4*n/5), -root (4*n/5)}

private theorem badCoord {x y z n : ℤ} (e : x^2+y^2+z^2=n) (h : ¬ Three n) :
    x ∈ exceptional n := by
  have aux (t : ℤ) (ht : x^2=t) : x = root t ∨ x = -root t := by
    have ht' : ∃ a : ℤ, a^2=t := ⟨x,ht⟩
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    unfold root
    simp only [ht', ↓reduceDIte]
    exact ht.trans ht'.choose_spec.symm
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton]
  by_cases a : x = 0
  · exact .inl a
  have two (t : ℤ) (et : x^2+t^2=n) :
      x^2=n ∨ x^2=n/2 ∨ x^2=n/5 ∨ x^2=4*n/5 := by
    by_cases b : t = 0
    · simp [b] at et; exact .inl et
    by_contra k
    apply h
    rw [← et]
    push Not at k
    exact pair a b (by omega) (by omega) (by omega)
  have bad : x^2=n ∨ x^2=n/2 ∨ x^2=n/5 ∨ x^2=4*n/5 := by
    by_cases b : y = 0
    · exact two z (by simpa [b] using e)
    by_cases c : z = 0
    · exact two y (by simpa [c] using e)
    exact (h ⟨_,_,_,sq a,sq b,sq c,e⟩).elim
  rcases bad with k|k|k|k <;> have := aux _ k <;> tauto

def Rich (n : ℕ) := ∃ s : Finset (ℤ × ℤ × ℤ), 729 < s.card ∧
  ∀ v ∈ s, v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)

/-- Uniformly few points can lie on exceptional lines. -/
theorem rich_three {n : ℕ} (r : Rich n) : Three n := by
  obtain ⟨s,hs,he⟩ := r
  by_contra h
  let a := exceptional n
  have ha : a.card ≤ 9 := by
    unfold a exceptional
    repeat apply le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    simp
  have sub : s ⊆ a ×ˢ (a ×ˢ a) := by
    rintro ⟨x,y,z⟩ hv
    have e : x^2+y^2+z^2=(n:ℤ) := he _ hv
    exact Finset.mem_product.mpr ⟨badCoord e h,Finset.mem_product.mpr
      ⟨badCoord (y:=x) (z:=z) (by dsimp; omega) h,badCoord (y:=x) (z:=y) (by dsimp; omega) h⟩⟩
  have b := Finset.card_le_card sub
  rw [Finset.card_product, Finset.card_product] at b
  exact (not_lt_of_ge (b.trans (Nat.mul_le_mul ha (Nat.mul_le_mul ha ha)))) hs


private theorem mod16 (x : ℤ) :
    x^2%16=0 ∨ x^2%16=1 ∨ x^2%16=4 ∨ x^2%16=9 := by
  rw [pow_two, Int.mul_emod]
  have l : 0 ≤ x%16 := by omega
  have u : x%16 < 16 := by omega
  interval_cases x%16 <;> decide

private theorem mod9 (x : ℤ) :
    x^2%9=0 ∨ x^2%9=1 ∨ x^2%9=4 ∨ x^2%9=7 := by
  rw [pow_two, Int.mul_emod]
  have l : 0 ≤ x%9 := by omega
  have u : x%9 < 9 := by omega
  interval_cases x%9 <;> decide

theorem four {x y z n : ℤ} (e : x^2+y^2+8*z^2=n) (hn : n%16=12) : Three n := by
  have c : z ≠ 0 := by
    intro h
    simp [h] at e
    rcases mod16 x with a|a|a|a <;> rcases mod16 y with b|b|b|b <;> omega
  rw [← e]
  by_cases a : x = 0
  · have b : y ≠ 0 := by intro h; simp [a,h] at e; omega
    simpa [a] using split8 (sq b) (sq c)
  by_cases b : y = 0
  · simpa [b] using split8 (sq a) (sq c)
  exact ⟨_,_,_,sq a,sq b,mul p8 (sq c),rfl⟩

theorem fiveOrThirteen {x y z n d : ℤ} (e : x^2+y^2+d*z^2=n) (hn : n%8=7)
    (hd : d=125 ∨ d=2197) : Three n := by
  have r (t : ℤ) : t^2%8=0 ∨ t^2%8=1 ∨ t^2%8=4 := by
    rcases mod16 t with h|h|h|h <;> omega
  have ab (a b : ℤ) (f : b^2+d*a^2=n) : False := by
    rcases hd with h|h <;> subst d <;>
      rcases r a with u|u|u <;> rcases r b with v|v|v <;> omega
  have a : x ≠ 0 := by intro h; exact ab z y (by simpa [h] using e)
  have b : y ≠ 0 := by intro h; exact ab z x (by simpa [h] using e)
  have c : z ≠ 0 := by
    intro h; simp [h] at e
    rcases r x with u|u|u <;> rcases r y with v|v|v <;> omega
  have pd : P d := by
    rcases hd with rfl|rfl
    · exact cube (x:=5) (by decide)
    · exact cube (x:=13) (by decide)
  exact ⟨_,_,_,sq a,sq b,mul pd (sq c),e⟩

theorem seven {x y z n : ℤ} (e : 8*x^2+216*y^2+343*z^2=n) (hn : n%72=15) :
    Three n := by
  have c : z ≠ 0 := by intro h; simp [h] at e; omega
  have pc := mul (cube (x:=7) (by decide)) (sq c)
  by_cases a : x = 0
  · have b : y ≠ 0 := by
      intro h; simp [h,a] at e
      rcases mod9 z with u|u|u|u <;> omega
    rw [← e, a, show 8*(0:ℤ)^2+216*y^2+343*z^2 = 7^3*z^2+8*(3^3*y^2) by ring]
    exact split8 pc (mul (cube (by decide)) (sq b))
  by_cases b : y = 0
  · rw [← e,b,show 8*x^2+216*(0:ℤ)^2+343*z^2=7^3*z^2+8*x^2 by ring]
    exact split8 pc (sq a)
  exact ⟨_,_,_,mul p8 (sq a),mul (cube (x:=6) (by decide)) (sq b),pc,e⟩

theorem fourteen {x y z n : ℤ} (e : x^2+27*y^2+2744*z^2=n) (hn : n%72=39) :
    Three n := by
  have a : x ≠ 0 := by
    intro h; simp [h] at e; rcases mod9 z with u|u|u|u <;> omega
  have c : z ≠ 0 := by
    intro h; simp [h] at e; rcases mod9 x with u|u|u|u <;> omega
  by_cases b : y = 0
  · rw [← e,b,show x^2+27*(0:ℤ)^2+2744*z^2=x^2+8*(7^3*z^2) by ring]
    exact split8 (sq a) (mul (cube (by decide)) (sq c))
  exact ⟨_,_,_,sq a,mul (cube (x:=3) (by decide)) (sq b),
    mul (cube (x:=14) (by decide)) (sq c),e⟩


def Good (a : ℕ) := 0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p^2 ∣ a
def Short (n : ℕ) := ∃ l : List ℕ, 1 ≤ l.length ∧ l.length ≤ 3 ∧
  (∀ a ∈ l, Good a) ∧ l.sum = n

private theorem up {a : ℕ} (h : Good a) : P a := ⟨by exact_mod_cast h.1, h.2⟩

theorem sixteen {n : ℕ} (s : Short n) : Three (16*(n:ℤ)) := by
  obtain ⟨l,h,k,t,rfl⟩ := s
  match l with
  | [] => simp at h
  | [a] =>
    have ha := up (t a (by simp))
    simp only [List.sum_cons,List.sum_nil,add_zero]
    exact ⟨_,_,_,mul p4 ha,mul p4 ha,mul p8 ha,by ring⟩
  | [a,b] =>
    have ha := up (t a (by simp))
    have hb := up (t b (by simp))
    simp only [List.sum_cons,List.sum_nil,add_zero,Nat.cast_add]
    exact ⟨_,_,_,mul p8 ha,mul p8 ha,mul (sq (x:=4) (by decide)) hb,by ring⟩
  | [a,b,c] =>
    apply scale (sq (x:=4) (by decide))
    exact ⟨_,_,_,up (t a (by simp)),up (t b (by simp)),up (t c (by simp)),by simp [add_assoc]⟩
  | _::_::_::_::_ => simp at k; omega

theorem abundance (s : ℕ → Finset (ℤ × ℤ × ℤ))
    (hs : ∀ n, ∀ v ∈ s n, v.1^2+v.2.1^2+v.2.2^2=(n:ℤ))
    (mass : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ¬4 ∣ n → n%8 ≠ 7 →
      c * (n : ℝ) ^ (1/2 - (1/4:ℝ)) ≤ ((s n).card:ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, ¬4 ∣ n → n%8 ≠ 7 → Rich n := by
  obtain ⟨c,hc,h⟩ := mass
  have lim := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 - 1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (lim.eventually (Filter.eventually_gt_atTop (729/c)))
  refine ⟨N,fun n hn u v => ⟨s n,?_,hs n⟩⟩
  have b := (div_lt_iff₀ hc).mp (hN n hn)
  rw [mul_comm] at b
  exact_mod_cast b.trans_le (h n (by omega) u v)

/-- Assembly interface. The four residue classes use the upstream sphere maps
before their zero coordinates are discarded. -/
theorem assemble
    (rich : ∃ N : ℕ, ∀ n ≥ N, ¬4 ∣ n → n%8 ≠ 7 → Rich n)
    (short : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, Short n)
    (even : ∀ m : ℕ, m%8=7 → ∃ x y z : ℤ, x^2+y^2+8*z^2=4*(m:ℤ))
    (unit : ∃ N : ℕ, ∀ n ≥ N, n%8=7 → ¬3 ∣ n → Three n)
    (single : ∃ N : ℕ, ∀ n ≥ N, n%8=7 → 3 ∣ n → ¬9 ∣ n → Three n) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a b c : ℕ, Good a ∧ Good b ∧ Good c ∧ a+b+c=n := by
  obtain ⟨R,r⟩ := rich
  obtain ⟨S,_,s⟩ := short
  obtain ⟨U,u⟩ := unit
  obtain ⟨D,d⟩ := single
  refine ⟨27*R+16*S+9*U+D,fun n hn => ?_⟩
  have t : Three n := by
    by_cases h16 : 16 ∣ n
    · rw [show (n:ℤ)=16*((n/16:ℕ):ℤ) by omega]
      exact sixteen (s _ (by omega))
    by_cases h4 : 4 ∣ n
    · rw [show (n:ℤ)=4*((n/4:ℕ):ℤ) by omega]
      by_cases k : n/4%8=7
      · obtain ⟨x,y,z,e⟩ := even _ k
        exact four e (by omega)
      exact scale p4 (rich_three (r _ (by omega) (by omega) k))
    by_cases h8 : n%8=7
    · by_cases h27 : 27 ∣ n
      · rw [show (n:ℤ)=27*((n/27:ℕ):ℤ) by omega]
        exact scale (cube (x:=3) (by decide)) (rich_three (r (n/27) (by omega) (by omega) (by omega)))
      by_cases h9 : 9 ∣ n
      · rw [show (n:ℤ)=9*((n/9:ℕ):ℤ) by omega]
        exact scale (sq (x:=3) (by decide)) (u (n/9) (by omega) (by omega) (by omega))
      by_cases h3 : 3 ∣ n
      · exact d n (by omega) h8 h3 h9
      exact u n (by omega) h8 h3
    exact rich_three (r n (by omega) h4 h8)
  obtain ⟨x,y,z,a,b,c,e⟩ := t
  have down (w : ℤ) (p : P w) : Good w.natAbs := ⟨by have := p.1; omega,p.2⟩
  exact ⟨_,_,_,down _ a,down _ b,down _ c,by have := a.1; have := b.1; have := c.1; omega⟩

end JustinSunPrize.JSP000782

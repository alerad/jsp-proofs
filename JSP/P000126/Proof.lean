module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-! JSP-000126: the literal graph question, not the asymmetric ordinal arrow. -/

@[expose] public section
namespace JustinSunPrize.JSP000126

/-- Values on nonedges are irrelevant. Adjacency forces the vertices to be distinct. -/
def Mono {V : Type} (G : V → V → Prop) (c : Sym2 V → Bool) (n : ℕ) : Prop :=
  ∃ (b : Bool) (f : Fin n → V), ∀ i j, i ≠ j → G (f i) (f j) ∧ c s(f i, f j) = b

abbrev Vertex := Fin 6 × ℕ

def parts (x y : Vertex) : Prop := x.1 ≠ y.1

private theorem three (g : Fin 5 → Bool) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g a = g b ∧ g a = g c := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => g i = true)
  have pick : ∃ d : Bool, 2 < (Finset.univ.filter (fun i => g i = d)).card := by
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    by_cases t : 2 < (Finset.univ.filter (fun i => g i = true)).card
    · exact ⟨true, t⟩
    · exact ⟨false, by omega⟩
  obtain ⟨d, hd⟩ := pick
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  exact ⟨a,b,c,ab,ac,bc,ha.trans hb.symm,ha.trans hc.symm⟩

private theorem triangle (c : Sym2 Vertex → Bool) (x y z : Vertex) (d : Bool)
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1)
    (a : c s(x,y) = d) (b : c s(x,z) = d) (e : c s(y,z) = d) : Mono parts c 3 := by
  let f : Fin 3 → Vertex := fun i => if i = 0 then x else if i = 1 then y else z
  refine ⟨d, f, ?_⟩
  intro i j h
  have a' : c s(y,x) = d := Sym2.eq_swap ▸ a
  have b' : c s(z,x) = d := Sym2.eq_swap ▸ b
  have e' : c s(z,y) = d := Sym2.eq_swap ▸ e
  fin_cases i <;> fin_cases j <;>
    simp_all [parts, f, Ne.symm xy, Ne.symm xz, Ne.symm yz]

/-- Restrict to a transversal. Three edges at the first vertex share a color;
either one base edge matches, or the base triangle has the opposite color. -/
theorem forces_three (c : Sym2 Vertex → Bool) : Mono parts c 3 := by
  let o : Vertex := (0,0)
  let v : Fin 5 → Vertex := fun i => (i.succ,0)
  obtain ⟨i,j,k,ij,ik,jk,a,b⟩ := three (fun i => c s(o,v i))
  let d := c s(o,v i)
  have sep (u w : Fin 5) (h : u ≠ w) : (v u).1 ≠ (v w).1 := by simpa [v] using h
  have nz (u : Fin 5) : o.1 ≠ (v u).1 := (Fin.succ_ne_zero u).symm
  by_cases p : c s(v i,v j) = d
  · exact triangle c o _ _ d (nz i) (nz j) (sep i j ij) rfl a.symm p
  by_cases q : c s(v i,v k) = d
  · exact triangle c o _ _ d (nz i) (nz k) (sep i k ik) rfl b.symm q
  by_cases r : c s(v j,v k) = d
  · exact triangle c o _ _ d (nz j) (nz k) (sep j k jk) a.symm b.symm r
  have flip (t : Bool) (h : t ≠ d) : t = !d := by cases t <;> cases hd : d <;> simp_all
  exact triangle c _ _ _ (!d) (sep i j ij) (sep i k ik) (sep j k jk)
    (flip _ p) (flip _ q) (flip _ r)

def half (x : Vertex) : Fin 2 := ⟨x.1.val / 3, by omega⟩
def slot (x : Vertex) : Fin 3 := ⟨x.1.val % 3, by omega⟩

def splitColor : Sym2 Vertex → Bool :=
  Sym2.lift ⟨fun x y => decide (half x = half y), by intro x y; simp [eq_comm]⟩

/-- Cross-half cliques inject into two halves; within-half cliques inject into three slots. -/
theorem avoids_four : ¬ Mono parts splitColor 4 := by
  rintro ⟨b,f,h⟩
  change ∀ i j, i ≠ j → (f i).1 ≠ (f j).1 ∧ decide (half (f i) = half (f j)) = b at h
  cases b
  · have inj : Function.Injective (fun i => half (f i)) := by
      intro i j he
      by_contra ne
      simpa [he] using (h i j ne).2
    simpa using Fintype.card_le_of_injective _ inj
  · have inj : Function.Injective (fun i => slot (f i)) := by
      intro i j he
      by_contra ne
      have hh := of_decide_eq_true (h i j ne).2
      apply (h i j ne).1
      simp only [half, slot, Fin.mk.injEq] at hh he
      apply Fin.ext
      omega
    simpa using Fintype.card_le_of_injective _ inj

theorem graph_counterexample :
    ∃ (V : Type) (_ : ℕ ↪ V) (G : V → V → Prop),
      (∀ x y, G x y → G y x) ∧ (∀ x, ¬ G x x) ∧
      (∀ c, Mono G c 3) ∧ ∃ c, ¬ Mono G c 4 :=
  ⟨Vertex, ⟨fun n => (0,n), fun _ _ h => congrArg Prod.snd h⟩,
    parts, fun _ _ h => Ne.symm h, fun _ h => h rfl, forces_three, splitColor, avoids_four⟩

end JustinSunPrize.JSP000126

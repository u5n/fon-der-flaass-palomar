-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedBest
public import FonDerFlaassV2.ShiftedDefs

@[expose] public section

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

theorem noCore_score_nonpos {G : V → V → Prop} {S A B : Finset V} (t : ℤ)
    (hno : ¬hasCore G S t) (hAS : A⊆S) (hBS : B⊆S) (hd : Disjoint A B)
    (ha : t≤(A.card : ℤ)) (hb : t≤(B.card : ℤ)) : score G A B t≤0 := by
  by_contra! hp
  have hprod : 0<((A.card : ℤ)-t)*((B.card : ℤ)-t) :=
    (err_nonneg G A B).trans_lt (sub_pos.mp hp)
  have ha' : t<(A.card : ℤ) := by
    by_contra! h
    have he : (A.card : ℤ)-t=0 := by omega
    rw [he,zero_mul] at hprod
    omega
  have hb' : t<(B.card : ℤ) := by
    by_contra! h
    have he : (B.card : ℤ)-t=0 := by omega
    rw [he,mul_zero] at hprod
    omega
  exact hno ⟨A,B,hAS,hBS,hd,ha',hb',hp⟩

private theorem zeroCore_cap_left {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t α β : ℤ) (hno : ¬hasCore G S t)
    (hAS : A⊆S) (hBS : B⊆S) (hd : Disjoint A B)
    (hα : 0≤α) (hβ : 0≤β) (ha : (A.card : ℤ)=t+α) (hb : (B.card : ℤ)=t+β)
    (hz : score G A B t=0) (u : V) (hu : u∈A) :
    deg (adj G) A u + deg (fun v w => ¬adj G v w) B u≤β := by
  by_cases hα0 : α=0
  · have he : err G A B=0 := by
      unfold score at hz
      rw [ha,hb,hα0] at hz
      nlinarith only [hz]
    have hJ := coreJ_arcs_adj ho hd
    rw [he,mul_zero] at hJ
    have huU : u∈A∪B := mem_union_left B hu
    have hle : deg (jj G A B) (A∪B) u≤arcs (jj G A B) (A∪B) :=
      single_le_sum (fun v _ => deg_nonneg (jj G A B) (A∪B) v) huU
    rw [hJ,←coreJ_adj,coreJ_deg_left (adj G) hd hu] at hle
    omega
  · have hec : ((A.erase u).card : ℤ)=(A.card : ℤ)-1 := by
      have h := card_erase_add_one hu
      omega
    have hp := noCore_score_nonpos t hno ((erase_subset u A).trans hAS) hBS
      (hd.mono_left (erase_subset u A)) (by omega) (by omega)
    rw [score_erase_left ho A B t u hu,hz,hb] at hp
    omega

theorem zeroCore_caps {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t α β : ℤ) (hno : ¬hasCore G S t)
    (hAS : A⊆S) (hBS : B⊆S) (hd : Disjoint A B)
    (hα : 0≤α) (hβ : 0≤β) (ha : (A.card : ℤ)=t+α) (hb : (B.card : ℤ)=t+β)
    (hz : score G A B t=0) :
    (∀ u∈A, deg (jj G A B) (A∪B) u≤β) ∧
      (∀ u∈B, deg (jj G A B) (A∪B) u≤α) := by
  constructor
  · intro u hu
    rw [←coreJ_adj,coreJ_deg_left (adj G) hd hu]
    exact zeroCore_cap_left ho t α β hno hAS hBS hd hα hβ ha hb hz u hu
  · intro u hu
    rw [←coreJ_adj,coreJ_deg_right (adj G) hd hu]
    exact zeroCore_cap_left ho t β α hno hBS hAS hd.symm hβ hα hb ha
      (by rw [score_swap]; exact hz) u hu

theorem zeroCore_extend {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t : ℤ) (hno : ¬hasCore G (A∪B∪C) t)
    (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (ha : t≤(A.card : ℤ)) (hb : t≤(B.card : ℤ)) (hz : score G A B t=0)
    (U : Finset V) (hu : U⊆C) :
    0≤(∑ z∈U, 2*outerDelta (adj G) A B t z) +
      ∑ z∈U, ∑ w∈U, outerBias (adj G) (outerType (adj G) A B) z w := by
  apply score_extend ho t _ hd hc ha hb U hu
  intro X Y hx hy hxy htx hty
  rw [hz]
  exact noCore_score_nonpos t hno hx hy hxy htx hty

theorem zeroCore_max {G : V → V → Prop} {S : Finset V} (t : ℤ)
    (h : WeakCore G S t) :
    ∃ A B : Finset V, A⊆S ∧ B⊆S ∧ Disjoint A B ∧
      t≤(A.card : ℤ) ∧ t≤(B.card : ℤ) ∧ 1≤(A.card : ℤ)+B.card-2*t ∧
      score G A B t=0 ∧
      ∀ X Y : Finset V, X⊆S → Y⊆S → Disjoint X Y →
        t≤(X.card : ℤ) → t≤(Y.card : ℤ) → score G X Y t=0 →
        (X.card : ℤ)+Y.card≤(A.card : ℤ)+B.card := by
  let Q := (S.powerset ×ˢ S.powerset).filter (fun p =>
    Disjoint p.1 p.2 ∧ t≤(p.1.card : ℤ) ∧ t≤(p.2.card : ℤ) ∧ score G p.1 p.2 t=0)
  have hmem (A B : Finset V) : (A,B)∈Q ↔
      A⊆S ∧ B⊆S ∧ Disjoint A B ∧ t≤(A.card : ℤ) ∧ t≤(B.card : ℤ) ∧
        score G A B t=0 := by simp [Q,and_assoc]
  obtain ⟨A,B,ha,hb,hd,hta,htb,hR,hz⟩ := h
  have hab : (A,B)∈Q := (hmem A B).mpr ⟨ha,hb,hd,hta,htb,hz⟩
  obtain ⟨⟨X,Y⟩,hxy,hmax⟩ :=
    exists_max_image Q (fun p => (p.1.card : ℤ)+p.2.card) ⟨_,hab⟩
  obtain ⟨hx,hy,hdxy,htx,hty,hzxy⟩ := (hmem X Y).mp hxy
  have hsize := hmax (A,B) hab
  refine ⟨X,Y,hx,hy,hdxy,htx,hty,by dsimp at hsize; omega,hzxy,?_⟩
  intro A' B' ha' hb' hd' hta' htb' hz'
  exact hmax (A',B') ((hmem A' B').mpr ⟨ha',hb',hd',hta',htb',hz'⟩)

theorem score_insert_left {G : V → V → Prop} (ho : oriented G)
    (A B : Finset V) (t : ℤ) (z : V) (hz : z∉A) :
    score G (insert z A) B t = score G A B t -
      (deg (adj G) A z-deg (adj G) B z+t) := by
  have he := score_erase_left ho (insert z A) B t z (mem_insert_self z A)
  have hg : deg (adj G) (insert z A) z=deg (adj G) A z := by
    unfold deg
    rw [sum_insert hz]
    simp [bit,(adj_symm0 ho).1 z]
  rw [erase_insert hz,hg] at he
  have hd := coord_deg_compl (adj G) B z
  omega

private theorem zeroCore_insert_strict {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t : ℤ) (hno : ¬hasCore G S t)
    (hAS : A⊆S) (hBS : B⊆S) (hd : Disjoint A B)
    (ha : t≤(A.card : ℤ)) (hb : t≤(B.card : ℤ)) (hz : score G A B t=0)
    (hmax : ∀ X Y : Finset V, X⊆S → Y⊆S → Disjoint X Y →
      t≤(X.card : ℤ) → t≤(Y.card : ℤ) → score G X Y t=0 →
      (X.card : ℤ)+Y.card≤(A.card : ℤ)+B.card)
    (z : V) (hzS : z∈S) (hzA : z∉A) (hzB : z∉B) :
    1≤deg (adj G) A z-deg (adj G) B z+t := by
  have hsub : insert z A⊆S := insert_subset hzS hAS
  have hdis : Disjoint (insert z A) B := disjoint_insert_left.mpr ⟨hzB,hd⟩
  have hcard : ((insert z A).card : ℤ)=(A.card : ℤ)+1 := by
    rw [card_insert_of_notMem hzA,Nat.cast_add,Nat.cast_one]
  have hp := noCore_score_nonpos t hno hsub hBS hdis (by omega) hb
  have hne : score G (insert z A) B t≠0 := by
    intro he
    have hm := hmax (insert z A) B hsub hBS hdis (by omega) hb he
    omega
  have he := score_insert_left ho A B t z hzA
  rw [hz] at he
  omega

theorem zeroCore_delta_strict {G : V → V → Prop} (ho : oriented G)
    {S A B : Finset V} (t : ℤ) (hno : ¬hasCore G S t)
    (hAS : A⊆S) (hBS : B⊆S) (hd : Disjoint A B)
    (ha : t≤(A.card : ℤ)) (hb : t≤(B.card : ℤ)) (hz : score G A B t=0)
    (hmax : ∀ X Y : Finset V, X⊆S → Y⊆S → Disjoint X Y →
      t≤(X.card : ℤ) → t≤(Y.card : ℤ) → score G X Y t=0 →
      (X.card : ℤ)+Y.card≤(A.card : ℤ)+B.card)
    (z : V) (hzS : z∈S) (hzU : z∉A∪B) :
    1≤outerDelta (adj G) A B t z := by
  have hzA : z∉A := fun h => hzU (mem_union_left B h)
  have hzB : z∉B := fun h => hzU (mem_union_right A h)
  unfold outerDelta
  split
  · exact zeroCore_insert_strict ho t hno hAS hBS hd ha hb hz hmax z hzS hzA hzB
  · apply zeroCore_insert_strict ho t hno hBS hAS hd.symm hb ha
      (by rw [score_swap]; exact hz) ?_ z hzS hzB hzA
    intro X Y hx hy hxy htx hty hzero
    have hh := hmax X Y hx hy hxy htx hty hzero
    omega

end FonDerFlaassV2

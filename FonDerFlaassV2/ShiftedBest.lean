-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedRepair
public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.CoordDelete
public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.CoordExpand
public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.CoreOuterBridge

@[expose] public section

/-!
# Choosing the smallest maximum-score core

Maximizing the score itself gives the extension inequality. Minimizing
the total size among ties makes the one-vertex degree bounds strict.
-/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {S A B C : Finset V} {t : ℤ}

def ScoreBest (G : V → V → Prop) (S A B : Finset V) (t : ℤ) : Prop :=
  ∀ X Y : Finset V, X⊆S → Y⊆S → Disjoint X Y → t≤(X.card : ℤ) → t≤(Y.card : ℤ) →
    score G X Y t ≤ score G A B t ∧
    (score G X Y t = score G A B t → A.card+B.card ≤ X.card+Y.card)

theorem ScoreBest.swap (h : ScoreBest G S A B t) : ScoreBest G S B A t := by
  intro X Y hx hy hd hxt hyt
  rw [score_swap G B A, add_comm B.card]
  exact h X Y hx hy hd hxt hyt

theorem scoreBest_exists (h : hasCore G S t) :
    ∃ A B : Finset V, A⊆S ∧ B⊆S ∧ Disjoint A B ∧ t<(A.card : ℤ) ∧ t<(B.card : ℤ) ∧
      0<score G A B t ∧ ScoreBest G S A B t := by
  let Q := (S.powerset ×ˢ S.powerset).filter (fun p =>
    Disjoint p.1 p.2 ∧ t≤(p.1.card : ℤ) ∧ t≤(p.2.card : ℤ))
  have mem (X Y : Finset V) : (X,Y)∈Q ↔
      X⊆S ∧ Y⊆S ∧ Disjoint X Y ∧ t≤(X.card : ℤ) ∧ t≤(Y.card : ℤ) := by
    simp [Q,and_assoc]
  obtain ⟨X,Y,hx,hy,hd,htx,hty,hp⟩ := h
  have hxy := (mem X Y).mpr ⟨hx,hy,hd,htx.le,hty.le⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image Q (fun p => score G p.1 p.2 t) ⟨_,hxy⟩
  let F := Q.filter fun p => score G p.1 p.2 t = score G z.1 z.2 t
  obtain ⟨⟨A,B⟩,hab,hmin⟩ := exists_min_image F (fun p => p.1.card+p.2.card)
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hma,heq⟩ := mem_filter.mp hab
  change score G A B t = _ at heq
  obtain ⟨ha,hb,hdab,hta,htb⟩ := (mem A B).mp hma
  have hp' : 0<score G A B t := (hp.trans_le (hmax _ hxy)).trans_eq heq.symm
  have hprod : 0<((A.card : ℤ)-t)*((B.card : ℤ)-t) :=
    (err_nonneg G A B).trans_lt (sub_pos.mp hp')
  have ha' : t<(A.card : ℤ) := by
    by_contra! hle
    rw [sub_eq_zero.mpr (le_antisymm hle hta),zero_mul] at hprod
    omega
  have hb' : t<(B.card : ℤ) := by
    by_contra! hle
    rw [sub_eq_zero.mpr (le_antisymm hle htb),mul_zero] at hprod
    omega
  refine ⟨A,B,ha,hb,hdab,ha',hb',hp',?_⟩
  intro U W hu hw huw htu htw
  have hm := (mem U W).mpr ⟨hu,hw,huw,htu,htw⟩
  exact ⟨(hmax _ hm).trans_eq heq.symm,
    fun h => hmin (U,W) (mem_filter.mpr ⟨hm,h.trans heq⟩)⟩

private theorem ScoreBest.left (h : ScoreBest G S A B t) (ho : oriented G)
    (ha : A⊆S) (hb : B⊆S) (hd : Disjoint A B)
    (hta : t<(A.card : ℤ)) (htb : t<(B.card : ℤ)) {u : V} (hu : u∈A) :
    deg (adj G) A u + deg (fun v w => ¬adj G v w) B u ≤ (B.card : ℤ)-t-1 := by
  have he := card_erase_add_one hu
  obtain ⟨hm,hs⟩ := h _ _ ((erase_subset u A).trans ha) hb
    (hd.mono_left (erase_subset u A)) (by omega) htb.le
  have hlt := lt_of_le_of_ne hm (fun h => by have := hs h; omega)
  rw [score_erase_left ho A B t u hu] at hlt
  omega

theorem ScoreBest.caps (h : ScoreBest G (A∪B∪C) A B t) (ho : oriented G)
    (hd : Disjoint A B) {α β : ℤ} (hα : 0<α) (hβ : 0<β)
    (ha : (A.card : ℤ)=t+α) (hb : (B.card : ℤ)=t+β) :
    (∀ u∈A, deg (jj G A B) (A∪B) u≤β-1) ∧
    (∀ u∈B, deg (jj G A B) (A∪B) u≤α-1) := by
  have hA : A⊆A∪B∪C := subset_union_left.trans subset_union_left
  have hB : B⊆A∪B∪C := subset_union_right.trans subset_union_left
  constructor
  · intro u hu
    rw [← coreJ_adj, coreJ_deg_left (adj G) hd hu]
    exact (h.left ho hA hB hd (by omega) (by omega) hu).trans (by omega)
  · intro u hu
    rw [← coreJ_adj, coreJ_deg_right (adj G) hd hu]
    exact (h.swap.left ho hB hA hd.symm (by omega) (by omega) hu).trans (by omega)

theorem score_extend {G : V → V → Prop} (ho : oriented G)
    {A B C : Finset V} (t : ℤ) (hmax : ∀ X Y : Finset V, X⊆A∪B∪C → Y⊆A∪B∪C →
      Disjoint X Y → t≤(X.card : ℤ) → t≤(Y.card : ℤ) → score G X Y t≤score G A B t)
    (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (ha : t≤(A.card : ℤ)) (hb : t≤(B.card : ℤ))
    (U : Finset V) (hu : U⊆C) :
    0≤(∑ z∈U, 2*outerDelta (adj G) A B t z) +
      ∑ z∈U, ∑ w∈U, outerBias (adj G) (outerType (adj G) A B) z w := by
  let P := outerType (adj G) A B
  let X := U.filter P
  let Y := U.filter fun v => ¬P v
  have hx : X⊆C := (filter_subset P U).trans hu
  have hy : Y⊆C := (filter_subset _ U).trans hu
  have hxy : Disjoint X Y := by
    exact disjoint_left.mpr fun v hv hw => (mem_filter.mp hw).2 (mem_filter.mp hv).2
  have hun : U=X∪Y := by
    ext v
    by_cases h : P v <;> simp [X,Y,h]
  have hca := (disjoint_union_left.mp hc).1
  have hcb := (disjoint_union_left.mp hc).2
  have hax := hca.mono_right hx
  have hby := hcb.mono_right hy
  have hup : Disjoint (A∪X) (B∪Y) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd,hca.mono_right hy⟩,
      disjoint_union_right.mpr ⟨(hcb.mono_right hx).symm,hxy⟩⟩
  have hsa : A∪X⊆A∪B∪C :=
    union_subset (subset_union_left.trans subset_union_left) (hx.trans subset_union_right)
  have hsb : B∪Y⊆A∪B∪C :=
    union_subset (subset_union_right.trans subset_union_left) (hy.trans subset_union_right)
  have haf := card_le_card (show A⊆A∪X from subset_union_left)
  have hbf := card_le_card (show B⊆B∪Y from subset_union_left)
  have hp := hmax _ _ hsa hsb hup (by omega) (by omega)
  have he := coord_extend_value ho A B U X Y t P (fun _ hz => (mem_filter.mp hz).2)
    (fun _ hz => (mem_filter.mp hz).2) hun hxy hax hby
  change 0≤(∑ z∈U, 2*(if P z then _ else _)) +
    ∑ z∈U, ∑ w∈U, (if P z ↔ P w then 1 else -1)*bit (adj G z w)
  omega

theorem shiftedBest_cap (ho : oriented G) (hd : Disjoint A B)
    (s R α β : ℤ) (hs : s=0 ∨ s=1 ∨ s=2) (hR : R=α+β) (hRmin : 2*s-1≤R)
    (hα : 0<α) (hβ : 0<β) (ha : (A.card : ℤ)=t+α) (hb : (B.card : ℤ)=t+β)
    (hp : 0<score G A B t) (hbest : ScoreBest G (A∪B∪C) A B t) :
    min (arcs G A) (arcs G B)≤R-2*s+1 ∨
    ∀ u∈A∪B, deg (jj G A B) (A∪B) u≤R-2*s+1 := by
  by_cases hk : min (arcs G A) (arcs G B)≤R-2*s+1
  · exact Or.inl hk
  have he : 2*(R-2*s+2)≤err G A B := by
    have hm := miss_nonneg G A B
    unfold err
    omega
  rw [score,ha,hb,add_sub_cancel_left,add_sub_cancel_left] at hp
  have hα' : 2≤α := by
    by_contra! h
    rw [show α=1 by omega,one_mul] at hp
    omega
  have hβ' : 2≤β := by
    by_contra! h
    rw [show β=1 by omega,mul_one] at hp
    omega
  obtain ⟨hA,hB⟩ := hbest.caps ho hd hα hβ ha hb
  right
  intro u hu
  rcases mem_union.mp hu with hu | hu
  · exact (hA u hu).trans (by omega)
  exact (hB u hu).trans (by omega)

end FonDerFlaassV2

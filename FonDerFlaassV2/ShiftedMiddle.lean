-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedFinite
public import FonDerFlaassV2.ShiftedDeletion
public import FonDerFlaassV2.ShiftedDeficit

@[expose] public section

/-! # Positive shifted cores with threshold from 2 to 14 -/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

private theorem finite_side_phi {G : V → V → Prop} (ho : oriented G)
    {A B : Finset V} (hd : Disjoint A B)
    (X Y : ℤ) (hX : 0 < X) (hY : 0 < Y)
    (hA : ∀ u∈A, deg (jj G A B) (A∪B) u ≤ X)
    (hB : ∀ u∈B, deg (jj G A B) (A∪B) u ≤ Y) :
    phi2 (adj G) A ≤ 2*ShiftedFinite.phi X (arcs G A) ∧
      phi2 (adj G) B ≤ 2*ShiftedFinite.phi Y (arcs G B) := by
  rw [← coreJ_adj G A B] at hA hB
  constructor
  · apply shifted_phi2_le A X _ (adj_symm0 ho) (core_adj_arcs ho A) hX
    intro u hu
    have h := hA u hu
    rw [coreJ_deg_left (adj G) hd hu] at h
    exact le_trans (le_add_of_nonneg_right (deg_nonneg _ _ _)) h
  · apply shifted_phi2_le B Y _ (adj_symm0 ho) (core_adj_arcs ho B) hY
    intro u hu
    have h := hB u hu
    rw [coreJ_deg_right (adj G) hd hu] at h
    exact le_trans (le_add_of_nonneg_right (deg_nonneg _ _ _)) h

set_option maxHeartbeats 1600000 in
theorem shiftedBest_finite {G : V → V → Prop} (ho : oriented G) (hclean : clean G)
    {A B C : Finset V} (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (r s c α β : ℤ) (hr : 2≤r) (hR : r≤14) (hs : s=0 ∨ s=1 ∨ s=2)
    (ht : 0<r-s+c) (hab : α+β=r+s) (hα : 0<α) (hle : α≤β)
    (ha : (A.card : ℤ)=r-s+c+α) (hb : (B.card : ℤ)=r-s+c+β)
    (hC : (C.card : ℤ)=c) (hra : r≤(A.card : ℤ)) (hrb : r≤(B.card : ℤ))
    (hp : 0<score G A B (r-s+c)) (hbest : ScoreBest G (A∪B∪C) A B (r-s+c)) :
    shiftedH3 G (A∪B∪C) (r-s+c) s+3*s*(s-1)<3*deficit G (A∪B∪C) (r+c)+6 := by
  have hc0 : 0≤c := by omega
  by_contra! hbad
  have hβ := hα.trans_le hle
  have he : err G A B < α*β := by
    unfold score at hp
    rw [ha,hb,add_sub_cancel_left,add_sub_cancel_left] at hp
    exact sub_pos.mp hp
  have hN : ((A∪B∪C).card:ℤ)=3*r-s+3*c := by
    rw [card_union_of_disjoint hc,card_union_of_disjoint hd,Nat.cast_add,Nat.cast_add]
    omega
  let X := max 1 (β-1)
  let Y := max 1 (α-1)
  have hX : 0<X := by unfold X; omega
  have hY : 0<Y := by unfold Y; omega
  have hYX : Y≤X := by unfold Y X; omega
  obtain ⟨hA',hB'⟩ := hbest.caps ho hd hα hβ ha hb
  have hA (u : V) (hu : u∈A) : deg (jj G A B) (A∪B) u≤X :=
    (hA' u hu).trans (le_max_right ..)
  have hB (u : V) (hu : u∈B) : deg (jj G A B) (A∪B) u≤Y :=
    (hB' u hu).trans (le_max_right ..)
  have hdeg (v : V) (hv : v∈A∪B) : deg (jj G A B) (A∪B) v ≤ X := by
    rcases mem_union.mp hv with hv | hv
    · exact hA v hv
    exact (hB v hv).trans hYX
  have hsym : symm0 (jj G A B) := coreJ_symm0 (adj_symm0 ho) hd
  obtain ⟨hPA,hPB⟩ := finite_side_phi ho hd X Y hX hY hA hB
  have hZ := shiftedZ_le (A∪B) X _ hsym (coreJ_arcs_adj ho hd) hX hdeg
  have hZ' := shiftedZ_split ho hd X Y hA hB
  have htot := shiftedBest_total ho hd hc (r-s+c) s (r+s) α β ht hs hab.symm
    (by omega) hα hβ ha hb (by omega) hp hbest
  have hrep := shiftedBest_repair ho hd hc (r-s+c) s (r+s) α β ht hs hab.symm
    (by omega) hα hβ ha hb (by omega) hp hbest
  rw [hC] at htot hrep
  obtain ⟨_,_,hΔ,_,_⟩ := shifted_deficit_chain ho hd hc r s c α β ha hb hC hab
  obtain ⟨hQ,hQ'⟩ := shifted_Qmin ho hclean hd hc r s c α β _ _ hr ha hb hC hab
    hra hrb hPA hPB
  rw [← three_mul_base r] at hQ
  have htm := mul_nonneg ht.le (miss_nonneg G A B)
  refine shifted_finite_scalar r s c α β (arcs G A) (arcs G B) (miss G A B) (err G A B)
    (min (arcs G A) (arcs G B)) X Y _ ((3*r-s+3*c)*(r+c)-arcs G (A∪B∪C))
    (shiftedZ (jj G A B) (A∪B)) hr hR hs hc0 (by omega) ht hα hab hle
    (arcs_nonneg G A) (arcs_nonneg G B) (miss_nonneg G A B) rfl he rfl rfl rfl
    (deficit_nonneg G (A∪B∪C) (r+c)) ?_ ?_ hZ ?_ ?_ hQ' hΔ ?_ ?_
  · nlinarith only [htot,hbad,htm]
  · rw [le_sub_iff_add_le, ← sub_le_iff_le_add']
    unfold shiftedZ
    apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<6)).2
    nlinarith only [hrep,hbad]
  · nlinarith only [hPA,hPB,hZ']
  · nlinarith only [hQ]
  · intro l _
    have h := deficit_tangent G (A∪B∪C) (r+c) l
    rwa [hN] at h
  · intro h0 he'
    have h := shifted_neighborhood ho hclean hd hc r X hra hrb h0 he' hdeg
    rwa [hC] at h

end FonDerFlaassV2

-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedDeficit
public import FonDerFlaassV2.ShiftedScalar

@[expose] public section

/-! # The saving from the two side bounds and closure for r ≥ 15 -/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {A B C : Finset V}

-- On k ≤ f ≤ αβ-k we have f(αβ-f) ≥ k(αβ-k) ≥ kαβ/2.
private theorem side_saving (ho : oriented G) (S : Finset V) (R α β k : ℤ)
    (hR : R=α+β) (hβ : 0<β) (hk : 0≤k) (hkf : k≤arcs G S)
    (hf : arcs G S+k≤α*β) (hdeg : ∀ v∈S, deg (adj G) S v≤β) :
    phi2 (adj G) S ≤ 2*R*arcs G S-α*k := by
  have h := core_phi2_le S β _ (adj_symm0 ho) (core_adj_arcs ho S) hβ hdeg
  have h₁ := mul_nonneg (sub_nonneg.mpr hkf) (show 0≤α*β-k-arcs G S by omega)
  have h₂ := mul_nonneg hk (show 0≤α*β-2*k by omega)
  rw [hR]
  apply le_of_mul_le_mul_left _ hβ
  nlinarith only [h,h₁,h₂]

private theorem large_shadow (ho : oriented G) (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (r s c α β : ℤ) (hr : 15≤r) (hs : s=0 ∨ s=1 ∨ s=2) (hab : α+β=r+s)
    (hα : 0<α) (hβ : 0<β)
    (ha : (A.card : ℤ)=r-s+c+α) (hb : (B.card : ℤ)=r-s+c+β)
    (hC : (C.card : ℤ)=c)
    (hp : 0<score G A B (r-s+c)) (hbest : ScoreBest G (A∪B∪C) A B (r-s+c)) :
    2*shiftedH3 G (A∪B∪C) (r-s+c) s+
      3*(r+s+4*c)*min (arcs G A) (arcs G B) ≤ 6*(r-s)*(α*β-err G A B) := by
  have hrep := shiftedBest_repair ho hd hc (r-s+c) s (r+s) α β (by omega) hs
    hab.symm (by omega) hα hβ ha hb (by omega) hp hbest
  rw [hC] at hrep
  obtain ⟨hA,hB⟩ := hbest.caps ho hd hα hβ ha hb
  have hsides := coreJ_phi2_split (adj_symm0 ho) hd β α
    (fun u hu => (hA u hu).trans (by omega)) (fun u hu => (hB u hu).trans (by omega))
  change phi2 (jj G A B) (A∪B) ≤ phi2 (adj G) A + phi2 (adj G) B +
    (4*(β+α)-4)*miss G A B at hsides
  rw [← coreJ_adj G A B] at hA hB
  rw [score,ha,hb,add_sub_cancel_left,add_sub_cancel_left,err] at hp
  have hm := miss_nonneg G A B
  have hk := le_min (arcs_nonneg G A) (arcs_nonneg G B)
  have h₁ := side_saving ho A (r+s) α β _ hab.symm hβ hk (min_le_left ..) (by omega)
    (fun u hu => by
      have h := hA u hu
      rw [coreJ_deg_left (adj G) hd hu] at h
      exact (le_add_of_nonneg_right (deg_nonneg _ _ _)).trans (h.trans (by omega)))
  have h₂ := side_saving ho B (r+s) β α _ (by omega) hα hk (min_le_right ..)
    (by rw [mul_comm β α]; omega) (fun u hu => by
      have h := hB u hu
      rw [coreJ_deg_right (adj G) hd hu] at h
      exact (le_add_of_nonneg_right (deg_nonneg _ _ _)).trans (h.trans (by omega)))
  have hm' := mul_nonneg (show 0≤r-3*s+2+2*c by omega) hm
  have hk' := congrArg (fun z => z*min (arcs G A) (arcs G B)) hab
  have hm'' := congrArg (fun z => z*miss G A B) hab
  unfold phi2 at hsides h₁ h₂
  unfold err at hrep ⊢
  nlinarith only [hrep,hsides,h₁,h₂,hm',hk',hm'',core_tri6_nonneg (jj G A B) (A∪B)]

theorem shiftedBest_large (ho : oriented G) (hclean : clean G)
    (hd : Disjoint A B) (hc : Disjoint (A∪B) C)
    (r s c α β : ℤ) (hr : 15≤r) (hs : s=0 ∨ s=1 ∨ s=2) (hab : α+β=r+s)
    (hα : 0<α) (hβ : 0<β)
    (ha : (A.card : ℤ)=r-s+c+α) (hb : (B.card : ℤ)=r-s+c+β)
    (hC : (C.card : ℤ)=c) (hra : r≤(A.card : ℤ)) (hrb : r≤(B.card : ℤ))
    (hp : 0<score G A B (r-s+c)) (hbest : ScoreBest G (A∪B∪C) A B (r-s+c)) :
    shiftedH3 G (A∪B∪C) (r-s+c) s+3*s*(s-1)<3*deficit G (A∪B∪C) (r+c)+6 := by
  by_contra! hbad
  have hH := large_shadow ho hd hc r s c α β hr hs hab hα hβ ha hb hC hp hbest
  have hcorr : s*(s-1)≤2 := by rcases hs with rfl | rfl | rfl <;> decide
  rw [score,ha,hb,add_sub_cancel_left,add_sub_cancel_left] at hp
  have hP : 4*(α*β)≤(r+s)^2 := by rw [←hab]; nlinarith only [sq_nonneg (α-β)]
  have hk := le_min (arcs_nonneg G A) (arcs_nonneg G B)
  have he : 2*min (arcs G A) (arcs G B)≤err G A B := by
    have hm := miss_nonneg G A B
    unfold err
    omega
  obtain ⟨_,_,_,hΔ,hJ⟩ := shifted_deficit_chain ho hd hc r s c α β ha hb hC hab
  have hQ := (shifted_Qmin ho hclean hd hc r s c α β
    (squares (adj G) A) (squares (adj G) B) (by omega) ha hb hC hab hra hrb
    (sub_le_self _ (core_tri6_nonneg _ _))
    (sub_le_self _ (core_tri6_nonneg _ _))).1
  refine shifted_large_scalar r s c (α*β-err G A B) _ _ _ hr hs (by omega) hp hk
    (by omega) (deficit_nonneg G (A∪B∪C) (r+c)) ?_ ?_ ?_ hJ
  · nlinarith only [hH,hbad,hcorr]
  · nlinarith only [hQ,mul_le_mul_of_nonneg_left hP (show 0≤r-1 by omega)]
  · nlinarith only [hP,hΔ]

end FonDerFlaassV2

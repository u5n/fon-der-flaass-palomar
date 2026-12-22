-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedPhi
public import FonDerFlaassV2.ShiftedDeficit

@[expose] public section

/-!
# One neighborhood suffices for an independent side

For each vertex u of the error graph let fᵤ count the edges avoiding
its open neighborhood. Summing e-fᵤ counts the degree squares with
three copies of every triangle removed. A weighted average gives one
neighborhood on whose complement we apply Ferrers just once.
-/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

variable {V : Type} {R G : V → V → Prop} {S A B C : Finset V}

private def outside (R : V → V → Prop) (S : Finset V) (u : V) :=
  S.filter fun v => ¬R u v

private theorem outside_card (R : V → V → Prop) (S : Finset V) (u : V) :
    ((outside R S u).card : ℤ)+deg R S u=S.card := by
  have h := card_filter_add_card_filter_not (s:=S) (R u)
  have hf : ((S.filter (R u)).card : ℤ)=deg R S u := ferrers_card_filter S
  unfold outside
  omega

private theorem covered_sum (hs : symm0 R) (S : Finset V) :
    ∑ u∈S, (arcs R S-arcs R (outside R S u)) = 2*squares R S-tri6 R S := by
  have row (u : V) : arcs R S-arcs R (outside R S u) =
      2*(∑ v∈S, bit (R u v)*deg R S v)-
        ∑ v∈S, ∑ w∈S, bit (R u v)*bit (R u w)*bit (R v w) := by
    have hsym : (∑ v∈S, ∑ w∈S, bit (R u w)*bit (R v w)) =
        ∑ v∈S, bit (R u v)*deg R S v := by
      rw [sum_comm]
      simp only [deg,mul_sum]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [shifted_bit_symm hs w v]
    have rest : arcs R (outside R S u) = ∑ v∈S, ∑ w∈S,
        if ¬R u v then (if ¬R u w then bit (R v w) else 0) else 0 := by
      simp only [outside,arcs,deg,sum_filter]
      exact sum_congr rfl fun v _ => by by_cases h : R u v <;> simp [h]
    rw [rest,two_mul]
    conv_rhs => lhs; rhs; rw [← hsym]
    simp only [arcs,deg,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    by_cases hv : R u v <;> by_cases hw : R u w <;> simp [bit,hv,hw]
  have hw : (∑ u∈S, ∑ v∈S, bit (R u v)*deg R S v) = squares R S := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp only [shifted_bit_symm hs _ v,← sum_mul]
    exact (pow_two _).symm
  simp_rw [row]
  rw [sum_sub_distrib,← mul_sum,hw]
  rfl

private theorem good_neighborhood (hs : symm0 R) (S : Finset V) (e : ℤ)
    (ha : arcs R S=2*e) (he : 0<e) :
    ∃ u∈S, 0<deg R S u ∧ 5*deg R S u*shiftedZ R S ≤
      e*(4*(deg R S u)^2+3*(arcs R S-arcs R (outside R S u))) := by
  let W (u : V) := 4*(deg R S u)^2+3*(arcs R S-arcs R (outside R S u))
  have hW : 10*shiftedZ R S ≤ ∑ u∈S, W u := by
    simp only [W,sum_add_distrib,← mul_sum,covered_sum hs S]
    change 10*shiftedZ R S ≤ 4*squares R S+3*(2*squares R S-tri6 R S)
    have := core_tri6_nonneg R S
    unfold shiftedZ
    omega
  by_contra! h
  have hle (u : V) (hu : u∈S) : e*W u ≤ 5*deg R S u*shiftedZ R S := by
    rcases (deg_nonneg R S u).eq_or_lt with hz | hp
    · have ho : outside R S u = S := eq_of_subset_of_card_le (filter_subset _ _)
        (by have := outside_card R S u; omega)
      simp [W,ho,← hz]
    exact (h u hu hp).le
  have hpos : ∃ u∈S, 0<deg R S u := by
    by_contra! hn
    have : arcs R S≤0 := sum_nonpos hn
    omega
  obtain ⟨u,hu,hp⟩ := hpos
  have hlt := sum_lt_sum hle ⟨u,hu,h u hu hp⟩
  rw [← mul_sum,← sum_mul,← mul_sum] at hlt
  change e*(∑ v∈S, W v)<5*arcs R S*shiftedZ R S at hlt
  rw [ha] at hlt
  nlinarith only [hlt,mul_le_mul_of_nonneg_left hW he.le]

theorem shifted_deg_subset (R : V → V → Prop) {T S : Finset V} (h : T⊆S) (u : V) :
    deg R T u ≤ deg R S u :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => bit_nonneg _)

theorem shifted_arcs_subset (R : V → V → Prop) {T S : Finset V} (h : T⊆S) :
    arcs R T ≤ arcs R S :=
  (sum_le_sum fun u _ => shifted_deg_subset R h u).trans
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => deg_nonneg _ _ _)

theorem shifted_jj_arcs_subset (ho : oriented G) (hd : Disjoint A B)
    {P Q : Finset V} (hp : P⊆A) (hq : Q⊆B) :
    arcs (jj G A B) (P∪Q) = 2*err G P Q := by
  have hpq := hd.mono hp hq
  have hside (v : V) (hv : v∈P∪Q) : (v∈A ↔ v∈P) ∧ (v∈B ↔ v∈Q) := by
    rcases mem_union.mp hv with h | h
    · have ha := hp h
      have hb : v∉B := fun hh => disjoint_left.mp hd ha hh
      have hq' : v∉Q := fun hh => hb (hq hh)
      simp [ha,hb,h,hq']
    · have hb := hq h
      have ha : v∉A := fun hh => disjoint_left.mp hd hh hb
      have hp' : v∉P := fun hh => ha (hp hh)
      simp [ha,hb,h,hp']
  rw [← coreJ_arcs_adj ho hpq]
  exact sum_congr rfl fun v hv => sum_congr rfl fun w hw => by
    simp only [jj,(hside v hv).1,(hside v hv).2,(hside w hw).1,(hside w hw).2]

theorem shifted_independent_dispersion (ho : oriented G) (hc : clean G)
    (hd : Disjoint A B) (r D : ℤ) (hr : 2 ≤ r)
    (ha : r ≤ (A.card:ℤ)) (hb : r ≤ (B.card:ℤ))
    (h0 : arcs G A=0 ∨ arcs G B=0) (hD : qsum G (A∪B) r ≤ D) :
    max 0 (ShiftedFinite.base r-2*(r-1)*err G A B) ≤ D := by
  have h : 3*qsum G (A∪B) r ≥ r*(r-1)*(2*r-1)-6*(r-1)*err G A B := by
    rcases h0 with h0 | h0
    · rw [union_comm,coord_err_swap]
      exact qsum_ferrers G B A r ho hc hd.symm hr hb ha h0
    exact qsum_ferrers G A B r ho hc hd hr ha hb h0
  have hdiv := Int.ediv_mul_le (r*(r-1)*(2*r-1)) (show (3:ℤ)≠0 by decide)
  refine max_le (le_trans ?_ hD) ?_
  · exact sum_nonneg fun _ _ => mul_nonneg (le_max_left ..) (le_max_left ..)
  · unfold ShiftedFinite.base
    nlinarith only [h,hdiv,hD]

/-- A single restriction to the complement of an error neighborhood.
Here q is its size and f the remaining error count. -/
theorem shifted_neighborhood (ho : oriented G) (hc : clean G)
    (hd : Disjoint A B) (hC : Disjoint (A∪B) C) (r X : ℤ)
    (ha : r≤(A.card : ℤ)) (hb : r≤(B.card : ℤ))
    (h0 : min (arcs G A) (arcs G B)=0) (he : 0<err G A B)
    (hdeg : ∀ u∈A∪B, deg (jj G A B) (A∪B) u≤X) :
    ∃ q f : ℤ, 1≤q ∧ q≤X ∧ 0≤f ∧
      5*q*shiftedZ (jj G A B) (A∪B)≤2*err G A B*(2*q^2+3*(err G A B-f)) ∧
      (2≤r-q → ShiftedFinite.base (r-q)-2*(r-q-1)*f≤deficit G (A∪B∪C) (r+C.card)) := by
  let J := jj G A B
  have hJ : symm0 J := coreJ_symm0 (adj_symm0 ho) hd
  obtain ⟨u,hu,hq,hgood⟩ := good_neighborhood hJ _ _ (coreJ_arcs_adj ho hd) he
  let P := outside J A u
  let Q := outside J B u
  let q := deg J (A∪B) u
  have hp : P⊆A := filter_subset _ _
  have hq' : Q⊆B := filter_subset _ _
  have hd' := hd.mono hp hq'
  have hsplit : outside J (A∪B) u=P∪Q := filter_union _ _ _
  have hs : P∪Q⊆A∪B∪C := (union_subset_union hp hq').trans subset_union_left
  have hsize : ((P∪Q).card : ℤ)+q=(A∪B).card := by
    rw [← hsplit]
    exact outside_card _ _ _
  rw [hsplit,show arcs J (P∪Q)=2*err G P Q from shifted_jj_arcs_subset ho hd hp hq',
    show arcs J (A∪B)=2*err G A B from coreJ_arcs_adj ho hd] at hgood
  refine ⟨q,err G P Q,hq,hdeg u hu,err_nonneg _ _ _,?_,?_⟩
  · unfold q
    nlinarith only [hgood]
  intro hr
  let T := (A∪B∪C)\(P∪Q)
  have ht : (T.card : ℤ)≤r+C.card-(r-q) := by
    have h := card_sdiff_add_card_eq_card hs
    rw [card_union_of_disjoint hC] at h
    unfold T
    omega
  have hD := qsum_le_deficit G (P∪Q) T (r+C.card) (r-q) sdiff_disjoint.symm ht
  rw [show P∪Q∪T=A∪B∪C from union_sdiff_of_subset hs] at hD
  have hind : arcs G P=0 ∨ arcs G Q=0 := by
    have h₁ := shifted_arcs_subset G hp
    have h₂ := shifted_arcs_subset G hq'
    have h₃ := arcs_nonneg G P
    have h₄ := arcs_nonneg G Q
    omega
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd] at hsize
  have hp' := card_le_card hp
  have hq'' := card_le_card hq'
  exact (le_max_right ..).trans (shifted_independent_dispersion ho hc hd' (r-q) _
    hr (by omega) (by omega) hind hD)

end FonDerFlaassV2

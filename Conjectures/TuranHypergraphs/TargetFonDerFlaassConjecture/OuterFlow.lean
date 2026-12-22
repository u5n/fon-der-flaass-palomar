-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.OuterScalar
public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.OuterPay
public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.OuterWeights

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Fdf

variable {V : Type}

def outerOpp (C : Finset V) (P : V → Prop) (u : V) : ℤ :=
  ∑ v ∈ C, bit (¬ (P u ↔ P v))

def outerChosen (C : Finset V) (P : V → Prop) (c : V → ℤ) (u : V) : Prop :=
  c u < outerOpp C P u

def outerLamb (n r : ℤ) (S : V → Prop) (s : V → ℤ) (u : V) : ℤ :=
  if S u then outerWeight n r (s u) else 0

def outerExtra (P S : V → Prop) (s : V → ℤ) (u v : V) : ℤ :=
  if S u then 0 else bit (¬ (P u ↔ P v)) * s u

def outerBias (R : V → V → Prop) (P : V → Prop) (u v : V) : ℤ :=
  (if (P u ↔ P v) then 1 else -1)*bit (R u v)

def outerSameBill (R : V → V → Prop) (C : Finset V) (P S : V → Prop)
    (u v : V) : ℤ :=
  if S u ∧ S v ∧ (P u ↔ P v) ∧ R u v then outerOpp C P u else 0

private theorem outerBill_eq (R : V → V → Prop) (C : Finset V) (P S : V → Prop)
    (u v : V) :
    outerSameBill R C P S u v = ∑ w ∈ C, bit (outerDemand R P S u v w) := by
  have he (w : V) : outerDemand R P S u v w ↔
      (S u ∧ S v ∧ (P u ↔ P v) ∧ R u v) ∧ ¬(P u ↔ P w) := by
    constructor
    · rintro ⟨hu,hv,hp,hn,hr⟩
      exact ⟨⟨hu,hv,hp,hr⟩,hn⟩
    · rintro ⟨⟨hu,hv,hp,hr⟩,hn⟩
      exact ⟨hu,hv,hp,hn,hr⟩
  unfold outerSameBill
  by_cases hp : S u ∧ S v ∧ (P u ↔ P v) ∧ R u v <;>
    simp [hp,he,bit,outerOpp]

theorem outer_flow {R : V → V → Prop} (hR : symm0 R)
    (C : Finset V) (P : V → Prop) (n r : ℤ) (hn : 0 < n) (hr : 0 ≤ r)
    (s c : V → ℤ) (pCost : V → V → ℤ)
    (hs : ∀ u ∈ C, 0 ≤ s u) (hsize : ∀ u ∈ C, s u ≤ n+r)
    (hpairSize : ∀ u ∈ C, ∀ v ∈ C, ¬(P u ↔ P v) → s u+s v ≤ 2*n+r)
    (hc : ∀ u ∈ C, 0 ≤ c u)
    (hSelSize : ∀ u ∈ C, outerChosen C P c u →
      ((C.filter (fun v => P u ↔ P v)).card : ℤ) ≤ s u)
    (hSame0 : ∀ u ∈ C, ∀ v ∈ C, (P u ↔ P v) → 0 ≤ pCost u v)
    (hSame : ∀ u ∈ C, ∀ v ∈ C, (P u ↔ P v) → R u v →
      outerChosen C P c u → outerChosen C P c v →
      outerWeight n r (s u)*outerWeight n r (s v) ≤
        2*(2*n+r)*(pCost u v+outerOpp C P u))
    (hOpp : ∀ u ∈ C, ∀ v ∈ C, ¬(P u ↔ P v) →
      pCost u v = if R u v then n+r-s u-s v else s u+s v)
    (hU : ∀ U : Finset V, U ⊆ C →
      0 ≤ (∑ u ∈ U, 2*c u) + ∑ u ∈ U, ∑ v ∈ U, outerBias R P u v) :
    0 ≤ 6*(∑ u ∈ C, s u*c u) + 3*(∑ u ∈ C, ∑ v ∈ C, pCost u v) + coreOdd6 R C := by
  classical
  let S := outerChosen C P c
  let D := 2*n+r
  let w := outerLamb n r S s
  let p := outerExtra P S s
  let q := outerSameBill R C P S
  let N : V → V → ℤ := fun u v => bit (outerCrossFree R P u v)*(s u+s v)
  have hD : 0 < D := by dsimp [D]; omega
  have hpoint (u : V) (hu : u∈C) :
      w u*c u + 2*(∑ v ∈ C, p u v) ≤ 2*(s u*c u) := by
    by_cases hS : S u
    · have h0 := outer_point_hi n r (s u) (c u) 0 (hc u hu)
      simp only [sub_zero] at h0
      simpa [w,p,outerLamb,outerExtra,hS,mul_assoc,mul_comm,mul_left_comm] using h0
    · have h0 : outerOpp C P u ≤ c u := by
        change ¬ (c u < outerOpp C P u) at hS
        omega
      have h1 := mul_le_mul_of_nonneg_left h0 (hs u hu)
      simp only [w,p,outerLamb,outerExtra,ite_eq_right hS,zero_mul,zero_add,← Finset.sum_mul]
      change 2*(outerOpp C P u*s u) ≤ 2*(s u*c u)
      nlinarith only [h1]
  have hpair (u : V) (hu : u∈C) (v : V) (hv : v∈C) :
      w u*w v*outerBias R P u v ≤
        2*D*(pCost u v+p u v+p v u+q u v-N u v) := by
    have hdn : 0 ≤ 2*D := by omega
    by_cases hp : P u ↔ P v
    · have hPn : (¬ (P u ↔ P v)) = False := propext (iff_false_intro (fun hn => hn hp))
      have hPn' : (¬ (P v ↔ P u)) = False := propext (iff_false_intro (fun hn => hn hp.symm))
      have hPy : (P u ↔ P v) = True := propext (iff_true_intro hp)
      have hp0 := hSame0 u hu v hv hp
      by_cases hE : R u v
      · by_cases hSu : S u
        · by_cases hSv : S v
          · have hg := hSame u hu v hv hp hE hSu hSv
            simpa [S,w,p,q,N,D,outerLamb,outerExtra,outerSameBill,outerCrossFree,
              outerBias,bit,hSu,hSv,hPn,hPn',hPy,hE] using hg
          · simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
              outerBias,bit,hSu,hSv,hPn,hPn',hPy,hE]
            exact mul_nonneg hdn hp0
        · simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
            outerBias,bit,hSu,hPn,hPn',hPy,hE]
          exact mul_nonneg hdn hp0
      · simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
          outerBias,bit,hPn,hPn',hPy,hE]
        exact mul_nonneg hdn hp0
    · have hp' : ¬ (P v ↔ P u) := fun h => hp h.symm
      rw [hOpp u hu v hv hp]
      by_cases hE : R u v
      · by_cases hSu : S u
        · by_cases hSv : S v
          · have hh := outer_cross_hi n r (s u) (s v) (by omega) hr
                (hsize u hu) (hsize v hv) (hpairSize u hu v hv hp)
            simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
              outerBias,bit,hSu,hSv,hp,hp',hE]
            dsimp [D]
            nlinarith only [hh]
          · have hh : 0 ≤ (n+r-s u-s v)+s v := by linarith only [hsize u hu]
            simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
              outerBias,bit,hSu,hSv,hp,hp',hE]
            exact mul_nonneg hdn (by linarith only [hh])
        · by_cases hSv : S v
          · have hh : 0 ≤ (n+r-s u-s v)+s u := by linarith only [hsize v hv]
            simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
              outerBias,bit,hSu,hSv,hp,hp',hE]
            exact mul_nonneg hdn (by linarith only [hh])
          · have hh : 0 ≤ (n+r-s u-s v)+s u+s v := by omega
            simp [w,p,q,N,outerLamb,outerExtra,outerSameBill,outerCrossFree,
              outerBias,bit,hSu,hSv,hp,hp',hE]
            exact mul_nonneg hdn (by linarith only [hh])
      · have hu0 : 0 ≤ p u v := by
          by_cases hSu : S u <;> simp [p,outerExtra,hSu,hp,bit,hs u hu]
        have hv0 : 0 ≤ p v u := by
          by_cases hSv : S v <;> simp [p,outerExtra,hSv,hp',bit,hs v hv]
        simp only [hE, ↓reduceIte, outerBias, bit, mul_zero]
        change 0 ≤ 2*D*((s u+s v)+p u v+p v u+q u v-N u v)
        have eq1 : q u v=0 := by simp [q,outerSameBill,hp]
        have eq2 : N u v=s u+s v := by simp [N,outerCrossFree,bit,hp,hE]
        rw [eq1,eq2]
        exact mul_nonneg hdn (by omega)
  have hpointAll := Finset.sum_le_sum hpoint
  have hpairAll := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair u hu v hv
  have hbudget := outer_pay_budget hR C P S s hs hSelSize
  have hwb : ∀ u ∈ C, 0 ≤ w u ∧ w u ≤ D := by
    intro u hu
    by_cases hS : S u
    · simp only [w,outerLamb,hS,↓reduceIte]
      exact ⟨outerWeight_nonneg _ _ _ (by omega) hr (hs u hu),outerWeight_le_cap _ _ _⟩
    · simp [w,outerLamb,hS,le_of_lt hD]
  have hdiag (u : V) : outerBias R P u u=0 := by simp [outerBias,bit,hR.1 u]
  have hweighted := outerWeighted_nonneg C D hD (fun u => 2*c u) (outerBias R P)
    hdiag hU w hwb
  have hq : outerTriple C (fun u v w => bit (outerDemand R P S u v w)) =
      ∑ u ∈ C, ∑ v ∈ C, q u v := by
    unfold outerTriple
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      (outerBill_eq R C P S u v).symm
  rw [hq] at hbudget
  have hcomm : (∑ u ∈ C,∑ v ∈ C,p v u) = ∑ u ∈ C,∑ v ∈ C,p u v :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hpointAll hpairAll
  rw [hcomm] at hpairAll
  have hhpoint := mul_nonneg (show 0≤6*D by omega) (sub_nonneg.mpr hpointAll)
  unfold outerWeighted at hweighted
  have heqw : (∑ u ∈ C, w u*(2*c u)) = 2 * ∑ u ∈ C, w u*c u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [heqw] at hweighted
  have hfinal : 0 ≤ 2*D*(6*(∑ u ∈ C,s u*c u)+
      3*(∑ u ∈ C, ∑ v ∈ C,pCost u v)+coreOdd6 R C) := by
    change 3*(∑ u ∈ C,∑ v ∈ C,q u v) ≤ coreOdd6 R C+3*(∑ u ∈ C,∑ v ∈ C,N u v) at hbudget
    have hhbudget' := mul_nonneg (show 0 ≤ 2*D by omega) (sub_nonneg.mpr hbudget)
    nlinarith only [hweighted,hhpoint,hhbudget',hpairAll]
  by_contra! h
  exact (not_lt_of_ge hfinal) (mul_neg_of_pos_of_neg (by omega : 0<2*D) h)

end Fdf

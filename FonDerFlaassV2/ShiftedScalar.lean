-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.Basic

@[expose] public section

/-!
# A common large-core comparison

Write p = αβ-e, R = r+s, k = min a b. The saving Rk/2 from the
two side bounds is what permits the cutoff 15. At this threshold
Q₀(r) ≥ 2(r-1)R²/4 for all three shifts.

All expressions below have integer coefficients. The exterior interval
has right endpoint (r+12s)/4 and the tangent parameter is (r-c)/5.
-/

namespace FonDerFlaassV2

-- Six times the surplus Q₀(r) - 2(r-1)(r+s)²/4.
private def surplus (r s : ℤ) := (r-1)*(r^2-6*r*s-2*r-3*s^2)

private theorem score_ratio (r s p k : ℤ) (hr : 15≤r) (hs : s=0 ∨ s=1 ∨ s=2)
    (hp : 0<p) (hk : 0≤k) (hsize : 4*(p+2*k)≤(r+s)^2)
    (hgap : surplus r s+6*(r+s-2)*p≤3*(5*r-3*s-4)*k) :
    2*(r-s)*p < (2*r+13*s)*k := by
  let L := 6*(r+s-2)*(r+s)^2+4*surplus r s
  let U := 3*(5*r-3*s-4)*(r+s)^2-8*surplus r s
  have hpoly : 0≤surplus r s ∧ 0<L ∧ 2*(r-s)*U<(2*r+13*s)*L := by
    obtain ⟨u,hu,rfl⟩ : ∃ u : ℤ, 0≤u ∧ r=u+15 := ⟨r-15,by omega,by omega⟩
    unfold L U surplus
    rcases hs with rfl | rfl | rfl <;> refine ⟨?_,?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity
  have h : L*p≤U*k := by
    have h₁ := mul_le_mul_of_nonneg_left hsize hpoly.1
    have h₂ := mul_le_mul_of_nonneg_left hgap (sq_nonneg (r+s))
    unfold L U
    nlinarith only [h₁,h₂]
  have hk' : 0<k := lt_of_le_of_ne hk (by
    rintro rfl
    rw [mul_zero] at h
    exact (not_lt_of_ge h) (mul_pos hpoly.2.1 hp))
  apply lt_of_mul_lt_mul_left _ hpoly.2.1.le
  have h₁ := mul_le_mul_of_nonneg_left h (show 0≤2*(r-s) by omega)
  have h₂ := mul_lt_mul_of_pos_right hpoly.2.2 hk'
  nlinarith only [h₁,h₂]

-- The constant and linear terms of the tangent comparison, scaled by 50.
private def intercept (r s c : ℤ) :=
  5*(2*(r-c)-5)*(r^2-s^2+c*(2*s+1-c))-2*(3*r-s+3*c)*(r-c)^2

private def slope (r s c : ℤ) :=
  (2*r+13*s)*(10*(2*(r-c)-5)-50*(r-s))+50*(r-s)*(r+s+4*c)

-- Sixteen times the intercept at c = (r+12s)/4.
private def rightEnd (r s : ℤ) :=
  45*r^3-174*r^2*s-345*r^2+72*r*s^2+640*r*s-100*r-384*s^3+160*s^2-1200*s

private theorem tangent_interval (r s c p : ℤ) (hr : 15≤r) (hs : s=0 ∨ s=1 ∨ s=2)
    (hc : 0≤c) (hc' : 4*c≤r+12*s) (hp : 0<p)
    (hsize : 4*(6*r+9*s)*p≤(r+s)^2*(2*r+13*s)) :
    0≤(2*r+13*s)*intercept r s c+slope r s c*p := by
  have hpoly : 0≤intercept r s 0 ∧ 0≤rightEnd r s ∧
      0≤4*(6*r+9*s)*intercept r s 0+(r+s)^2*slope r s 0 := by
    obtain ⟨u,hu,rfl⟩ : ∃ u : ℤ, 0≤u ∧ r=u+15 := ⟨r-15,by omega,by omega⟩
    unfold intercept slope rightEnd
    rcases hs with rfl | rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> ring_nf <;> positivity
  have hleft : 0≤(2*r+13*s)*intercept r s 0+slope r s 0*p := by
    apply nonneg_of_mul_nonneg_right _ (show 0<(r+s)^2 from pow_pos (by omega) 2)
    have h₁ := mul_le_mul_of_nonneg_right hsize hpoly.1
    have h₂ := mul_nonneg hpoly.2.2 hp.le
    nlinarith only [h₁,h₂]
  -- The slope at the right endpoint is (2r+13s)·10·(2(r-c)-5).
  have hright : 0≤rightEnd r s+80*(3*r-12*s-10)*p :=
    add_nonneg hpoly.2.1 (mul_nonneg (by omega) hp.le)
  -- The cubic lies above its chord by a multiple of c(C-c)(3r+6s-15-4c).
  have hrem := mul_nonneg (mul_nonneg (show 0≤r+12*s by omega) hc)
    (mul_nonneg (sub_nonneg.mpr hc') (show 0≤3*r+6*s-15-4*c by omega))
  have h₁ := mul_nonneg (sub_nonneg.mpr hc') hleft
  have h₂ := mul_nonneg (show 0≤2*r+13*s by omega) (mul_nonneg hc hright)
  have h₃ := mul_nonneg (show 0≤2*r+13*s by omega) hrem
  apply nonneg_of_mul_nonneg_right _ (show 0<4*(r+12*s) by omega)
  unfold intercept slope rightEnd at *
  nlinarith only [h₁,h₂,h₃]

private theorem dispersion_tangent (N Δ D L w : ℤ) (hN : 0<N) (hw : 5≤2*w)
    (hl : L≤2*Δ) (hJ : Δ^2≤N*(D+Δ)) :
    5*(2*w-5)*L-2*N*w^2≤50*D := by
  have h : 0≤25*D-5*(2*w-5)*Δ+N*w^2 := by
    apply nonneg_of_mul_nonneg_right _ hN
    nlinarith only [sq_nonneg (5*Δ-N*w),hJ]
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hl)]

/-- The hypotheses describe a putative excess of at least two.
The shift correction is at most two, so it disappears from the budget. -/
theorem shifted_large_scalar (r s c p k D Δ : ℤ) (hr : 15≤r) (hs : s=0 ∨ s=1 ∨ s=2)
    (hc : 0≤c) (hp : 0<p) (hk : 0≤k) (hsize : 4*(p+2*k)≤(r+s)^2)
    (hD : 0≤D) (hH : 2*D+(r+s+4*c)*k≤2*(r-s)*p)
    (hQ : 2*r*(r-1)*(2*r-1)-3*(r-1)*((r+s)^2-4*p)-6*(3*r-s-2+2*c)*k≤6*D)
    (hΔ : r^2-s^2+c*(2*s+1-c)+2*p≤2*Δ)
    (hJ : Δ^2≤(3*r-s+3*c)*(D+Δ)) : False := by
  have hratio := score_ratio r s p k hr hs hp hk hsize (by
    unfold surplus
    nlinarith only [hH,hQ])
  have hc' : 4*c≤r+12*s := by
    by_contra! h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) hk,hratio,hH,hD]
  have hsize' : 4*(6*r+9*s)*p≤(r+s)^2*(2*r+13*s) := by
    have h := mul_le_mul_of_nonneg_right hsize (show 0≤2*r+13*s by omega)
    nlinarith only [hratio,h]
  have ht := tangent_interval r s c p hr hs hc hc' hp hsize'
  have htan := dispersion_tangent _ _ _ _ (r-c) (by omega) (by omega) hΔ hJ
  have hu := mul_le_mul_of_nonneg_left hH (show 0≤2*r+13*s by omega)
  have hv := mul_lt_mul_of_pos_left hratio (show 0<r+s+4*c by omega)
  have hw := mul_le_mul_of_nonneg_left htan (show 0≤2*r+13*s by omega)
  unfold intercept slope at ht
  nlinarith only [ht,hu,hv,hw]

end FonDerFlaassV2

-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedNumbers

@[expose] public section

/-!
# Soundness of the finite scalar comparisons

A putative excess of at least two restricts the error and smaller internal
edge counts. The independent case uses one neighborhood. For positive k,
the missing edges and the exterior size are eliminated algebraically.
-/

namespace FonDerFlaassV2.ShiftedFinite

private theorem lookup {lo hi x : ℤ} {test : ℤ → Bool}
    (h : allFrom lo hi test = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    test x = true := by
  have hmem : (x-lo).toNat ∈ List.range (hi+1-lo).toNat := List.mem_range.mpr (by omega)
  have hp := List.all_eq_true.mp h (x-lo).toNat hmem
  rw [show lo + ((x-lo).toNat : ℤ) = x by omega] at hp
  exact hp

private theorem min_quadratic (c b l w : ℤ) (hc : 0 ≤ c) (hb : c ≤ b) (hl : 0 ≤ l) :
    min 0 (b*(w-l*b)) ≤ c*(w-l*c) := by
  by_cases h : 0 ≤ w-l*c
  · exact (min_le_left _ _).trans (mul_nonneg hc h)
  apply le_trans (min_le_right _ _)
  have h₁ := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ -(w-l*c) by omega)
  have h₂ := mul_nonneg (mul_nonneg (hc.trans hb) hl) (sub_nonneg.mpr hb)
  nlinarith only [h₁,h₂]

private theorem uniform_lower (s r c δ k b D : ℤ) (hc : 0 ≤ c) (hb : c ≤ b)
    (ht : ∀ l : ℤ, 0 ≤ l → l*(2*δ+c*(2*s+1-c)-(3*r-s+3*c)*(l+1)) ≤ D) :
    uniformLower s r δ k b ≤ D+2*c*k := by
  let l := max 0 (δ/(3*r-s))
  have hl : 0 ≤ l := le_max_left _ _
  have hq := min_quadratic c b l (2*k+l*(2*s-2-3*l)) hc hb hl
  have h₁ := ht l hl
  change l*(2*δ-(3*r-s)*(l+1)) + min 0 (b*(2*k+l*(2*s-2-3*l-b))) ≤ _
  rw [show 2*k+l*(2*s-2-3*l-b) = 2*k+l*(2*s-2-3*l)-l*b by ring]
  nlinarith only [hq,h₁]

private theorem lookup_E (s r α β e k D c : ℤ)
    (hr : 2 ≤ r) (hs : s=0 ∨ s=1 ∨ s=2) (hα : 1 ≤ α) (hab : α+β = r+s)
    (hle : α ≤ β) (he : e < α*β) (hk : 0 ≤ k) (hke : 2*k ≤ e)
    (hcap : D+2*c*k+2 ≤ (r-s)*α*β+s*(s-1)-(r-s)*e)
    (hdisp : base r-2*(r-1)*e-(3*r-s-2)*k ≤ D+2*c*k)
    (h : checkR s r = true) : checkE s r α β e = true := by
  have h₁ := lookup h hα (by omega)
  dsimp only at h₁
  rw [show r+s-α = β by omega] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hke (show 0 ≤ 3*r-s-2 by omega)
  refine lookup h₁ (max_le (by omega) ?_) (by omega)
  apply (Int.ediv_le_iff_le_mul (show 0 < 5*r+s-6 by omega)).2
  nlinarith only [h₂,hcap,hdisp]

private theorem independent_sound (r e X cap z d0 D Z : ℤ)
    (hD : max 0 d0≤D) (hU : D+2≤cap) (hV : D+2≤z+Z) (hZ : Z≤phi X e)
    (hn : 0<e → ∃ q f : ℤ, 1≤q ∧ q≤X ∧ 0≤f ∧
      5*q*Z≤2*e*(2*q^2+3*(e-f)) ∧ (2≤r-q → base (r-q)-2*(r-q-1)*f≤D))
    (h : independent r e X cap z d0 = true) : False := by
  dsimp only [independent] at h
  rw [Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h | ⟨he,h⟩
  · have := of_decide_eq_true h
    omega
  have he' := of_decide_eq_true he
  obtain ⟨q,f,hq,hq',hf,havg,hferr⟩ := hn he'
  have ht := lookup h hq hq'
  obtain ⟨hr,hlt⟩ := of_decide_eq_true ht
  have hlow : max 0 ((base (r-q)-(z+phi X e)+2+2*(r-q-1)-1)/(2*(r-q-1)))≤f := by
    refine max_le hf ?_
    apply (Int.ediv_le_iff_le_mul (by omega : 0<2*(r-q-1))).2
    nlinarith only [hferr hr,hV,hZ]
  have h₁ := mul_le_mul_of_nonneg_left (show max 0 d0+2-z≤Z by omega) (show 0≤5*q by omega)
  have h₂ := mul_le_mul_of_nonneg_left hlow he'.le
  nlinarith only [hlt,havg,h₁,h₂]

-- Each extra edge increases all three caps by at least two.
private theorem phi_add (x a m : ℤ) (hx : 1≤x) (ha : 0≤a) (hm : 0≤m) :
    phi x a+2*m ≤ phi x (a+m) := by
  have hm' : m≤m*m := by
    rcases hm.eq_or_lt with h | h
    · rw [← h]; simp
    nlinarith only [mul_nonneg hm (show 0≤m-1 by omega)]
  have ham := mul_nonneg ha hm
  have h₁ : a*(a+1)+2*m≤(a+m)*(a+m+1) := by nlinarith only [hm',ham]
  have h₂ : 2*x*a+2*m≤2*x*(a+m) := by
    nlinarith only [mul_le_mul_of_nonneg_right hx hm]
  have h₃ : x*a+a*a/x+2*m≤x*(a+m)+(a+m)*(a+m)/x := by
    by_cases h : x=1
    · rw [h,Int.ediv_one,Int.ediv_one]
      nlinarith only [hm',ham]
    have hd := Int.ediv_le_ediv (show 0<x by omega) (show a*a≤(a+m)*(a+m) by
      nlinarith only [ham,sq_nonneg m])
    nlinarith only [hd,mul_le_mul_of_nonneg_right (show 2≤x by omega) hm]
  unfold phi
  omega

private theorem side_upper (a b m e k X Y Z t : ℤ) (ha : 0≤a) (hb : 0≤b) (hm : 0≤m)
    (hsum : a+b+m=e) (hk : k=min a b) (hX : 1≤X) (hY : 1≤Y) (ht : X+Y-1-t≤1)
    (hZ : Z≤phi X a+phi Y b+2*(X+Y-1)*m) :
    Z-2*t*m ≤ max (phi X k+phi Y (e-k)) (phi Y k+phi X (e-k)) := by
  have h : Z-2*t*m≤phi X a+phi Y b+2*m := by
    nlinarith only [hZ,mul_le_mul_of_nonneg_right ht hm]
  rcases le_total a b with hab | hab
  · apply le_trans _ (le_max_left ..)
    rw [show k=a by omega,show e-a=b+m by omega]
    have := phi_add Y b m hY hb hm
    omega
  · apply le_trans _ (le_max_right ..)
    rw [show k=b by omega,show e-b=a+m by omega]
    have := phi_add X a m hX ha hm
    omega

private theorem directed_lower (r s c α β a b k X Y d0 D : ℤ)
    (hc : 0≤c) (hle : α≤β) (hYX : Y≤X) (hk : k=min a b) (hk' : 0≤k)
    (hQ : d0-(3*r-s-2)*k≤D+2*c*k)
    (hQ' : d0-min ((r-s+c+β-2)*a+phi X a) ((r-s+c+α-2)*b+phi Y b)≤D) :
    d0-min (3*r-s-2) (r-s+β-2+2*X)*k ≤ D+2*c*k := by
  have h₁ : min ((r-s+c+β-2)*a+phi X a) ((r-s+c+α-2)*b+phi Y b) ≤
      (r-s+c+β-2+2*X)*k := by
    rcases le_total a b with hab | hab
    · apply le_trans (min_le_left ..)
      rw [show a=k by omega]
      have hu : phi X k≤2*X*k := (min_le_right ..).trans (min_le_left ..)
      nlinarith only [hu]
    · apply le_trans (min_le_right ..)
      rw [show b=k by omega]
      have hu : phi Y k≤2*Y*k := (min_le_right ..).trans (min_le_left ..)
      nlinarith only [hu,mul_le_mul_of_nonneg_right hle hk',mul_le_mul_of_nonneg_right hYX hk']
  have : d0-(r-s+β-2+2*X)*k≤D+2*c*k := by
    nlinarith only [h₁,hQ',mul_nonneg hc hk']
  rcases le_total (3*r-s-2) (r-s+β-2+2*X) with h | h
  · rw [min_eq_left h]
    exact hQ
  rw [min_eq_right h]
  exact this

private theorem checkK_sound (s r β e X Y cap z d0 δ k c D : ℤ)
    (hc : 0≤c) (hk : 0<k) (hD : 0≤D)
    (hu : D+2*c*k+2≤cap)
    (hv : D+2*c*k+2≤z+max (phi X k+phi Y (e-k)) (phi Y k+phi X (e-k)))
    (hQ : d0-min (3*r-s-2) (r-s+β-2+2*X)*k≤D+2*c*k)
    (ht : ∀ l : ℤ, 0≤l → l*(2*δ+c*(2*s+1-c)-(3*r-s+3*c)*(l+1))≤D)
    (h : checkK s r β e X Y cap z d0 δ k = true) : False := by
  let U := min cap (z+max (phi X k+phi Y (e-k)) (phi Y k+phi X (e-k)))
  have hU : D+2*c*k+2≤U := le_min hu hv
  have hck := mul_nonneg hc hk.le
  have hb : c≤(U-2)/(2*k) := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<2*k)).2
    nlinarith only [hD,hU]
  have hl := uniform_lower s r c δ k _ D hc hb ht
  dsimp only [checkK] at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := of_decide_eq_true h
    unfold U at hU
    have : 0≤2*c*k := by nlinarith only [hck]
    omega
  · have := of_decide_eq_true h
    unfold U at hl hU
    omega

end FonDerFlaassV2.ShiftedFinite

namespace FonDerFlaassV2

open ShiftedFinite

/- Contradiction from the two upper bounds, the directed estimates,
the integer tangent and a single neighborhood restriction when k = 0. -/
set_option maxHeartbeats 1600000 in
theorem shifted_finite_scalar (r s c α β a b m e k X Y D Δ Z : ℤ)
    (hr : 2≤r) (hR : r≤14) (hs : s=0 ∨ s=1 ∨ s=2)
    (hc : 0≤c) (hra : s≤c+α) (ht : 0<r-s+c)
    (hα : 1≤α) (hab : α+β=r+s) (hle : α≤β)
    (ha : 0≤a) (hb : 0≤b) (hm : 0≤m)
    (hsum : a+b+m=e) (he : e<α*β) (hk : k=min a b)
    (hX : X=max 1 (β-1)) (hY : Y=max 1 (α-1))
    (hD : 0≤D)
    (hH : D+2*c*k+2≤(r-s)*α*β+s*(s-1)-(r-s)*e)
    (hH' : D+2*c*k+2≤(r-s)*α*β+s*(s-1)-2*r*e+Z-2*(r-s+c)*m)
    (hZ : Z≤phi X e) (hZ' : Z≤phi X a+phi Y b+2*(X+Y-1)*m)
    (hQ : base r-2*(r-1)*e-(3*r-s-2)*k≤D+2*c*k)
    (hQ' : base r-2*(r-1)*e-min ((r-s+c+β-2)*a+phi X a)
      ((r-s+c+α-2)*b+phi Y b)≤D)
    (hΔ : 2*(r*(3*r-s)-(r-s+α)*(r-s+β)-e)+c*(2*s+1-c)+4*m≤2*Δ)
    (hJ : ∀ l : ℤ, 0≤l → l*(2*Δ-(3*r-s+3*c)*(l+1))≤D)
    (hn : k=0 → 0<e → ∃ q f : ℤ, 1≤q ∧ q≤X ∧ 0≤f ∧
      5*q*Z≤2*e*(2*q^2+3*(e-f)) ∧ (2≤r-q → base (r-q)-2*(r-q-1)*f≤D)) : False := by
  let cap := (r-s)*α*β+s*(s-1)-(r-s)*e
  let z := (r-s)*α*β+s*(s-1)-2*r*e
  let d0 := base r-2*(r-1)*e
  let K := 3*r-s-2
  let δ := r*(3*r-s)-(r-s+α)*(r-s+β)-e
  have hk0 : 0≤k := by omega
  have hke : 2*k≤e := by omega
  have hrow := lookup_E s r α β e k D c hr hs hα hab hle he hk0 hke hH hQ
    (checked s r hs hr hR)
  dsimp only [checkE] at hrow
  rw [Bool.and_eq_true,← hX,← hY] at hrow
  rcases hk0.eq_or_lt with hz | hkpos
  · have htm := mul_nonneg (show 0≤2*(r-s+c) by omega) hm
    rw [← hz,mul_zero,add_zero] at hH hH'
    rw [← hz,mul_zero,mul_zero,sub_zero,add_zero] at hQ
    exact independent_sound r e X cap z d0 D Z (max_le hD hQ) hH
      (hH'.trans (sub_le_self _ htm)) hZ (hn hz.symm) hrow.1
  clear hn
  have hlo : max 1 ((d0-cap+2+K-1)/K)≤k := by
    refine max_le (by omega) ?_
    apply (Int.ediv_le_iff_le_mul (by unfold K; omega : 0<K)).2
    unfold K d0 cap
    nlinarith only [hQ,hH]
  have hex := lookup hrow.2 hlo (show k≤e/2 by omega)
  have hside := side_upper a b m e k X Y Z (r-s+c) ha hb hm hsum hk
    (by rw [hX]; exact le_max_left ..) (by rw [hY]; exact le_max_left ..)
    (by clear * - hr hs hα hle ht hra hab hc hX hY; omega) hZ'
  have hdir := directed_lower r s c α β a b k X Y d0 D hc hle (by clear * - hX hY hle; omega) hk hk0 hQ hQ'
  apply checkK_sound s r β e X Y cap z d0 δ k c D hc hkpos hD hH _ hdir _ hex
  · unfold z
    omega
  · intro l hl
    have hd : 2*δ+c*(2*s+1-c)≤2*Δ := by unfold δ; omega
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hd _) hl).trans (hJ l hl)

end FonDerFlaassV2

-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.Basic

@[expose] public section

/-!
# Finite scalar comparisons at all three shifts

The score is maximal and ties are broken by minimum size. Hence the
degree bounds on the two sides are β-1 and α-1. Rounding each up to at
least one permits use of the same degree--triangle formula throughout.
-/

namespace FonDerFlaassV2.ShiftedFinite

def base (r : ℤ) : ℤ := r*(r-1)*(2*r-1)/3

def phi (x f : ℤ) : ℤ := min (f*(f+1)) (min (2*x*f) (x*f+f*f/x))

def allFrom (lo hi : ℤ) (test : ℤ → Bool) : Bool :=
  (List.range (hi+1-lo).toNat).all fun i => test (lo+i)

/-- Deleting a single open neighborhood of size q leaves at least f errors
by Ferrers. The weighted average of degree squares and edges covered by
neighborhoods then rules out the required value of Z. -/
def independent (r e X cap z d0 : ℤ) : Bool :=
  let L := max 0 d0
  let top := z+phi X e
  decide (cap < L+2 ∨ top < L+2) ||
    (decide (0<e) && allFrom 1 X fun q =>
      let h := r-q
      let b := 2*(h-1)
      let f := max 0 ((base h-top+2+b-1)/b)
      decide (2≤h ∧ 2*e*(2*q^2+3*(e-f)) < 5*q*(L+2-z)))

/-- Minimum of the fixed integer tangent at the two exterior endpoints. -/
def uniformLower (s r δ k cmax : ℤ) : ℤ :=
  let l := max 0 (δ/(3*r-s))
  l*(2*δ-(3*r-s)*(l+1)) + min 0 (cmax*(2*k+l*(2*s-2-3*l-cmax)))

/-- The missing cross edges have been absorbed on the larger side.
Only the two assignments of the internal counts remain. -/
def checkK (s r β e X Y cap z d0 δ k : ℤ) : Bool :=
  let sides := max (phi X k+phi Y (e-k)) (phi Y k+phi X (e-k))
  let U := min cap (z+sides)
  let B := d0 - min (3*r-s-2) (r-s+β-2+2*X)*k
  decide (U < max 0 B+2) || decide (U < uniformLower s r δ k ((U-2)/(2*k))+2)

def checkE (s r α β e : ℤ) : Bool :=
  let G := (r-s)*α*β+s*(s-1)
  let cap := G-(r-s)*e
  let z := G-2*r*e
  let d0 := base r-2*(r-1)*e
  let K := 3*r-s-2
  let k0 := max 1 ((d0-cap+2+K-1)/K)
  let X := max 1 (β-1)
  let Y := max 1 (α-1)
  let δ := r*(3*r-s)-(r-s+α)*(r-s+β)-e
  independent r e X cap z d0 &&
    allFrom k0 (e/2) (checkK s r β e X Y cap z d0 δ)

def checkR (s r : ℤ) : Bool :=
  allFrom 1 ((r+s)/2) fun α =>
    let β := r+s-α
    let den := 5*r+s-6
    let emin := max 0 ((2*(base r - ((r-s)*α*β+s*(s-1))+2)+den-1)/den)
    allFrom emin (α*β-1) fun e => checkE s r α β e

end FonDerFlaassV2.ShiftedFinite

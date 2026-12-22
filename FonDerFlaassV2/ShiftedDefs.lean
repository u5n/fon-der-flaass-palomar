-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.Basic

@[expose] public section

open Finset Fdf
open scoped Classical

namespace FonDerFlaassV2

variable {V : Type}

/-- A zero-score core with a positive sum of the two excesses. -/
def WeakCore (G : V → V → Prop) (S : Finset V) (t : ℤ) : Prop :=
  ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    t ≤ (A.card : ℤ) ∧ t ≤ (B.card : ℤ) ∧ 1 ≤ (A.card : ℤ) + B.card - 2*t ∧
    score G A B t = 0

/-- Each exterior vertex has a class of equal shadow neighborhoods
large enough to leave at most t other exterior vertices. -/
def ExteriorTwins (G : V → V → Prop) (C : Finset V) (t : ℤ) : Prop :=
  ∀ z ∈ C, ∃ U ⊆ C, (C.card : ℤ) - t ≤ (U.card : ℤ) ∧
    ∀ w ∈ U, ∀ v, adj G w v ↔ adj G z v

end FonDerFlaassV2

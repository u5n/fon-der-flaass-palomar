-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.Basic

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace Fdf

variable {V : Type}

def corePairSum (F : V → V → ℤ) (A B : Finset V) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, F x y

def coreTripleSum (F : V → V → V → ℤ) (A B C : Finset V) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, F x y z

theorem corePairSum_swap (F : V → V → ℤ) (h : ∀ x y, F x y = F y x)
    (A B : Finset V) : corePairSum F A B = corePairSum F B A := by
  unfold corePairSum
  calc
    _ = ∑ y ∈ B, ∑ x ∈ A, F x y := sum_comm
    _ = _ := sum_congr rfl fun y _ => sum_congr rfl fun x _ => h x y

theorem coreTripleSum_swap12 (F : V → V → V → ℤ) (h : ∀ x y z, F x y z = F y x z)
    (A B C : Finset V) : coreTripleSum F A B C = coreTripleSum F B A C := by
  unfold coreTripleSum
  calc
    _ = ∑ y ∈ B, ∑ x ∈ A, ∑ z ∈ C, F x y z := sum_comm
    _ = _ := sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
      sum_congr rfl fun z _ => h x y z

theorem coreTripleSum_swap23 (F : V → V → V → ℤ) (h : ∀ x y z, F x y z = F x z y)
    (A B C : Finset V) : coreTripleSum F A B C = coreTripleSum F A C B := by
  unfold coreTripleSum
  exact sum_congr rfl fun x _ => by
    calc
      _ = ∑ z ∈ C, ∑ y ∈ B, F x y z := sum_comm
      _ = _ := sum_congr rfl fun z _ => sum_congr rfl fun y _ => h x y z

theorem corePairSum_union (F : V → V → ℤ) (h : ∀ x y, F x y = F y x)
    (U C : Finset V) (hd : Disjoint U C) :
    corePairSum F (U ∪ C) (U ∪ C) =
      corePairSum F U U + 2 * corePairSum F U C + corePairSum F C C := by
  have he := corePairSum_swap F h C U
  unfold corePairSum at *
  simp only [sum_union hd, sum_add_distrib]
  linarith only [he]

theorem coreTripleSum_union (F : V → V → V → ℤ)
    (h12 : ∀ x y z, F x y z = F y x z) (h23 : ∀ x y z, F x y z = F x z y)
    (U C : Finset V) (hd : Disjoint U C) :
    coreTripleSum F (U ∪ C) (U ∪ C) (U ∪ C) =
      coreTripleSum F U U U + 3 * coreTripleSum F U U C +
        3 * coreTripleSum F C C U + coreTripleSum F C C C := by
  have he1 := coreTripleSum_swap23 F h23 U C U
  have he2 := coreTripleSum_swap12 F h12 C U U
  have he3 := coreTripleSum_swap12 F h12 U C C
  have he4 := coreTripleSum_swap23 F h23 C U C
  unfold coreTripleSum at *
  simp only [sum_union hd, sum_add_distrib]
  linarith only [he1, he2, he3, he4]

end Fdf

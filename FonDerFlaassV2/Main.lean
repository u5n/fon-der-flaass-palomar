-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedNoCore
public import FonDerFlaassV2.ShiftedHasCore
public import FonDerFlaassV2.AllOrders
public import FonDerFlaassV2.Asymptotic
public import FonDerFlaassV2.ConstructionOptimal
public import FonDerFlaassV2.Nonuniqueness
public import FonDerFlaassV2.Equality
public import FonDerFlaassV2.Nesting
public import FonDerFlaassV2.Perturbation
public import FonDerFlaassV2.MultipartiteClassification
public import FonDerFlaassV2.MultipartiteRealizability
public import FonDerFlaassV2.BalancedRepresentation

@[expose] public section

/-!
# Exact Fon-Der-Flaass bounds, attainment, stability, and extremal structure

This top-level module gathers the all-order v2 theorems:
* Exact upper bound and complementary Turán `(3,4)`-graph lower bound at every
  order `N ≥ 0` (`fdf_exact_all_N`, `turan34_exact_all_N`), together with
  attainment (`fdf_exact_sharp_all_N`, `turan34_exact_sharp_all_N`), blow-up
  optimality (`cyclic_upper_bound`), and explicit density threshold
  (`turan34_asymptotic_all_N`).
* All-order nonuniqueness of extremal oriented graphs for `N ≥ 4`
  (`fdf_arc_nonuniqueness_all_N`) and extremal 3-uniform hypergraphs for every
  `N ≥ 9`, including `N = 10` (`fdf_triple_nonuniqueness_all_N`).
* Exact dense-regime structure (`fdf_dense_equality_structure`), Ferrers
  nesting characterization (`clean_iff_nested`, `balanced_structure_iff`),
  quadratic local stability and shadow rigidity (`perturbation`,
  `fdf_exact_near_balanced`, `local_rigidity`), complete if-and-only-if
  classification and realizability of complete multipartite extremizers for
  every `N ≥ 7` (`multipartite_equality_iff`,
  `multipartite_equality_realizable_iff`, `realizableSizePatterns_realized`,
  `excluded_row_11m2_sharp`, `excluded_row_2m2m2_sharp`), and
  labelled-triple-preserving balanced representation in at most two transfer
  moves with full all-direction sharpness at `N = 7`
  (`balanced_representation_of_multipartite_extremizer`,
  `two_moves_needed_at_7`), and the self-conjugate Ferrers characterization and
  `2^n` count for balanced `K_{n,n,n}` extremizers
  (`balanced_mul3_self_conjugate_ferrers`, `selfConjFerrers_is_extremizer`,
  `card_selfConjFerrers`).
-/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

theorem unified_core_bound {V : Type} {G : V → V → Prop}
    (ho : oriented G) (hclean : clean G) (S : Finset V) (t s : ℤ)
    (ht : 0 < t) (hs : s = 0 ∨ s = 1 ∨ s = 2) (hN : (S.card : ℤ) = 3 * t + 2 * s) :
    shiftedH3 G S t s + 3 * s * (s - 1) < 3 * deficit G S (t + s) + 6 := by
  by_cases hcore : hasCore G S t
  · exact shifted_positive_bound ho hclean S t s ht hs hN hcore
  · exact shifted_noCore_bound ho hclean S t s ht hs hN hcore

/- The original two-shift interface remains available. -/
theorem shifted_core_bound {V : Type} {G : V → V → Prop}
    (ho : oriented G) (hclean : clean G) (S : Finset V) (t s : ℤ)
    (ht : 0 < t) (hs : s = 1 ∨ s = 2) (hN : (S.card : ℤ) = 3 * t + 2 * s) :
    shiftedH3 G S t s + 3 * s * (s - 1) < 3 * deficit G S (t + s) + 6 := by
  exact unified_core_bound ho hclean S t s ht (Or.inr hs) hN

/-- The exact doubled upper bound, at every finite order `N ≥ 0`. -/
theorem fdf_exact_all_N (N : ℕ) (G : Fin N → Fin N → Prop)
    (ho : oriented G) (hclean : clean G) :
    2 * (FDF N G).card ≤ fdfExactBound2 N :=
  fdf_exact_all_N_of_shifted
    (fun _ _ S t s hor hcl ht hs hN => unified_core_bound hor hcl S t s ht hs hN)
    N G ho hclean

/-- The same upper bound expressed as an integer number of triples. -/
theorem fdf_exact_all_N_card (N : ℕ) (G : Fin N → Fin N → Prop)
    (ho : oriented G) (hclean : clean G) : (FDF N G).card ≤ fdfExactBound N := by
  have h := fdf_exact_all_N N G ho hclean
  have he := two_mul_fdfExactBound N
  omega

/-- Every complementary Fon-Der-Flaass `(3,4)`-graph has this exact lower bound. -/
theorem turan34_exact_all_N (N : ℕ) (G : Fin N → Fin N → Prop)
    (ho : oriented G) (hclean : clean G) :
    turan34ExactLowerBound N ≤ (complement N G).card :=
  (complement_lower_iff N G).mpr (fdf_exact_all_N N G ho hclean)

/-- The complementary lower bound is attained at every order. -/
theorem turan34_exact_sharp_all_N (N : ℕ) :
    ∃ G : Fin N → Fin N → Prop, oriented G ∧ clean G ∧
      (complement N G).card = turan34ExactLowerBound N :=
  ⟨balanced N, balanced_oriented N, balanced_clean N, balanced_complement_card N⟩

/-- An explicit threshold `2 + ⌈2 / (3ε)⌉` for the complementary density. -/
theorem turan34_asymptotic_all_N (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (G : Fin N → Fin N → Prop) (hN : asymptoticThreshold ε ≤ N)
    (ho : oriented G) (hclean : clean G) :
    (4 : ℝ) / 9 - ε ≤ ((complement N G).card : ℝ) / (N.choose 3 : ℝ) :=
  complement_asymptotic_of_exact_bound ε hε N G hN (fdf_exact_all_N N G ho hclean)

end FonDerFlaassV2

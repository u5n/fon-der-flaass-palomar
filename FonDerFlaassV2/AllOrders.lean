-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.Cover
public import FonDerFlaassV2.ShiftedCore

@[expose] public section

/-!
# Passing from shifted estimates to the exact count at every order

The difference between two triple counts is integral, so a strict gap
smaller than six in the sixfold count suffices. The construction supplies
the evenness of the doubled target at every order.
-/

open Finset Fdf
open scoped BigOperators Classical
noncomputable section

namespace FonDerFlaassV2

theorem shifted_global_bound {V : Type} {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℕ) (hN : S.card=3*t+2*s) (hs : s=0 ∨ s=1 ∨ s=2)
    (h : shiftedH3 G S t s+3*(s : ℤ)*(s-1)<3*deficit G S ((t : ℤ)+s)+6) :
    2*(globalFDF G S).card ≤ fdfExactBound2 S.card := by
  have heq := shiftedH3_exact ho S t s hN hs
  have heven := two_mul_fdfExactBound S.card
  omega

theorem fdf_exact_all_N_of_shifted
    (hshift : ∀ (V : Type) (G : V → V → Prop) (S : Finset V) (t s : ℤ),
      oriented G → clean G → 0<t → (s=0 ∨ s=1 ∨ s=2) → (S.card : ℤ)=3*t+2*s →
      shiftedH3 G S t s+3*s*(s-1)<3*deficit G S (t+s)+6)
    (N : ℕ) (G : Fin N → Fin N → Prop) (ho : oriented G) (hclean : clean G) :
    2*(FDF N G).card ≤ fdfExactBound2 N := by
  by_cases hsmall : N<3
  · have h := fdf_add_complement_card N G
    rw [Nat.choose_eq_zero_of_lt hsmall] at h
    omega
  by_cases hfour : N=4
  · subst N
    exact fdf_exact_four G ho hclean
  obtain ⟨t,s,ht,hs,hn⟩ : ∃ t s : ℕ, 0<t ∧ (s=0 ∨ s=1 ∨ s=2) ∧ N=3*t+2*s := by
    refine ⟨N/3 - (if N%3=1 then 1 else 0), (2*N)%3, ?_⟩
    split <;> omega
  have hc : (univ : Finset (Fin N)).card=N := by simp
  have h := hshift (Fin N) G univ t s ho hclean (by omega) (by omega) (by omega)
  have hcount := shifted_global_bound ho univ t s (hc.trans hn) hs h
  rw [hc] at hcount
  exact hcount

end FonDerFlaassV2

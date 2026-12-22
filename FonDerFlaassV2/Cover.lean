-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.Complement

@[expose] public section

open Finset Fdf
open scoped Classical
noncomputable section

namespace FonDerFlaassV2

private theorem arc_cases {V : Type} {G : V → V → Prop} (ho : oriented G) (u v : V) :
    (G u v ∧ ¬ G v u) ∨ (¬ G u v ∧ G v u) ∨ (¬ G u v ∧ ¬ G v u) := by
  by_cases h : G u v
  · exact Or.inl ⟨h, ho.2 u v h⟩
  · by_cases k : G v u
    · exact Or.inr (Or.inl ⟨h, k⟩)
    · exact Or.inr (Or.inr ⟨h, k⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem not_four_good {V : Type} {G : V → V → Prop}
    (ho : oriented G) (hc : clean G) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : globalGood G {a,b,c}) (h2 : globalGood G {a,b,d})
    (h3 : globalGood G {a,c,d}) (h4 : globalGood G {b,c,d}) : False := by
  have p1 := globalLocal_eq G ho a b c
  have p2 := globalLocal_eq G ho a b d
  have p3 := globalLocal_eq G ho a c d
  have p4 := globalLocal_eq G ho b c d
  rw [show bit (globalGoodOrd G a b c) = 1 from ite_eq_left ⟨hab,hac,hbc,h1⟩] at p1
  rw [show bit (globalGoodOrd G a b d) = 1 from ite_eq_left ⟨hab,had,hbd,h2⟩] at p2
  rw [show bit (globalGoodOrd G a c d) = 1 from ite_eq_left ⟨hac,had,hcd,h3⟩] at p3
  rw [show bit (globalGoodOrd G b c d) = 1 from ite_eq_left ⟨hbc,hbd,hcd,h4⟩] at p4
  clear h1 h2 h3 h4
  rcases arc_cases ho a b with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases arc_cases ho a c with ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rcases arc_cases ho b c with ⟨e7, e8⟩ | ⟨e7, e8⟩ | ⟨e7, e8⟩
  all_goals norm_num [adj, bit, e1, e2, e3, e4, e7, e8, hab, hac, hbc] at p1
  all_goals
    rcases arc_cases ho a d with ⟨e5, e6⟩ | ⟨e5, e6⟩ | ⟨e5, e6⟩ <;>
    rcases arc_cases ho b d with ⟨e9, e10⟩ | ⟨e9, e10⟩ | ⟨e9, e10⟩ <;>
    rcases arc_cases ho c d with ⟨e11, e12⟩ | ⟨e11, e12⟩ | ⟨e11, e12⟩
  all_goals norm_num [adj, bit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    e11, e12, hab, hac, had, hbc, hbd, hcd] at p2
  all_goals norm_num [adj, bit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    e11, e12, hab, hac, had, hbc, hbd, hcd] at p3
  all_goals norm_num [adj, bit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    e11, e12, hab, hac, had, hbc, hbd, hcd] at p4
  all_goals
    first
    | exact hc ⟨a,b,c,d, by tauto⟩
    | exact hc ⟨a,b,d,c, by tauto⟩
    | exact hc ⟨a,c,b,d, by tauto⟩
    | exact hc ⟨a,c,d,b, by tauto⟩
    | exact hc ⟨a,d,b,c, by tauto⟩
    | exact hc ⟨a,d,c,b, by tauto⟩

private theorem triple_in_complement {N : ℕ} (G : Fin N → Fin N → Prop)
    (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ¬ globalGood G {a,b,c}) : {a,b,c} ∈ complement N G := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, h⟩
  exact card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩

theorem complement_covers_four {N : ℕ} (G : Fin N → Fin N → Prop)
    (ho : oriented G) (hc : clean G) (a b c d : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    {a,b,c} ∈ complement N G ∨ {a,b,d} ∈ complement N G ∨
      {a,c,d} ∈ complement N G ∨ {b,c,d} ∈ complement N G := by
  by_cases h1 : globalGood G {a,b,c}
  · by_cases h2 : globalGood G {a,b,d}
    · by_cases h3 : globalGood G {a,c,d}
      · right; right; right
        apply triple_in_complement G b c d hbc hbd hcd
        intro h4
        exact not_four_good ho hc a b c d hab hac had hbc hbd hcd
          (by convert h1 using 1; ext x; simp)
          (by convert h2 using 1; ext x; simp)
          (by convert h3 using 1; ext x; simp)
          (by convert h4 using 1; ext x; simp)
      · exact Or.inr (Or.inr (Or.inl (triple_in_complement G a c d hac had hcd h3)))
    · exact Or.inr (Or.inl (triple_in_complement G a b d hab had hbd h2))
  · exact Or.inl (triple_in_complement G a b c hab hac hbc h1)

theorem fdf_exact_four (G : Fin 4 → Fin 4 → Prop) (ho : oriented G) (hc : clean G) :
    2 * (FDF 4 G).card ≤ fdfExactBound2 4 := by
  have h := complement_covers_four G ho hc 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hne : (complement 4 G).Nonempty := by
    rcases h with h | h | h | h <;> exact ⟨_, h⟩
  have hp := card_pos.mpr hne
  have hs := fdf_add_complement_card 4 G
  norm_num [Nat.choose] at hs
  norm_num [fdfExactBound2]
  omega

end FonDerFlaassV2

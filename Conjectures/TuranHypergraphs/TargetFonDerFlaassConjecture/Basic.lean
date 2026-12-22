-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace Fdf

variable {V : Type}

def bit (p : Prop) : ℤ := if p then 1 else 0

def adj (G : V → V → Prop) (u v : V) : Prop := G u v ∨ G v u

def oriented (G : V → V → Prop) : Prop :=
  (∀ u, ¬ G u u) ∧ (∀ u v, G u v → ¬ G v u)

def clean (G : V → V → Prop) : Prop :=
  ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G a b ∧ G b c ∧ G c d ∧ G d a ∧ ¬ G a c ∧ ¬ G c a ∧ ¬ G b d ∧ ¬ G d b

def symm0 (R : V → V → Prop) : Prop :=
  (∀ u, ¬ R u u) ∧ (∀ u v, R u v → R v u)

def deg (R : V → V → Prop) (S : Finset V) (u : V) : ℤ :=
  ∑ v ∈ S, bit (R u v)

def arcs (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, deg R S u

def squares (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, (deg R S u)^2

def tri6 (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R u w) * bit (R v w)

def phi2 (R : V → V → Prop) (S : Finset V) : ℤ :=
  2 * squares R S - tri6 R S

def miss (G : V → V → Prop) (A B : Finset V) : ℤ :=
  ∑ u ∈ A, ∑ v ∈ B, bit (¬ adj G u v)

def err (G : V → V → Prop) (A B : Finset V) : ℤ :=
  arcs G A + arcs G B + miss G A B

def jj (G : V → V → Prop) (A B : Finset V) (u v : V) : Prop :=
  ((u ∈ A ∧ v ∈ A ∨ u ∈ B ∧ v ∈ B) ∧ adj G u v) ∨
  ((u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) ∧ ¬ adj G u v)

def cost (r h : ℤ) : ℤ :=
  max 0 (r-h) * max 0 (r-1-h)

def qsum (G : V → V → Prop) (S : Finset V) (r : ℤ) : ℤ :=
  ∑ u ∈ S, cost r (deg G S u)

def deficit (G : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  ∑ u ∈ S, (n - deg G S u) * (n - deg G S u - 1)

def h3 (G : V → V → Prop) (S : Finset V) (n : ℤ) : ℤ :=
  3 * squares (adj G) S - 6 * n * arcs G S - 2 * tri6 (adj G) S - 6 * n^3

def score (G : V → V → Prop) (A B : Finset V) (n : ℤ) : ℤ :=
  ((A.card : ℤ) - n) * ((B.card : ℤ) - n) - err G A B

def pot (G : V → V → Prop) (A B : Finset V) (n : ℤ) : ℤ :=
  ((A.card : ℤ) + (B.card : ℤ) - 2 * n) * score G A B n

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

theorem bit_le_one (p : Prop) : bit p ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem deg_nonneg (R : V → V → Prop) (S : Finset V) (u : V) :
    0 ≤ deg R S u := sum_nonneg fun _ _ => bit_nonneg _

theorem arcs_nonneg (R : V → V → Prop) (S : Finset V) :
    0 ≤ arcs R S := sum_nonneg fun _ _ => deg_nonneg _ _ _

theorem miss_nonneg (G : V → V → Prop) (A B : Finset V) :
    0 ≤ miss G A B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nonneg _

theorem err_nonneg (G : V → V → Prop) (A B : Finset V) :
    0 ≤ err G A B := add_nonneg (add_nonneg (arcs_nonneg _ _) (arcs_nonneg _ _))
      (miss_nonneg _ _ _)

theorem adj_symm0 {G : V → V → Prop} (h : oriented G) : symm0 (adj G) := by
  refine ⟨fun u => ?_, fun _ _ h => Or.symm h⟩
  exact fun e => e.elim (h.1 u) (h.1 u)

theorem bit_adj {G : V → V → Prop} (h : oriented G) (u v : V) :
    bit (adj G u v) = bit (G u v) + bit (G v u) := by
  by_cases hu : G u v
  · simp [bit, adj, hu, h.2 _ _ hu]
  · simp [bit, adj, hu]

end Fdf

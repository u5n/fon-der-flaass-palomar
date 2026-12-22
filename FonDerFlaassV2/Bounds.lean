-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.GlobalCount

@[expose] public section

open Finset
open scoped BigOperators Classical

noncomputable section

namespace FonDerFlaassV2

def FDF (N : ℕ) (G : Fin N → Fin N → Prop) : Finset (Finset (Fin N)) :=
  Fdf.globalFDF G univ

def fdfExactBound2 (N : ℕ) : ℕ :=
  let n := N / 3
  match N % 3 with
  | 0 => n ^ 2 * (5 * n - 3)
  | 1 => n * (5 * n ^ 2 + 2 * n - 1)
  | _ => n * (n + 1) * (5 * n + 2)

def fdfExactBound (N : ℕ) : ℕ := fdfExactBound2 N / 2

def turan34ExactLowerBound (N : ℕ) : ℕ := N.choose 3 - fdfExactBound N

@[simp] theorem fdfExactBound2_mul3 (n : ℕ) :
    fdfExactBound2 (3 * n) = n ^ 2 * (5 * n - 3) := by
  have hd : 3 * n / 3 = n := by omega
  have hm : 3 * n % 3 = 0 := by omega
  simp [fdfExactBound2, hd, hm]

@[simp] theorem fdfExactBound2_mul3_add1 (n : ℕ) :
    fdfExactBound2 (3 * n + 1) = n * (5 * n ^ 2 + 2 * n - 1) := by
  have hd : (3 * n + 1) / 3 = n := by omega
  have hm : (3 * n + 1) % 3 = 1 := by omega
  simp [fdfExactBound2, hd, hm]

@[simp] theorem fdfExactBound2_mul3_add2 (n : ℕ) :
    fdfExactBound2 (3 * n + 2) = n * (n + 1) * (5 * n + 2) := by
  have hd : (3 * n + 2) / 3 = n := by omega
  have hm : (3 * n + 2) % 3 = 2 := by omega
  simp [fdfExactBound2, hd, hm]

theorem cast_fdfExactBound2_mul3 (n : ℕ) :
    (fdfExactBound2 (3 * n) : ℤ) = (n : ℤ) ^ 2 * (5 * n - 3) := by
  rw [fdfExactBound2_mul3]
  by_cases hz : n = 0
  · simp [hz]
  · have hs : 3 ≤ 5 * n := by omega
    push_cast [Nat.cast_sub hs]
    rfl

theorem cast_fdfExactBound2_mul3_add1 (n : ℕ) :
    (fdfExactBound2 (3 * n + 1) : ℤ) =
      (n : ℤ) * (5 * n ^ 2 + 2 * n - 1) := by
  rw [fdfExactBound2_mul3_add1]
  by_cases hz : n = 0
  · simp [hz]
  · have hs : 1 ≤ 5 * n ^ 2 + 2 * n := by omega
    push_cast [Nat.cast_sub hs]
    rfl

theorem cast_fdfExactBound2_mul3_add2 (n : ℕ) :
    (fdfExactBound2 (3 * n + 2) : ℤ) =
      (n : ℤ) * (n + 1) * (5 * n + 2) := by
  rw [fdfExactBound2_mul3_add2]
  push_cast
  rfl

end FonDerFlaassV2

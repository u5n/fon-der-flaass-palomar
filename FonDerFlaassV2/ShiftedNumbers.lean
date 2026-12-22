-- Adapted from u5n/fon-der-flaass-conjecture (0e6bb49) for the Lean module system.
module

public import FonDerFlaassV2.ShiftedCheck
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Kernel verification of the 39 shift and threshold pairs -/

namespace FonDerFlaassV2.ShiftedFinite

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 100000 in
theorem checked (s r : ℤ) (hs : s=0 ∨ s=1 ∨ s=2) (hr : 2≤r) (hR : r≤14) :
    checkR s r = true := by
  rcases hs with rfl | rfl | rfl <;> interval_cases r <;> decide +kernel

end FonDerFlaassV2.ShiftedFinite

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Round

/-! Shared definitions matching the approved independent Challenge, in the proof namespace. -/

@[expose] public section

namespace NLA.SP08.Proof

variable {n : ℕ}

/-- Every entry lies in `[a, 1]`; the quantifiers include diagonal entries. -/
def EntriesInInterval (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, a ≤ A i j ∧ A i j ≤ 1

/-- Largest minus smallest eigenvalue. For `n ≥ 2` the eigenvalue range is finite
and nonempty, so its supremum and infimum are its maximum and minimum.
For real matrices, `IsHermitian` is exactly symmetry. -/
noncomputable def spread (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) : ℝ :=
  sSup (Set.range hA.eigenvalues) - sInf (Set.range hA.eigenvalues)

/-- Distance to the integers. Mathlib's `round_le` says that `round x` is nearest;
its tie convention does not affect this absolute distance. -/
noncomputable def integerDistance (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- A natural block size is nearest among all integers, with both choices allowed at a tie. -/
def IsNearestInteger (x : ℝ) (k : ℕ) : Prop :=
  ∀ z : ℤ, |x - (k : ℝ)| ≤ |x - (z : ℝ)|

/-- All ones except for the first principal `k × k` block, whose entries are `a`. -/
def blockMatrix (n : ℕ) (a : ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val < k ∧ j.val < k then a else 1

/-- The exact squared maximum, retaining the integer rounding loss. -/
noncomputable def maxSpreadSq (n : ℕ) (a : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 2 / (3 + a) -
    (1 - a) * (3 + a) * (integerDistance ((n : ℝ) / (3 + a))) ^ 2

end NLA.SP08.Proof

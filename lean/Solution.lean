/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof

/-!
# Rank-two maximizers of spectral spread on an entry interval

SP-08 in the Open Problems in NLA catalog. For every `n ≥ 2` and `-1 ≤ a < 1`,
a real symmetric matrix of rank exactly two, with entries in `{a, 1}`, maximizes
the spread over the full entry box, including the diagonal. The second theorem
gives the exact squared maximum and attainment by every nearest-integer block.

Definitions and targets repeat the approved independent Challenge. The support library
proves block attainment, endpoint reduction and the global upper bound, so both final
targets are proved. Classification is not stated.
-/

@[expose] public section

namespace NLA.SP08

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

/-- **The catalog's Fallat–Xing assertion.** A symmetric endpoint matrix of rank
exactly two belongs to the box and has spread at least that of every matrix in it.
This asserts existence, without restricting the rank of other maximizers. -/
theorem rank_two_maximizer (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B ∧ B.rank = 2 ∧
      (∀ i j, B i j = a ∨ B i j = 1) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
        EntriesInInterval a A → spread A hA ≤ spread B hB := by
  exact Proof.rank_two_maximizer_of_positive_branch Proof.positive_branch_bound n hn a ha

/-- **Exact maximum and block attainment.** Every matrix in the box satisfies the
squared bound. A nearest block size exists, every nearest size lies in `[1, n-1]`,
and its symmetric rank-two block matrix attains the bound, including at rounding ties. -/
theorem exact_maximum (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      EntriesInInterval a A → spread A hA ^ 2 ≤ maxSpreadSq n a) ∧
    (∃ k : ℕ, IsNearestInteger ((n : ℝ) / (3 + a)) k) ∧
    (∀ k : ℕ, IsNearestInteger ((n : ℝ) / (3 + a)) k →
      ∃ hB : (blockMatrix n a k).IsHermitian,
        1 ≤ k ∧ k < n ∧ EntriesInInterval a (blockMatrix n a k) ∧
        (blockMatrix n a k).rank = 2 ∧
        spread (blockMatrix n a k) hB ^ 2 = maxSpreadSq n a) := by
  exact Proof.exact_maximum_of_positive_branch Proof.positive_branch_bound n hn a ha

end NLA.SP08

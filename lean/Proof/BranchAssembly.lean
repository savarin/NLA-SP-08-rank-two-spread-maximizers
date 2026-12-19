/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Main
public import Proof.NonpositiveBranch
public import Proof.SymmetricInterval
public import Proof.OrderTwo

/-! Assembly of the parameter branches (§10.13). The upper bound is complete except on the
positive branch `0<a<1`, `n ≥ 3`, which is the one premise `PositiveBranchBound`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The upper bound outside the positive branch: `a=-1`, order two, and `-1<a≤0` for `n ≥ 3`. -/
lemma upper_bound_outside_positive (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a ≤ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A) :
    spread A hA ^ 2 ≤ maxSpreadSq n a := by
  rcases eq_or_lt_of_le ha.1 with h | h
  · subst h
    exact symmetric_interval_bound n hn A hA hbox
  · rcases eq_or_lt_of_le hn with h2 | h3
    · subst h2
      exact order_two_upper_bound a ⟨ha.1, by linarith [ha.2]⟩ A hA hbox
    · exact nonpositive_upper_bound n h3 a ⟨h, ha.2⟩ A hA hbox

/-- The positive branch `0<a<1`, `n ≥ 3`: the one remaining premise of the two targets. -/
def PositiveBranchBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → a < 1 →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      EntriesInInterval a A → spread A hA ^ 2 ≤ maxSpreadSq n a

/-- The full upper bound from the positive branch. -/
lemma upper_bound_of_positive_branch (hpos : PositiveBranchBound) (n : ℕ) (hn : 2 ≤ n)
    (a : ℝ) (ha : -1 ≤ a ∧ a < 1) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hbox : EntriesInInterval a A) : spread A hA ^ 2 ≤ maxSpreadSq n a := by
  by_cases ha0 : a ≤ 0
  · exact upper_bound_outside_positive n hn a ⟨ha.1, ha0⟩ A hA hbox
  · rcases eq_or_lt_of_le hn with h2 | h3
    · subst h2
      exact order_two_upper_bound a ha A hA hbox
    · exact hpos n h3 a (lt_of_not_ge ha0) ha.2 A hA hbox

lemma exact_maximum_of_positive_branch (hpos : PositiveBranchBound) (n : ℕ) (hn : 2 ≤ n)
    (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      EntriesInInterval a A → spread A hA ^ 2 ≤ maxSpreadSq n a) ∧
    (∃ k : ℕ, IsNearestInteger ((n : ℝ) / (3 + a)) k) ∧
    (∀ k : ℕ, IsNearestInteger ((n : ℝ) / (3 + a)) k →
      ∃ hB : (blockMatrix n a k).IsHermitian,
        1 ≤ k ∧ k < n ∧ EntriesInInterval a (blockMatrix n a k) ∧
        (blockMatrix n a k).rank = 2 ∧
        spread (blockMatrix n a k) hB ^ 2 = maxSpreadSq n a) :=
  exact_maximum_of_upper_bound n hn a ha (upper_bound_of_positive_branch hpos n hn a ha)

lemma rank_two_maximizer_of_positive_branch (hpos : PositiveBranchBound) (n : ℕ) (hn : 2 ≤ n)
    (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B ∧ B.rank = 2 ∧
      (∀ i j, B i j = a ∨ B i j = 1) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
        EntriesInInterval a A → spread A hA ≤ spread B hB :=
  rank_two_maximizer_of_upper_bound n hn a ha (upper_bound_of_positive_branch hpos n hn a ha)

end NLA.SP08.Proof

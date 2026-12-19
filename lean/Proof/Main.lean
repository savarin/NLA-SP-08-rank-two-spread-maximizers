/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockSpectrum
public import Proof.EndpointReduction

/-! Assembly of the approved targets from the global upper bound. The bound is proved
(`positive_branch_bound`), so both targets are proved (`BranchAssembly.lean`). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma exact_maximum_of_upper_bound (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (hupper : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      EntriesInInterval a A → spread A hA ^ 2 ≤ maxSpreadSq n a) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      EntriesInInterval a A → spread A hA ^ 2 ≤ maxSpreadSq n a) ∧
    (∃ k : ℕ, IsNearestInteger ((n : ℝ) / (3 + a)) k) ∧
    (∀ k : ℕ, IsNearestInteger ((n : ℝ) / (3 + a)) k →
      ∃ hB : (blockMatrix n a k).IsHermitian,
        1 ≤ k ∧ k < n ∧ EntriesInInterval a (blockMatrix n a k) ∧
        (blockMatrix n a k).rank = 2 ∧
        spread (blockMatrix n a k) hB ^ 2 = maxSpreadSq n a) := by
  refine ⟨hupper, ?_, nearest_block_attains_maximum n hn a ha⟩
  obtain ⟨k, _, _, hk⟩ := nearest_block_size_exists n hn a ha
  exact ⟨k, hk⟩

lemma rank_two_maximizer_of_upper_bound (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (hupper : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      EntriesInInterval a A → spread A hA ^ 2 ≤ maxSpreadSq n a) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B ∧ B.rank = 2 ∧
      (∀ i j, B i j = a ∨ B i j = 1) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
        EntriesInInterval a A → spread A hA ≤ spread B hB := by
  obtain ⟨k, _, _, hk⟩ := nearest_block_size_exists n hn a ha
  obtain ⟨hB, _, _, hbox, hrank, heq⟩ := nearest_block_attains_maximum n hn a ha k hk
  refine ⟨blockMatrix n a k, hB, hbox, hrank, block_entries_endpoints n a k, ?_⟩
  intro A hA hAbox
  have hle := hupper A hA hAbox
  have hA0 := spread_nonneg (by omega : 0 < n) A hA
  have hB0 := spread_nonneg (by omega : 0 < n) (blockMatrix n a k) hB
  nlinarith

/-- It suffices to bound endpoint matrices: the finite reduction does not lose spread. -/
lemma upper_bound_of_endpoint_bound (n : ℕ) (hn : 0 < n) (a : ℝ)
    (hbound : ∀ W : SymmetricMask n,
      spread (endpointMatrix a W) (endpoint_isHermitian a W) ^ 2 ≤ maxSpreadSq n a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A) :
    spread A hA ^ 2 ≤ maxSpreadSq n a := by
  obtain ⟨W, hW⟩ := endpoint_dominates hn a A hA hbox
  have hA0 := spread_nonneg hn A hA
  have hW0 := spread_nonneg hn (endpointMatrix a W) (endpoint_isHermitian a W)
  have h := hbound W
  nlinarith

end NLA.SP08.Proof

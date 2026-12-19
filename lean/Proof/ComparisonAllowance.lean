/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockSpectrum

/-! The discrete rounding allowance and the strict spread benchmark in review §1.3. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma maxSpreadSq_gap_identity (n : ℕ) (a : ℝ) (ha : -1 ≤ a) :
    maxSpreadSq n a - (n : ℝ) ^ 2 =
      (1 - a) / (3 + a) * ((n : ℝ) ^ 2 -
        (3 + a) ^ 2 * integerDistance ((n : ℝ) / (3 + a)) ^ 2) := by
  have hc : 3 + a ≠ 0 := by linarith
  dsimp [maxSpreadSq]
  field_simp [hc]
  ring

lemma maxSpreadSq_gt_order_sq (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    (n : ℝ) ^ 2 < maxSpreadSq n a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hhalf : (3 + a) / 2 < (n : ℝ) := by linarith [ha.2]
  have hs : ((3 + a) / 2) ^ 2 < (n : ℝ) ^ 2 :=
    (sq_lt_sq₀ (by linarith) (by positivity)).mpr hhalf
  have hd0 := integerDistance_nonneg ((n : ℝ) / (3 + a))
  have hd := integerDistance_le_half ((n : ℝ) / (3 + a))
  have hd2 : integerDistance ((n : ℝ) / (3 + a)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (3 + a))
  have hgap : 0 < (n : ℝ) ^ 2 -
      (3 + a) ^ 2 * integerDistance ((n : ℝ) / (3 + a)) ^ 2 := by nlinarith
  have hpos : 0 < (1 - a) / (3 + a) * ((n : ℝ) ^ 2 -
      (3 + a) ^ 2 * integerDistance ((n : ℝ) / (3 + a)) ^ 2) :=
    mul_pos (div_pos (by linarith [ha.2]) hc) hgap
  rw [← maxSpreadSq_gap_identity n a ha.1] at hpos
  linarith

lemma maximizer_spread_sq_ge_exact {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    maxSpreadSq n a ≤ spread A hA ^ 2 := by
  obtain ⟨k, _, _, hk⟩ := nearest_block_size_exists n hn a ha
  obtain ⟨hB, _, _, hbox, _, heq⟩ := nearest_block_attains_maximum n hn a ha k hk
  have hle := hmax _ hB hbox
  have hB0 := spread_nonneg (by omega : 0 < n) _ hB
  have hA0 := spread_nonneg (by omega : 0 < n) A hA
  nlinarith

lemma maximizer_spread_gt_order {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    (n : ℝ) < spread A hA := by
  have hsq := maximizer_spread_sq_ge_exact hn a ha A hA hmax
  have hgt := maxSpreadSq_gt_order_sq n hn a ha
  have hnonneg := spread_nonneg (by omega : 0 < n) A hA
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

lemma maximizer_rounding_allowance {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    (4 * (n : ℝ) ^ 2 / (3 + a) - spread A hA ^ 2) / (1 - a) ≤
        (3 + a) * integerDistance ((n : ℝ) / (3 + a)) ^ 2 ∧
      (3 + a) * integerDistance ((n : ℝ) / (3 + a)) ^ 2 ≤ (3 + a) / 4 := by
  have hsq := maximizer_spread_sq_ge_exact hn a ha A hA hmax
  constructor
  · apply (div_le_iff₀ (by linarith [ha.2] : 0 < 1 - a)).mpr
    dsimp [maxSpreadSq] at hsq
    nlinarith
  · have hd0 := integerDistance_nonneg ((n : ℝ) / (3 + a))
    have hd := integerDistance_le_half ((n : ℝ) / (3 + a))
    have hd2 : integerDistance ((n : ℝ) / (3 + a)) ^ 2 ≤ 1 / 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hd2 (by linarith [ha.1] : 0 ≤ 3 + a)
    nlinarith

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SmallCompressions
public import Proof.RankOneComplement

/-! Exact polynomial signs and strict margins for the two mixed-incidence arrays (§4.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

def mixedBase (x : ℝ) : ℝ := 2 * x ^ 4 + 2 * x ^ 3 - 3 * x ^ 2 - 2 * x

def mixedZero (g x : ℝ) : ℝ :=
  mixedBase x + g * (-x ^ 4 - 3 * x ^ 3 - x ^ 2 + 2 * x + 1)

def mixedOne (g x : ℝ) : ℝ :=
  mixedBase x + g * (-x ^ 4 - 3 * x ^ 3 + 4 * x + 1)

set_option maxRecDepth 2000 in
lemma mixed_zero_secular (beta x : ℝ) (hb : beta ≠ 0) :
    beta * (-rankOneComplement (mixedArray 0) beta).charpoly.eval x = mixedZero (2 - beta) x := by
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    rankOneComplement, mixedArray, Matrix.vecMulVec, Fin.succAbove, Matrix.diagonal_apply,
    Pi.smul_apply, smul_eq_mul, vecHead, vecTail, mixedZero, mixedBase]
  field_simp [hb]
  ring

set_option maxRecDepth 2000 in
lemma mixed_one_secular (beta x : ℝ) (hb : beta ≠ 0) :
    beta * (-rankOneComplement (mixedArray 1) beta).charpoly.eval x = mixedOne (2 - beta) x := by
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    rankOneComplement, mixedArray, Matrix.vecMulVec, Fin.succAbove, Matrix.diagonal_apply,
    Pi.smul_apply, smul_eq_mul, vecHead, vecTail, mixedOne, mixedBase]
  field_simp [hb]
  ring

lemma mixed_zero_positive_test (g : ℝ) (hg : 0 < g ∧ g ≤ 1) :
    0 < mixedZero g (2 * g / 5) := by
  have hgpos := hg.1
  have h2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.1.le hg.2
  have h3 : g ^ 3 ≤ 1 := pow_le_one₀ hg.1.le hg.2
  have h4 : g ^ 4 ≤ 1 := pow_le_one₀ hg.1.le hg.2
  have hn : 0 < 125 + 200 * g - 20 * g ^ 2 - 88 * g ^ 3 - 16 * g ^ 4 := by
    nlinarith
  have hid : mixedZero g (2 * g / 5) =
      g * (125 + 200 * g - 20 * g ^ 2 - 88 * g ^ 3 - 16 * g ^ 4) / 625 := by
    dsimp [mixedZero, mixedBase]
    ring
  rw [hid]
  positivity

lemma mixed_zero_negative_test (g : ℝ) (hg : 0 ≤ g) : 0 < mixedZero g (-11 / 20) := by
  have hid : mixedZero g (-11 / 20) = (6842 + 819 * g) / 160000 := by
    dsimp [mixedZero, mixedBase]
    ring
  rw [hid]
  positivity

lemma mixed_one_positive_test (g : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 ≤ mixedOne g (g * (1 + g) / 2) := by
  have hgnonneg := hg.1
  have hid : mixedOne g (g * (1 + g) / 2) = g ^ 2 * (1 - g) *
      (g ^ 6 + 3 * g ^ 5 + 7 * g ^ 4 + 13 * g ^ 3 + 12 * g ^ 2 + 16 * g + 4) / 16 := by
    dsimp [mixedOne, mixedBase]
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg g) (by linarith))
    (by positivity)) (by norm_num)

lemma mixed_one_negative_test (g : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 < mixedOne g (-(1 / 2 - g / 5)) := by
  have hquad : 0 < 1250 - 3875 * g + 3300 * g ^ 2 := by
    nlinarith [sq_nonneg (6600 * g - 3875)]
  have h2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.1 hg.2
  have hn : 0 ≤ 1040 - 48 * g - 16 * g ^ 2 := by nlinarith
  have hh := mul_nonneg (pow_nonneg hg.1 3) hn
  have hid : mixedOne g (-(1 / 2 - g / 5)) =
      (1250 - 3875 * g + 3300 * g ^ 2 + g ^ 3 * (1040 - 48 * g - 16 * g ^ 2)) / 10000 := by
    dsimp [mixedOne, mixedBase]
    ring
  rw [hid]
  positivity

lemma mixed_zero_gap (g : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 < (2 - g) * ((2 * g / 5) ^ 2 + (11 / 20) ^ 2) +
      g * (29 / 100) - (2 + g) * (1 + g) / 8 := by
  have hc := mul_nonneg (sq_nonneg g) (by linarith : 0 ≤ 1 - g)
  have hq := mul_nonneg (by linarith : 0 ≤ 1 - g) (by linarith : 0 ≤ 141 - 14 * g)
  nlinarith

lemma mixed_one_gap (g : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 < (2 - g) * ((g * (1 + g) / 2) ^ 2 + (1 / 2 - g / 5) ^ 2) +
      g * (29 / 500) - (2 + g) * (1 + g) / 8 := by
  have hgnonneg := hg.1
  let F : ℝ := 250 - 967 * g + 655 * g ^ 2 + 710 * g ^ 3 - 250 * g ^ 5
  let R : ℝ := -250 * g ^ 3 - 225 * g ^ 2 + (4465 / 8) * g + 9623 / 8
  have h2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.1 hg.2
  have h3 : g ^ 3 ≤ 1 := pow_le_one₀ hg.1 hg.2
  have hR : 0 ≤ R := by dsimp [R]; nlinarith
  have hid : F = (8215 * g + 20537) / 3200 + (g - 9 / 20) ^ 2 * R := by
    dsimp [F, R]
    ring
  have hF : 0 < F := by
    rw [hid]
    have hnonneg := mul_nonneg (sq_nonneg (g - 9 / 20)) hR
    have htan : 0 < (8215 * g + 20537) / 3200 := by positivity
    linarith
  have hgap : (2 - g) * ((g * (1 + g) / 2) ^ 2 + (1 / 2 - g / 5) ^ 2) +
      g * (29 / 500) - (2 + g) * (1 + g) / 8 = F / 1000 := by dsimp [F]; ring
  rw [hgap]
  positivity

lemma mixed_zero_margin : (29 / 100 : ℝ) + 9 / 1024 < (11 / 20) ^ 2 := by norm_num
lemma mixed_one_margin : (29 / 500 : ℝ) + 9 / 1024 < (13 / 50) ^ 2 := by norm_num

lemma mixed_zero_compression_bound (g tau : ℝ) (hg : 0 ≤ g ∧ g ≤ 1)
    (htau : (2 * g / 5) ^ 2 + (11 / 20) ^ 2 ≤ tau) :
    (2 + g) * (1 + g) / 8 < (2 - g) * tau + g * (29 / 100) := by
  have h := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 - g)
  linarith [mixed_zero_gap g hg]

lemma mixed_one_compression_bound (g tau : ℝ) (hg : 0 ≤ g ∧ g ≤ 1)
    (htau : (g * (1 + g) / 2) ^ 2 + (1 / 2 - g / 5) ^ 2 ≤ tau) :
    (2 + g) * (1 + g) / 8 < (2 - g) * tau + g * (29 / 500) := by
  have h := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 - g)
  linarith [mixed_one_gap g hg]

end NLA.SP08.Proof

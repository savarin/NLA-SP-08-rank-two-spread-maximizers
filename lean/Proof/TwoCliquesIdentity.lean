/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NearestInteger

/-! Scalar two-clique deficit identities, review §2.1.

The secular and trace hypotheses are explicit; `TwoCliqueSpectrum` proves their matrix bridge.
-/

@[expose] public section

namespace NLA.SP08.Proof

/-- The trace/Frobenius expression for the deficit of two cliques and isolates. -/
noncomputable def twoCliqueDeficit (N P B m beta : ℝ) : ℝ :=
  (4 - beta) * (P + B - m - N / (4 - beta)) ^ 2 +
    2 * (2 - beta) * (P ^ 2 + B ^ 2 - (P + B - m) ^ 2) + 2 * beta * m ^ 2

lemma two_cliques_deficit (beta : ℝ) (hbeta : 0 < beta ∧ beta < 2)
    (N P B m : ℝ) (hP : m < P) (hB : m < B)
    (hN : N = P + B + (2 - beta) * m + m ^ 2 / (P - m) + m ^ 2 / (B - m)) :
    twoCliqueDeficit N P B m beta =
      (4 - beta) * (((P - m) / (P + B - 2 * m)) * (P - N / (4 - beta)) ^ 2 +
        ((B - m) / (P + B - 2 * m)) * (B - N / (4 - beta)) ^ 2) +
      beta * (P - m) * (B - m) := by
  have hc : 4 - beta ≠ 0 := by linarith [hbeta.2]
  have hU : P - m ≠ 0 := ne_of_gt (sub_pos.mpr hP)
  have hV : B - m ≠ 0 := ne_of_gt (sub_pos.mpr hB)
  have hS : P + B - 2 * m ≠ 0 := by linarith
  have hS2 : P + B - m * 2 ≠ 0 := by linarith
  rw [hN]
  dsimp [twoCliqueDeficit]
  field_simp [hc, hU, hV, hS]
  field_simp [hS2]
  ring

lemma integerDistance_sq_le (x : ℝ) (k : ℕ) : integerDistance x ^ 2 ≤ ((k : ℝ) - x) ^ 2 := by
  have h := integerDistance_le x (k : ℤ)
  change integerDistance x ≤ |x - (k : ℝ)| at h
  have hsq := (sq_le_sq₀ (integerDistance_nonneg x) (abs_nonneg _)).mpr h
  rw [sq_abs] at hsq
  nlinarith

lemma two_integer_cliques_strict_loss (beta : ℝ) (hbeta : 0 < beta ∧ beta < 2)
    (n P B : ℕ) (m : ℝ) (hP : m < (P : ℝ)) (hB : m < (B : ℝ))
    (hN : (n : ℝ) = P + B + (2 - beta) * m + m ^ 2 / ((P : ℝ) - m) +
      m ^ 2 / ((B : ℝ) - m)) :
    (4 - beta) * integerDistance ((n : ℝ) / (4 - beta)) ^ 2 <
      twoCliqueDeficit n P B m beta := by
  rw [two_cliques_deficit beta hbeta n P B m hP hB hN]
  have hU : 0 < (P : ℝ) - m := sub_pos.mpr hP
  have hV : 0 < (B : ℝ) - m := sub_pos.mpr hB
  have hS : 0 < (P : ℝ) + B - 2 * m := by linarith
  have hfirst := integerDistance_sq_le ((n : ℝ) / (4 - beta)) P
  have hsecond := integerDistance_sq_le ((n : ℝ) / (4 - beta)) B
  have hw1 : 0 ≤ ((P : ℝ) - m) / ((P : ℝ) + B - 2 * m) := div_nonneg hU.le hS.le
  have hw2 : 0 ≤ ((B : ℝ) - m) / ((P : ℝ) + B - 2 * m) := div_nonneg hV.le hS.le
  have hw : ((P : ℝ) - m) / ((P : ℝ) + B - 2 * m) +
      ((B : ℝ) - m) / ((P : ℝ) + B - 2 * m) = 1 := by
    rw [← add_div]
    have hnum : (P : ℝ) - m + ((B : ℝ) - m) = (P : ℝ) + B - 2 * m := by ring
    rw [hnum, div_self (ne_of_gt hS)]
  have h1 := mul_le_mul_of_nonneg_left hfirst hw1
  have h2 := mul_le_mul_of_nonneg_left hsecond hw2
  have hsum : integerDistance ((n : ℝ) / (4 - beta)) ^ 2 ≤
      (((P : ℝ) - m) / ((P : ℝ) + B - 2 * m)) * ((P : ℝ) - n / (4 - beta)) ^ 2 +
      (((B : ℝ) - m) / ((P : ℝ) + B - 2 * m)) * ((B : ℝ) - n / (4 - beta)) ^ 2 := by
    nlinarith [congrArg (fun t : ℝ => t * integerDistance ((n : ℝ) / (4 - beta)) ^ 2) hw]
  have hmain := mul_le_mul_of_nonneg_left hsum (by linarith [hbeta.2] : 0 ≤ 4 - beta)
  have hstrict : 0 < beta * ((P : ℝ) - m) * ((B : ℝ) - m) := mul_pos (mul_pos hbeta.1 hU) hV
  linarith

end NLA.SP08.Proof

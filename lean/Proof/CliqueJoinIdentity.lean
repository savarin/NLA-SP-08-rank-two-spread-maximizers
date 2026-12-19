/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.TwoCliquesIdentity

/-! The scalar trace and minor identities for a clique and a join, review §§2.2–2.3.

`CliqueJoinSpectrum` proves the matrix identities and the nonpositive spectral comparison.
-/

@[expose] public section

namespace NLA.SP08.Proof

/-- Trace of the weighted three-cell array in review §2.2. -/
def joinTrace (a B P v : ℝ) : ℝ := B + a * (P + v)

/-- Sum of its principal minors of order two. -/
def joinSecondCoefficient (a B P v : ℝ) : ℝ :=
  -(1 - a) * B * (P + v) + (1 - a) * (1 + a) * v * (B - P)

/-- Squared spread after removing the middle eigenvalue `(1-a)m`. -/
def joinSpreadPolynomial (a B P v m : ℝ) : ℝ :=
  joinTrace a B P v ^ 2 + 2 * (1 - a) * joinTrace a B P v * m -
    3 * (1 - a) ^ 2 * m ^ 2 - 4 * joinSecondCoefficient a B P v

noncomputable def joinDeficit (a B P v m : ℝ) : ℝ :=
  (4 * (B + P + v) ^ 2 / (3 + a) - joinSpreadPolynomial a B P v m) / (1 - a)

lemma clique_join_deficit (a : ℝ) (ha : -1 < a ∧ a < 1) (B P v m : ℝ) :
    joinDeficit a B P v m =
      (3 + a) * (P + v - (B + P + v) / (3 + a)) ^ 2 +
        4 * (1 + a) * v * (B - P) - 2 * joinTrace a B P v * m + 3 * (1 - a) * m ^ 2 := by
  have hc : 3 + a ≠ 0 := by linarith [ha.1]
  have hb : 1 - a ≠ 0 := by linarith [ha.2]
  dsimp [joinDeficit, joinSpreadPolynomial, joinSecondCoefficient, joinTrace]
  field_simp [hc, hb]
  ring

lemma clique_join_weighted_identity (a : ℝ) (ha : -1 < a ∧ a < 1) (B P v m : ℝ) :
    joinDeficit a B P v m =
      (3 + a) * ((1 - (1 + a)) * (P + v - (B + P + v) / (3 + a)) ^ 2 +
        (1 + a) * (P - (B + P + v) / (3 + a)) ^ 2) +
      (1 - a) * (1 + a) * v ^ 2 + 2 * joinTrace a B P v * ((1 + a) * v - m) +
        3 * (1 - a) * m ^ 2 := by
  rw [clique_join_deficit a ha]
  have hc : 3 + a ≠ 0 := by linarith [ha.1]
  dsimp [joinTrace]
  field_simp [hc]
  ring

lemma clique_join_negative_trace_identity (a : ℝ) (ha : -1 < a ∧ a < 1) (B P v m : ℝ) :
    joinDeficit a B P v m - (3 + a) * (B - (B + P + v) / (3 + a)) ^ 2 =
      (1 + a) * ((2 * v - (P + v - B)) ^ 2 + 2 * B * (P + v - B)) -
        2 * joinTrace a B P v * m + 3 * (1 - a) * m ^ 2 := by
  rw [clique_join_deficit a ha]
  have hc : 3 + a ≠ 0 := by linarith [ha.1]
  field_simp [hc]
  ring

lemma nonpositive_integer_join_strict_loss (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (B P v : ℕ) (hB : 0 < B) (hP : 0 < P) (hv : 0 < v)
    (m : ℝ) (hm : 0 < m) (hm_upper : m ≤ (1 + a) * v) :
    (3 + a) * integerDistance (((B : ℝ) + P + v) / (3 + a)) ^ 2 < joinDeficit a B P v m := by
  have ha' : -1 < a ∧ a < 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hg : 0 < 1 + a := by linarith [ha.1]
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hmargin : 0 < 3 * (1 - a) * m ^ 2 := mul_pos (mul_pos (by norm_num) hb) (sq_pos_of_pos hm)
  by_cases ht : 0 ≤ joinTrace a B P v
  · rw [clique_join_weighted_identity a ha']
    have hq := integerDistance_sq_le (((B : ℝ) + P + v) / (3 + a)) (P + v)
    simp only [Nat.cast_add] at hq
    have hp := integerDistance_sq_le (((B : ℝ) + P + v) / (3 + a)) P
    have hq' := mul_le_mul_of_nonneg_left hq (by linarith [ha.2] : 0 ≤ 1 - (1 + a))
    have hp' := mul_le_mul_of_nonneg_left hp hg.le
    have hsum : integerDistance (((B : ℝ) + P + v) / (3 + a)) ^ 2 ≤
        (1 - (1 + a)) * ((P : ℝ) + v - ((B : ℝ) + P + v) / (3 + a)) ^ 2 +
        (1 + a) * ((P : ℝ) - ((B : ℝ) + P + v) / (3 + a)) ^ 2 := by nlinarith
    have hmain := mul_le_mul_of_nonneg_left hsum hc.le
    have hvterm : 0 ≤ (1 - a) * (1 + a) * (v : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hb.le hg.le) (sq_nonneg _)
    have htterm : 0 ≤ 2 * joinTrace a B P v * ((1 + a) * v - m) :=
      mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr hm_upper)
    linarith
  · have ht' : joinTrace a B P v < 0 := lt_of_not_ge ht
    have hD : 0 < (P : ℝ) + v - B := by
      have hprod := mul_nonneg hg.le (by linarith : 0 ≤ (P : ℝ) + v)
      dsimp [joinTrace] at ht'
      nlinarith
    have hid := clique_join_negative_trace_identity a ha' B P v m
    have hbase := mul_le_mul_of_nonneg_left
      (integerDistance_sq_le (((B : ℝ) + P + v) / (3 + a)) B) hc.le
    have hcost : 0 ≤ (1 + a) * ((2 * (v : ℝ) - ((P : ℝ) + v - B)) ^ 2 +
        2 * (B : ℝ) * ((P : ℝ) + v - B)) := by positivity
    have htrace : 0 < -(2 * joinTrace a B P v * m) := by
      have hprod := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) ht') hm
      linarith
    linarith

end NLA.SP08.Proof

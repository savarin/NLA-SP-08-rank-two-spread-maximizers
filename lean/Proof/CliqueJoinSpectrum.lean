/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockCompressions
public import Proof.PlaneInterlacing

/-! Actual clique/join spectral data and the nonpositive middle-root bound (§§2.2–2.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

lemma cliqueJoinCompression_signs (a B P v : ℝ) (ha : -1 < a ∧ a < 1)
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < v) :
    0 < sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 1 ∧
      sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 2 < 0 := by
  have hquad : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ
      (cliqueJoinCompression a B P v *ᵥ ![1, 0, 0]) = B := by
    rw [cliqueJoinCompression_quadratic a B P v hB.le hP.le hv.le]
    norm_num
  have htop := top_positive_of_quadratic _ (cliqueJoinCompression_isHermitian a B P v)
    ![1, 0, 0] (by rw [hquad]; exact hB)
  have hdet : (cliqueJoinCompression a B P v).det < 0 := by
    rw [cliqueJoinCompression_det a B P v hB.le hP.le hv.le]
    have hg : 0 < 1 + a := by linarith [ha.1]
    have hb : 0 < 1 - a := by linarith [ha.2]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hg)
        (sq_pos_of_pos hb)) hB) hP) hv
  rw [three_det _ (cliqueJoinCompression_isHermitian a B P v)] at hdet
  have horder := sortedValue3_antitone (cliqueJoinCompression_isHermitian a B P v)
    (by decide : (1 : Fin 3) ≤ 2)
  have hbottom : sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 2 < 0 := by
    by_contra h
    have hn := le_of_not_gt h
    have hm := le_trans hn horder
    have hp := mul_nonneg (mul_nonneg htop.le hm) hn
    linarith
  refine ⟨?_, hbottom⟩
  by_contra h
  have hp := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos htop.le (le_of_not_gt h)) hbottom.le
  linarith

noncomputable def cliqueJoinMiddle (a B P v : ℝ) : ℝ :=
  sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 1 / (1 - a)

lemma cliqueJoinMiddle_eigenvalue (a B P v : ℝ) (ha : a < 1) :
    sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 1 =
      (1 - a) * cliqueJoinMiddle a B P v := by
  dsimp [cliqueJoinMiddle]
  field_simp [ne_of_gt (show 0 < 1 - a by linarith)]

lemma cliqueJoinMiddle_pos (a B P v : ℝ) (ha : -1 < a ∧ a < 1)
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < v) : 0 < cliqueJoinMiddle a B P v := by
  exact div_pos (cliqueJoinCompression_signs a B P v ha hB hP hv).1 (by linarith [ha.2])

def joinPlanePolynomial (a B v z : ℝ) : ℝ := z ^ 2 - (B + a * v) * z + a * (1 - a) * B * v

lemma cliqueJoinCompression_test_eval (a B P v : ℝ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    (cliqueJoinCompression a B P v).charpoly.eval ((1 - a) * (1 + a) * v) =
      ((1 - a) * (1 + a) * v) *
        (joinPlanePolynomial a B v ((1 - a) * (1 + a) * v) -
          (1 - a) * (1 + a) ^ 2 * P * v) := by
  rw [cliqueJoinCompression_charpoly a B P v hB hP hv]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  dsimp [joinTrace, joinSecondCoefficient, joinPlanePolynomial]
  ring

lemma join_plane_upper (a B P v t : ℝ) (ha : a ≤ 0) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hv : 0 ≤ v) (ht : 0 < t) (hg : 0 ≤ joinPlanePolynomial a B v t) :
    sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 1 ≤ t := by
  apply middle_le_of_plane_upper _ _ 1
  intro x hx
  rw [cliqueJoinCompression_quadratic a B P v hB hP hv, norm_three, hx]
  have hav := mul_nonpos_of_nonpos_of_nonneg ha hv
  have htav : 0 < t - a * v := by linarith
  have hid : (t - a * v) *
      (t * (x 0 ^ 2 + 0 ^ 2 + x 2 ^ 2) -
        (B * x 0 ^ 2 + a * P * 0 ^ 2 + a * v * x 2 ^ 2 +
          2 * Real.sqrt B * Real.sqrt P * x 0 * 0 +
          2 * a * Real.sqrt B * Real.sqrt v * x 0 * x 2 +
          2 * Real.sqrt P * Real.sqrt v * 0 * x 2)) =
      ((t - a * v) * x 2 - a * Real.sqrt B * Real.sqrt v * x 0) ^ 2 +
        joinPlanePolynomial a B v t * x 0 ^ 2 := by
    dsimp [joinPlanePolynomial]
    ring_nf
    rw [Real.sq_sqrt hB, Real.sq_sqrt hv]
    ring
  have hn := add_nonneg (sq_nonneg ((t - a * v) * x 2 - a * Real.sqrt B * Real.sqrt v * x 0))
    (mul_nonneg hg (sq_nonneg (x 0)))
  rw [← hid] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left htav).mp hn)

lemma cliqueJoinMiddle_upper (a B P v : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < v) :
    cliqueJoinMiddle a B P v ≤ (1 + a) * v := by
  have ha' : -1 < a ∧ a < 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hg : 0 < 1 + a := by linarith [ha.1]
  let t := (1 - a) * (1 + a) * v
  have ht : 0 < t := mul_pos (mul_pos hb hg) hv
  by_contra hm
  have hmid : t < sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 1 := by
    rw [cliqueJoinMiddle_eigenvalue a B P v ha'.2]
    dsimp [t]
    nlinarith [lt_of_not_ge hm]
  have horder := sortedValue3_antitone (cliqueJoinCompression_isHermitian a B P v)
    (by decide : (0 : Fin 3) ≤ 1)
  have hbottom := (cliqueJoinCompression_signs a B P v ha' hB hP hv).2
  have hf : 0 < (cliqueJoinCompression a B P v).charpoly.eval t := by
    rw [three_charpoly_factor _ (cliqueJoinCompression_isHermitian a B P v)]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  rw [cliqueJoinCompression_test_eval a B P v hB.le hP.le hv.le] at hf
  have hpositive := (mul_pos_iff_of_pos_left ht).mp hf
  have hcost : 0 < (1 - a) * (1 + a) ^ 2 * P * v := by positivity
  have hplane : 0 ≤ joinPlanePolynomial a B v t := by linarith
  have hbound := join_plane_upper a B P v t ha.2 hB.le hP.le hv.le ht hplane
  linarith

lemma cliqueJoinCompression_spread_polynomial (a B P v : ℝ) (ha : a < 1)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    spread (cliqueJoinCompression a B P v) (cliqueJoinCompression_isHermitian a B P v) ^ 2 =
      joinSpreadPolynomial a B P v (cliqueJoinMiddle a B P v) := by
  rw [three_spread_sq, cliqueJoinCompression_trace a B P v hB hP hv,
    cliqueJoinCompression_coeff a B P v hB hP hv, cliqueJoinMiddle_eigenvalue a B P v ha]
  dsimp [joinSpreadPolynomial]
  ring

lemma cliqueJoinCompression_integer_strict (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (B P v : ℕ) (hB : 0 < B) (hP : 0 < P) (hv : 0 < v) :
    spread (cliqueJoinCompression a B P v) (cliqueJoinCompression_isHermitian a B P v) ^ 2 <
      maxSpreadSq (B + P + v) a := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have ha' : -1 < a ∧ a < 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hl := nonpositive_integer_join_strict_loss a ha B P v hB hP hv
    (cliqueJoinMiddle a B P v) (cliqueJoinMiddle_pos a B P v ha' hB' hP' hv')
    (cliqueJoinMiddle_upper a B P v ha hB' hP' hv')
  dsimp [joinDeficit] at hl
  rw [← cliqueJoinCompression_spread_polynomial a B P v ha'.2 hB'.le hP'.le hv'.le] at hl
  have hmul := (lt_div_iff₀ (by linarith [ha.2] : 0 < 1 - a)).mp hl
  dsimp [maxSpreadSq]
  push_cast
  nlinarith [hmul]

end NLA.SP08.Proof

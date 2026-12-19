/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ThreeSpectrum
public import Proof.CliqueJoinIdentity

/-! Actual weighted three-cell matrices and their trace/determinant/cubic coefficients. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

def weights3 (P B R : ℝ) : Fin 3 → ℝ := ![P, B, R]

lemma weights3_nonneg {P B R : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∀ i, 0 ≤ weights3 P B R i := by
  intro i
  fin_cases i
  · exact hP
  · exact hB
  · exact hR

def twoCliqueArray (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, 1, 1; 1, a, 1; 1, 1, 1]
def cliqueJoinArray (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, a; 1, a, 1; a, 1, a]

lemma twoCliqueArray_isHermitian (a : ℝ) : (twoCliqueArray a).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  change twoCliqueArray a j i = twoCliqueArray a i j
  fin_cases i <;> fin_cases j <;> rfl

lemma cliqueJoinArray_isHermitian (a : ℝ) : (cliqueJoinArray a).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  change cliqueJoinArray a j i = cliqueJoinArray a i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def twoCliqueCompression (a P B R : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  weightedArray (weights3 P B R) (twoCliqueArray a)

noncomputable def cliqueJoinCompression (a B P v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  weightedArray (weights3 B P v) (cliqueJoinArray a)

lemma twoCliqueCompression_isHermitian (a P B R : ℝ) :
    (twoCliqueCompression a P B R).IsHermitian :=
  weightedArray_isHermitian _ _ (twoCliqueArray_isHermitian a)

lemma cliqueJoinCompression_isHermitian (a B P v : ℝ) :
    (cliqueJoinCompression a B P v).IsHermitian :=
  weightedArray_isHermitian _ _ (cliqueJoinArray_isHermitian a)

def twoCliqueTrace (a P B R : ℝ) : ℝ := a * (P + B) + R

def twoCliqueSecondCoefficient (a P B R : ℝ) : ℝ :=
  -(1 - a) * ((1 + a) * P * B + R * (P + B))

lemma twoCliqueCompression_trace (a P B R : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (twoCliqueCompression a P B R).trace = twoCliqueTrace a P B R := by
  rw [twoCliqueCompression, weightedArray_trace _ (weights3_nonneg hP hB hR)]
  simp [weights3, twoCliqueArray, twoCliqueTrace, Fin.sum_univ_three]
  ring

lemma cliqueJoinCompression_trace (a B P v : ℝ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    (cliqueJoinCompression a B P v).trace = joinTrace a B P v := by
  rw [cliqueJoinCompression, weightedArray_trace _ (weights3_nonneg hB hP hv)]
  simp [weights3, cliqueJoinArray, joinTrace, Fin.sum_univ_three]
  ring

lemma twoCliqueCompression_det (a P B R : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (twoCliqueCompression a P B R).det = (1 - a) ^ 2 * P * B * R := by
  rw [twoCliqueCompression, weightedArray_det _ (weights3_nonneg hP hB hR)]
  norm_num [weights3, twoCliqueArray, Matrix.det_fin_three, Fin.prod_univ_three]
  ring

lemma cliqueJoinCompression_det (a B P v : ℝ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    (cliqueJoinCompression a B P v).det = -(1 + a) * (1 - a) ^ 2 * B * P * v := by
  rw [cliqueJoinCompression, weightedArray_det _ (weights3_nonneg hB hP hv)]
  norm_num [weights3, cliqueJoinArray, Matrix.det_fin_three, Fin.prod_univ_three]
  ring

lemma twoCliqueCompression_charpoly (a P B R : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (twoCliqueCompression a P B R).charpoly = X ^ 3 - C (twoCliqueTrace a P B R) * X ^ 2 +
      C (twoCliqueSecondCoefficient a P B R) * X - C ((1 - a) ^ 2 * P * B * R) := by
  rw [twoCliqueCompression, weightedArray_charpoly _ (weights3_nonneg hP hB hR)]
  norm_num [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, Matrix.mul_diagonal,
    weights3, twoCliqueArray, twoCliqueTrace, twoCliqueSecondCoefficient, Matrix.vecMul_diagonal]
  ring

lemma cliqueJoinCompression_charpoly (a B P v : ℝ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    (cliqueJoinCompression a B P v).charpoly = X ^ 3 - C (joinTrace a B P v) * X ^ 2 +
      C (joinSecondCoefficient a B P v) * X + C ((1 + a) * (1 - a) ^ 2 * B * P * v) := by
  rw [cliqueJoinCompression, weightedArray_charpoly _ (weights3_nonneg hB hP hv)]
  norm_num [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, Matrix.mul_diagonal,
    weights3, cliqueJoinArray, joinTrace, joinSecondCoefficient, Matrix.vecMul_diagonal]
  ring

lemma twoCliqueCompression_eval (a P B R : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) (z : ℝ) :
    (twoCliqueCompression a P B R).charpoly.eval z =
      z * (z + (1 - a) * P) * (z + (1 - a) * B) - P * z * (z + (1 - a) * B) -
        B * z * (z + (1 - a) * P) - R * (z + (1 - a) * P) * (z + (1 - a) * B) := by
  rw [twoCliqueCompression_charpoly a P B R hP hB hR]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  dsimp [twoCliqueTrace, twoCliqueSecondCoefficient]
  ring

lemma twoCliqueCompression_quadratic (a P B R : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (v : Fin 3 → ℝ) :
    v ⬝ᵥ (twoCliqueCompression a P B R *ᵥ v) =
      (Real.sqrt P * v 0 + Real.sqrt B * v 1 + Real.sqrt R * v 2) ^ 2 -
        (1 - a) * (P * v 0 ^ 2 + B * v 1 ^ 2) := by
  rw [twoCliqueCompression, weightedArray_quadratic, quadratic_three]
  norm_num [twoCliqueArray, weights3]
  ring_nf
  rw [Real.sq_sqrt hP, Real.sq_sqrt hB]
  ring

lemma cliqueJoinCompression_quadratic (a B P v : ℝ) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hv : 0 ≤ v) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (cliqueJoinCompression a B P v *ᵥ x) =
      B * x 0 ^ 2 + a * P * x 1 ^ 2 + a * v * x 2 ^ 2 +
        2 * Real.sqrt B * Real.sqrt P * x 0 * x 1 +
        2 * a * Real.sqrt B * Real.sqrt v * x 0 * x 2 +
        2 * Real.sqrt P * Real.sqrt v * x 1 * x 2 := by
  rw [cliqueJoinCompression, weightedArray_quadratic, quadratic_three]
  norm_num [cliqueJoinArray, weights3]
  simp only [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hP, Real.sq_sqrt hv]
  ring

lemma twoCliqueCompression_coeff (a P B R : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (twoCliqueCompression a P B R).charpoly.coeff 1 = twoCliqueSecondCoefficient a P B R := by
  rw [twoCliqueCompression_charpoly a P B R hP hB hR]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

lemma cliqueJoinCompression_coeff (a B P v : ℝ) (hB : 0 ≤ B) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    (cliqueJoinCompression a B P v).charpoly.coeff 1 = joinSecondCoefficient a B P v := by
  rw [cliqueJoinCompression_charpoly a B P v hB hP hv]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

end NLA.SP08.Proof

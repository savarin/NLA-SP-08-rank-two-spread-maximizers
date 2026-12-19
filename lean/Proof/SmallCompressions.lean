/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalCompression
public import Proof.EigenvalueLists
public import Proof.SpectralScaling

/-! Exact two-, three-, and four-vertex arrays from review §§4.1–4.3. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

lemma ordered_root {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (i : Fin n) :
    A.charpoly.eval (orderedValue hA i) = 0 := by
  rw [ordered_charpoly_eval A hA]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

def loopNeighbor : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
def differingRows : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 1, -1; 1, -1, -1]
def mixedArray (z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 1; 1, 1, 0, 0; 0, 0, 1, z; 1, 0, z, 0]

lemma loopNeighbor_isHermitian : loopNeighbor.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma differingRows_isHermitian : differingRows.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mixedArray_isHermitian (z : ℝ) : (mixedArray z).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma loopNeighbor_charpoly : loopNeighbor.charpoly = X ^ 2 - X - 1 := by
  norm_num [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, loopNeighbor]
  ring

lemma differingRows_charpoly : differingRows.charpoly = (X - 2) * (X - 1) * (X + 2) := by
  norm_num [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, differingRows]
  ring

lemma mixedArray_charpoly (z : ℝ) :
    (mixedArray z).charpoly = X ^ 2 * (X - 1) * (X - 2) - (X - 1) ^ 2 -
      C (z ^ 2) * X * (X - 2) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix,
    Matrix.submatrix_apply, mixedArray, Fin.succAbove]
  ring

lemma mixedArray_zero_charpoly :
    (mixedArray 0).charpoly = (X - 1) * (X ^ 3 - 2 * X ^ 2 - X + 1) := by
  rw [mixedArray_charpoly]
  norm_num
  ring

lemma mixedArray_one_charpoly :
    (mixedArray 1).charpoly = X ^ 4 - 3 * X ^ 3 + 4 * X - 1 := by
  rw [mixedArray_charpoly]
  norm_num
  ring

lemma loopNeighbor_bounds :
    8 / 5 < orderedValue loopNeighbor_isHermitian 0 ∧
      orderedValue loopNeighbor_isHermitian 0 < 13 / 8 ∧
      orderedValue loopNeighbor_isHermitian 1 < 0 ∧
      3 / 8 < orderedValue loopNeighbor_isHermitian 1 ^ 2 ∧
      orderedValue loopNeighbor_isHermitian 0 * (-orderedValue loopNeighbor_isHermitian 1) = 1 := by
  let p := orderedValue loopNeighbor_isHermitian 0
  let b := orderedValue loopNeighbor_isHermitian 1
  have ht : p + b = 1 := by
    have h := ordered_trace loopNeighbor loopNeighbor_isHermitian
    norm_num [Matrix.trace, Matrix.diag_apply, loopNeighbor, Fin.sum_univ_two] at h
    change 1 = p + b at h
    linarith
  have ho : b ≤ p := orderedValue_antitone loopNeighbor_isHermitian (by decide)
  have hr : p ^ 2 - p - 1 = 0 := by
    have h := ordered_root loopNeighbor loopNeighbor_isHermitian 0
    rw [loopNeighbor_charpoly] at h
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using h
  have hp : 8 / 5 < p := by
    by_contra h
    have hu : p ≤ 8 / 5 := le_of_not_gt h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 8 / 5 - p) (by linarith : 0 ≤ p + 3 / 5)]
  have hp' : p < 13 / 8 := by
    by_contra h
    have hl : 13 / 8 ≤ p := le_of_not_gt h
    nlinarith [mul_nonneg (by linarith : 0 ≤ p - 13 / 8)
      (by linarith : 0 ≤ p + 5 / 8)]
  have hb : b < 0 := by linarith
  have hbq : 3 / 8 < b ^ 2 := by nlinarith
  exact ⟨hp, hp', hb, hbq, by nlinarith⟩

lemma differingRows_spectrum :
    orderedValue differingRows_isHermitian 0 = 2 ∧
      orderedValue differingRows_isHermitian 1 = 1 ∧
      orderedValue differingRows_isHermitian 2 = -2 := by
  have hr (i : Fin 3) : orderedValue differingRows_isHermitian i = 2 ∨
      orderedValue differingRows_isHermitian i = 1 ∨
      orderedValue differingRows_isHermitian i = -2 := by
    have h := ordered_root differingRows differingRows_isHermitian i
    rw [differingRows_charpoly] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have ht := ordered_trace differingRows differingRows_isHermitian
  norm_num [Matrix.trace, Matrix.diag_apply, differingRows, Fin.sum_univ_three] at ht
  change 1 = orderedValue differingRows_isHermitian 0 +
    orderedValue differingRows_isHermitian 1 + orderedValue differingRows_isHermitian 2 at ht
  have h01 := orderedValue_antitone differingRows_isHermitian (by decide : (0 : Fin 3) ≤ 1)
  have h12 := orderedValue_antitone differingRows_isHermitian (by decide : (1 : Fin 3) ≤ 2)
  rcases hr 0 with h0 | h0 | h0 <;> rcases hr 1 with h1 | h1 | h1 <;>
    rcases hr 2 with h2 | h2 | h2
  all_goals first
    | exact ⟨h0, h1, h2⟩
    | exfalso; linarith only [ht, h01, h12, h0, h1, h2]

lemma mixedArray_test_zero : (mixedArray 0).charpoly.eval (11 / 20) = -819 / 160000 := by
  rw [mixedArray_zero_charpoly]
  norm_num

lemma mixedArray_test_one : (mixedArray 1).charpoly.eval (13 / 50) = -50989 / 6250000 := by
  rw [mixedArray_one_charpoly]
  norm_num

end NLA.SP08.Proof

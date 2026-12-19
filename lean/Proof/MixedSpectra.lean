/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MixedPolynomials
public import Proof.SmallSpectralBounds
public import Proof.PrincipalLower

/-! Ordered root locations of the mixed arrays and their rank-one complements (§4.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

def mixedCore : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]

lemma mixedCore_isHermitian : mixedCore.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mixedCore_spectrum : orderedValue mixedCore_isHermitian 0 = 2 ∧
    orderedValue mixedCore_isHermitian 1 = 1 ∧ orderedValue mixedCore_isHermitian 2 = 0 := by
  have hpoly : mixedCore.charpoly = (X - 2) * (X - 1) * X := by
    norm_num [mixedCore, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
    ring
  have hr (i : Fin 3) : orderedValue mixedCore_isHermitian i = 2 ∨
      orderedValue mixedCore_isHermitian i = 1 ∨ orderedValue mixedCore_isHermitian i = 0 := by
    have h := ordered_root mixedCore mixedCore_isHermitian i
    rw [hpoly] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one] at h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr h)
  have ht := ordered_trace mixedCore mixedCore_isHermitian
  have hf := ordered_frobenius mixedCore mixedCore_isHermitian
  norm_num [mixedCore, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, frobeniusSq] at ht hf
  change 3 = orderedValue mixedCore_isHermitian 0 + orderedValue mixedCore_isHermitian 1 +
    orderedValue mixedCore_isHermitian 2 at ht
  change 5 = orderedValue mixedCore_isHermitian 0 ^ 2 + orderedValue mixedCore_isHermitian 1 ^ 2 +
    orderedValue mixedCore_isHermitian 2 ^ 2 at hf
  have h01 := orderedValue_antitone mixedCore_isHermitian (by decide : (0 : Fin 3) ≤ 1)
  have h12 := orderedValue_antitone mixedCore_isHermitian (by decide : (1 : Fin 3) ≤ 2)
  rcases hr 0 with h0 | h0 | h0 <;> rcases hr 1 with h1 | h1 | h1 <;>
    rcases hr 2 with h2 | h2 | h2
  all_goals first
    | exact ⟨h0, h1, h2⟩
    | exfalso; nlinarith only [ht, hf, h01, h12, h0, h1, h2]

lemma mixedArray_two_top (z : ℝ) : 2 ≤ orderedValue (mixedArray_isHermitian z) 0 ∧
    1 ≤ orderedValue (mixedArray_isHermitian z) 1 := by
  let f := Fin.castLEEmb (by decide : 3 ≤ 4)
  have heq : (mixedArray z).submatrix f f = mixedCore := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h0 := principal_compression_ordered_le f (mixedArray z) (mixedArray_isHermitian z)
    ((mixedArray_isHermitian z).submatrix f) 0
  have h1 := principal_compression_ordered_le f (mixedArray z) (mixedArray_isHermitian z)
    ((mixedArray_isHermitian z).submatrix f) 1
  rw [orderedValue_congr heq _ mixedCore_isHermitian 0, mixedCore_spectrum.1] at h0
  rw [orderedValue_congr heq _ mixedCore_isHermitian 1, mixedCore_spectrum.2.1] at h1
  exact ⟨h0, h1⟩

lemma mixedArray_bottom_negative (z : ℝ) : orderedValue (mixedArray_isHermitian z) 3 < 0 := by
  have hp := mixedArray_two_top z
  have ho := orderedValue_antitone (mixedArray_isHermitian z) (by decide : (2 : Fin 4) ≤ 3)
  have hpoly := ordered_charpoly_eval (mixedArray z) (mixedArray_isHermitian z) 0
  rw [mixedArray_charpoly] at hpoly
  norm_num [Fin.prod_univ_succ] at hpoly
  by_contra h
  have h3 : 0 ≤ orderedValue (mixedArray_isHermitian z) 3 := le_of_not_gt h
  have h2 : 0 ≤ orderedValue (mixedArray_isHermitian z) 2 := h3.trans ho
  have hn := mul_nonneg
    (mul_nonneg (mul_nonneg (by linarith [hp.1] : 0 ≤ orderedValue (mixedArray_isHermitian z) 0)
      (by linarith [hp.2] : 0 ≤ orderedValue (mixedArray_isHermitian z) 1)) h2) h3
  nlinarith [hpoly]

lemma third_root_gt_of_negative_test (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (hsecond : 1 ≤ orderedValue hA 1)
    (hbottom : orderedValue hA 3 < 0) (htest : A.charpoly.eval r < 0) :
    r < orderedValue hA 2 := by
  have hfirst := orderedValue_antitone hA (by decide : (0 : Fin 4) ≤ 1)
  rw [ordered_charpoly_eval A hA, Fin.prod_univ_succ] at htest
  norm_num [Fin.prod_univ_succ] at htest
  by_contra h
  have h2 : orderedValue hA 2 ≤ r := le_of_not_gt h
  have hprod := mul_nonneg
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith : r - orderedValue hA 0 ≤ 0)
      (by linarith : r - orderedValue hA 1 ≤ 0)) (by linarith : 0 ≤ r - orderedValue hA 2))
    (by linarith : 0 ≤ r - orderedValue hA 3)
  nlinarith

lemma mixedArray_third_zero : 11 / 20 < orderedValue (mixedArray_isHermitian 0) 2 := by
  apply third_root_gt_of_negative_test (mixedArray 0) (mixedArray_isHermitian 0) (11 / 20)
    (by norm_num) (mixedArray_two_top 0).2 (mixedArray_bottom_negative 0)
  rw [mixedArray_test_zero]
  norm_num

lemma mixedArray_third_one : 13 / 50 < orderedValue (mixedArray_isHermitian 1) 2 := by
  apply third_root_gt_of_negative_test (mixedArray 1) (mixedArray_isHermitian 1) (13 / 50)
    (by norm_num) (mixedArray_two_top 1).2 (mixedArray_bottom_negative 1)
  rw [mixedArray_test_one]
  norm_num

lemma negative_complement_quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (-rankOneComplement H beta *ᵥ x) =
      -(x ⬝ᵥ (H *ᵥ x)) + (1 / beta) * (∑ i, x i) ^ 2 := by
  rw [Matrix.neg_mulVec]
  change x ⬝ᵥ (-(rankOneComplement H beta *ᵥ x)) = _
  rw [dotProduct_neg]
  rw [rankOneComplement, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, quadratic_outer]
  simp only [smul_eq_mul, dotProduct, Pi.one_apply, mul_one]
  ring

lemma mixed_complement_extremes (z beta : ℝ) (hb : 0 < beta ∧ beta < 2) :
    let T := -rankOneComplement (mixedArray z) beta
    let hT : T.IsHermitian :=
      (rankOneComplement_isHermitian (mixedArray z) (mixedArray_isHermitian z) beta).neg
    1 < orderedValue hT 0 ∧ orderedValue hT 3 ≤ -1 := by
  dsimp only
  let T := -rankOneComplement (mixedArray z) beta
  let hT := (rankOneComplement_isHermitian (mixedArray z) (mixedArray_isHermitian z) beta).neg
  let v : Fin 4 → ℝ := ![-1, 1, 0, 2]
  let w : Fin 4 → ℝ := ![1, 1, -2, 0]
  have hv : v ⬝ᵥ v = 6 := by norm_num [v, dotProduct, Fin.sum_univ_succ]
  have hw : w ⬝ᵥ w = 6 := by norm_num [w, dotProduct, Fin.sum_univ_succ]
  have hqv : v ⬝ᵥ (T *ᵥ v) = 4 + 4 / beta := by
    rw [negative_complement_quadratic]
    norm_num [v, mixedArray, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hqw : w ⬝ᵥ (T *ᵥ w) = -8 := by
    rw [negative_complement_quadratic]
    norm_num [w, mixedArray, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hu := quadratic_le_of_eigenvalues_le T hT (sSup (Set.range hT.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
  have hl := le_quadratic_of_le_eigenvalues T hT (sInf (Set.range hT.eigenvalues))
    (fun i => csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) w
  rw [(ordered_extrema T hT).1, hv, hqv] at hu
  rw [(ordered_extrema T hT).2, hw, hqw] at hl
  have hinv : 2 < 4 / beta := (lt_div_iff₀ hb.1).mpr (by linarith)
  change orderedValue hT 3 * 6 ≤ -8 at hl
  change 1 < orderedValue hT 0 ∧ orderedValue hT 3 ≤ -1
  exact ⟨by nlinarith, by nlinarith⟩

end NLA.SP08.Proof

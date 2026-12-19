/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ResolventBounds

/-! The sharp mass/2 lower spectral bound for a nonnegative unit-bounded kernel (§6.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma two_mul_kernel_entry_lower (d x y : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) :
    x * y - |x| * |y| ≤ 2 * x * (d * y) := by
  rw [← abs_mul]
  by_cases hxy : 0 ≤ x * y
  · rw [abs_of_nonneg hxy]
    have hp := mul_nonneg hd.1 hxy
    nlinarith
  · have hxy' : x * y ≤ 0 := le_of_not_ge hxy
    rw [abs_of_nonpos hxy']
    have hp := mul_le_mul_of_nonpos_right hd.2 hxy'
    nlinarith

lemma weighted_kernel_quadratic_lower {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (x : Fin n → ℝ) :
    -(∑ i, w i) / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weightedArray w D *ᵥ x) := by
  let f := fun i => Real.sqrt (w i) * x i
  have hsum : (∑ i, ∑ j, (f i * f j - |f i| * |f j|)) ≤
      ∑ i, ∑ j, 2 * f i * (D i j * f j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact two_mul_kernel_entry_lower (D i j) (f i) (f j) (hD i j)
  have hleft : (∑ i, ∑ j, (f i * f j - |f i| * |f j|)) =
      (∑ i, f i) ^ 2 - (∑ i, |f i|) ^ 2 := by
    simp only [sq, sum_mul_sum, Finset.sum_sub_distrib]
  have hright : (∑ i, ∑ j, 2 * f i * (D i j * f j)) = 2 * (f ⬝ᵥ (D *ᵥ f)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hleft, hright] at hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => Real.sqrt (w i)) (fun i => |x i|)
  have hsqrt : (∑ i, Real.sqrt (w i) ^ 2) = ∑ i, w i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (hw i)
  rw [hsqrt] at hcs
  have habs : ∑ i, |f i| = ∑ i, Real.sqrt (w i) * |x i| := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← habs] at hcs
  simp only [sq_abs] at hcs
  have hnorm : (∑ i, x i ^ 2) = x ⬝ᵥ x := by
    simp only [dotProduct, sq]
  rw [hnorm] at hcs
  rw [weightedArray_quadratic]
  change -(∑ i, w i) / 2 * (x ⬝ᵥ x) ≤ f ⬝ᵥ (D *ᵥ f)
  nlinarith [hsum, hcs, sq_nonneg (∑ i, f i)]

lemma weighted_kernel_spectral_lower_half {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    ∀ i, -(∑ j, w j) / 2 ≤ (weightedArray_isHermitian w D hD).eigenvalues i := by
  intro i
  let hC := weightedArray_isHermitian w D hD
  have h := weighted_kernel_quadratic_lower w hw D hentries (hC.eigenvectorBasis i)
  rw [hC.mulVec_eigenvectorBasis, dotProduct_smul, eigenvector_dot_self _ hC i] at h
  simpa only [smul_eq_mul, mul_one] using h

lemma weighted_kernel_shift_posDef {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (L : ℝ) (hL : (∑ i, w i) / 2 < L) :
    (L • (1 : Matrix (Fin n) (Fin n) ℝ) + weightedArray w D).PosDef := by
  let hC := weightedArray_isHermitian w D hD
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).add hC, ?_⟩
  intro x hx
  have hq := weighted_kernel_quadratic_lower w hw D hentries x
  have hnorm : 0 < x ⬝ᵥ x := by
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    exact lt_of_le_of_ne' hn (fun hz => hx (dotProduct_self_eq_zero.mp hz))
  have hp := mul_pos (sub_pos.mpr hL) hnorm
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith

end NLA.SP08.Proof

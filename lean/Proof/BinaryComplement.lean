/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeightedCompression

/-! Binary deficit kernels, rank-one complement form and exact second moments (§§3.4, 6). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

def binaryComplement {n : ℕ} (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => 1 - (1 - a) * H i j

noncomputable def endpointDeficit {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (1 - A i j) / (1 - a)

lemma binaryComplement_isHermitian {n : ℕ} (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) : (binaryComplement a H).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  have h := congrFun (congrFun hH.eq i) j
  have hs : H j i = H i j := by simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  change 1 - (1 - a) * H j i = 1 - (1 - a) * H i j
  rw [hs]

lemma endpointDeficit_isHermitian {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : (endpointDeficit a A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  have h := congrFun (congrFun hA.eq i) j
  have hs : A j i = A i j := by simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  change (1 - A j i) / (1 - a) = (1 - A i j) / (1 - a)
  rw [hs]

lemma endpointDeficit_binary {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hends : ∀ i j, A i j = a ∨ A i j = 1) :
    ∀ i j, endpointDeficit a A i j = 0 ∨ endpointDeficit a A i j = 1 := by
  intro i j
  rcases hends i j with hij | hij
  · right
    simp only [endpointDeficit, hij, div_self (by linarith : 1 - a ≠ 0)]
  · left
    simp only [endpointDeficit, hij, sub_self, zero_div]

lemma binaryComplement_endpointDeficit {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) : binaryComplement a (endpointDeficit a A) = A := by
  apply Matrix.ext
  intro i j
  change 1 - (1 - a) * ((1 - A i j) / (1 - a)) = A i j
  field_simp [show 1 - a ≠ 0 by linarith]
  ring

lemma binaryComplement_endpoints {n : ℕ} (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, H i j = 0 ∨ H i j = 1) :
    ∀ i j, binaryComplement a H i j = a ∨ binaryComplement a H i j = 1 := by
  intro i j
  rcases hH i j with hij | hij
  · right
    simp [binaryComplement, hij]
  · left
    simp [binaryComplement, hij]

lemma weighted_binaryComplement_rank_one {n : ℕ} (w : Fin n → ℝ)
    (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    weightedArray w (binaryComplement a H) =
      vecMulVec (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)) -
        (1 - a) • weightedArray w H := by
  apply Matrix.ext
  intro i j
  simp only [weightedArray_apply, binaryComplement, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  ring

lemma weighted_binaryComplement_frobenius {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i j, H i j = 0 ∨ H i j = 1) :
    frobeniusSq (weightedArray w (binaryComplement a H)) =
      (∑ i, w i) ^ 2 - (1 - a) * (1 + a) * frobeniusSq (weightedArray w H) := by
  rw [weightedArray_frobenius w hw, weightedArray_frobenius w hw, sq, sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases hH i j with hij | hij <;> simp only [binaryComplement, hij] <;> ring

lemma binaryComplement_frobenius {n : ℕ} (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, H i j = 0 ∨ H i j = 1) :
    frobeniusSq (binaryComplement a H) = (n : ℝ) ^ 2 - (1 - a) * (1 + a) * frobeniusSq H := by
  have hw (T : Matrix (Fin n) (Fin n) ℝ) : weightedArray (fun _ => (1 : ℝ)) T = T := by
    apply Matrix.ext
    intro i j
    simp only [weightedArray_apply, Real.sqrt_one, one_mul, mul_one]
  have h := weighted_binaryComplement_frobenius (fun _ : Fin n => (1 : ℝ))
    (by intro i; norm_num) a H hH
  simpa only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

end NLA.SP08.Proof

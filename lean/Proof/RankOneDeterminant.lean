/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralCoordinates
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A diagonal matrix with one distinguished zero and an arbitrary rank-one update (§3.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

noncomputable def firstSplit (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

lemma firstSplit_inl (n : ℕ) (i : Fin 1) : firstSplit n (Sum.inl i) = 0 := by
  fin_cases i
  apply Fin.ext
  rfl

lemma firstSplit_inr (n : ℕ) (i : Fin n) : firstSplit n (Sum.inr i) = i.succ := by
  apply Fin.ext
  change 1 + i.val = i.val + 1
  omega

lemma diagonal_rank_one_det {n : ℕ} (d u : Fin (n + 1) → ℝ) (t : ℝ) (hd : d 0 = 0) :
    (Matrix.diagonal d + t • vecMulVec u u).det = t * u 0 ^ 2 * ∏ i : Fin n, d i.succ := by
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero, Matrix.det_diagonal, Fin.prod_univ_succ, hd, zero_mul]
  by_cases hu : u 0 = 0
  · rw [Matrix.det_eq_zero_of_row_eq_zero 0]
    · simp [hu]
    · intro j
      by_cases hj : j = 0
      · subst j
        simp [Matrix.add_apply, Matrix.diagonal, hd, hu, Matrix.vecMulVec_apply]
      · simp [Matrix.add_apply, Matrix.diagonal, Ne.symm hj, hu, Matrix.vecMulVec_apply]
  let a := t * u 0 ^ 2
  have ha : a ≠ 0 := mul_ne_zero ht (pow_ne_zero 2 hu)
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => a
  let B : Matrix (Fin 1) (Fin n) ℝ := fun _ j => t * u 0 * u j.succ
  let C : Matrix (Fin n) (Fin 1) ℝ := fun i _ => t * u i.succ * u 0
  let D : Matrix (Fin n) (Fin n) ℝ :=
    diagonal (fun i => d i.succ) + t • vecMulVec (fun i => u i.succ) (fun i => u i.succ)
  have hAdet : A.det = a := Matrix.det_fin_one A
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (by
    rw [hAdet]
    exact isUnit_iff_ne_zero.mpr ha)
  have hinv : (⅟A) 0 0 = 1 / a := by
    have h := congrFun (congrFun (mul_invOf_self A) 0) 0
    change (∑ k : Fin 1, A 0 k * (⅟A) k 0) = 1 at h
    simp only [Fin.sum_univ_one, A] at h
    apply (eq_div_iff ha).mpr
    nlinarith
  have hschur : D - C * ⅟A * B = diagonal (fun i => d i.succ) := by
    apply Matrix.ext
    intro i j
    change (diagonal (fun i => d i.succ)) i j + t * (u i.succ * u j.succ) -
      (∑ k : Fin 1, (∑ l : Fin 1, (t * u i.succ * u 0) * (⅟A) l k) *
        (t * u 0 * u j.succ)) = (diagonal (fun i => d i.succ)) i j
    simp only [Fin.sum_univ_one, hinv]
    dsimp only [a]
    field_simp [ht, hu]
    ring
  have hblock : (diagonal d + t • vecMulVec u u).submatrix (firstSplit n) (firstSplit n) =
      fromBlocks A B C D := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change (diagonal d) (firstSplit n (Sum.inl i)) (firstSplit n (Sum.inl j)) +
        t * (u (firstSplit n (Sum.inl i)) * u (firstSplit n (Sum.inl j))) = a
      rw [firstSplit_inl, firstSplit_inl]
      simp [Matrix.diagonal, hd, a, pow_two]
    · change (diagonal d) (firstSplit n (Sum.inl i)) (firstSplit n (Sum.inr j)) +
        t * (u (firstSplit n (Sum.inl i)) * u (firstSplit n (Sum.inr j))) = t * u 0 * u j.succ
      rw [firstSplit_inl, firstSplit_inr]
      simp [Matrix.diagonal, Ne.symm (Fin.succ_ne_zero j), mul_assoc]
    · change (diagonal d) (firstSplit n (Sum.inr i)) (firstSplit n (Sum.inl j)) +
        t * (u (firstSplit n (Sum.inr i)) * u (firstSplit n (Sum.inl j))) = t * u i.succ * u 0
      rw [firstSplit_inr, firstSplit_inl]
      simp [Matrix.diagonal, Fin.succ_ne_zero, mul_assoc]
    · change (diagonal d) (firstSplit n (Sum.inr i)) (firstSplit n (Sum.inr j)) +
        t * (u (firstSplit n (Sum.inr i)) * u (firstSplit n (Sum.inr j))) =
          (diagonal (fun i => d i.succ)) i j + t * (u i.succ * u j.succ)
      rw [firstSplit_inr, firstSplit_inr]
      simp [Matrix.diagonal]
  rw [← Matrix.det_submatrix_equiv_self (firstSplit n), hblock,
    Matrix.det_fromBlocks₁₁ A B C D, hschur, hAdet, Matrix.det_diagonal]

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SmallCompressions
public import Proof.OrderedMinmax
public import Proof.MatrixData

/-! Small principal arrays give spectral and Frobenius bounds in arbitrary order. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma two_eigenvalue_squares_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (i j : Fin n) (hij : i ≠ j) :
    orderedValue hA i ^ 2 + orderedValue hA j ^ 2 ≤ frobeniusSq A := by
  classical
  rw [ordered_frobenius A hA]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin n)))
    (fun k _ _ => sq_nonneg (orderedValue hA k))
  simpa only [Finset.sum_pair hij] using h

lemma loop_neighbor_spectral_bounds {n : ℕ} (H : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (hH : H.IsHermitian) (f : Fin 2 ↪ Fin (n + 2)) (hsub : H.submatrix f f = loopNeighbor) :
    let p := orderedValue hH 0
    let b := orderedValue hH (Fin.last (n + 1))
    8 / 5 < p ∧ b < 0 ∧ 3 / 8 < frobeniusSq H - p ^ 2 ∧ 1 ≤ p * (-b) := by
  dsimp only
  have htop := principal_compression_ordered_le f H hH (hH.submatrix f) 0
  have hbot := principal_compression_bottom f H hH (hH.submatrix f)
  rw [orderedValue_congr hsub (hH.submatrix f) loopNeighbor_isHermitian 0] at htop
  rw [orderedValue_congr hsub (hH.submatrix f) loopNeighbor_isHermitian (Fin.last 1)] at hbot
  change orderedValue loopNeighbor_isHermitian 0 ≤ orderedValue hH 0 at htop
  change orderedValue hH (Fin.last (n + 1)) ≤ orderedValue loopNeighbor_isHermitian 1 at hbot
  obtain ⟨hsmall, _, hb, hbq, hprod⟩ := loopNeighbor_bounds
  have hi : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro he
    have h := congrArg (fun i : Fin (n + 2) => i.val) he
    change 0 = n + 1 at h
    omega
  have hsq := two_eigenvalue_squares_le_frobenius H hH 0 (Fin.last (n + 1)) hi
  have hproduct := mul_le_mul htop (neg_le_neg hbot)
    (by linarith : 0 ≤ -orderedValue loopNeighbor_isHermitian 1)
    (by linarith : 0 ≤ orderedValue hH 0)
  exact ⟨lt_of_lt_of_le hsmall htop, lt_of_le_of_lt hbot hb,
    by nlinarith, by nlinarith⟩

noncomputable def shiftedDiffering (beta : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • differingRows + ((2 - beta) / (2 * beta)) • vecMulVec 1 1

lemma shiftedDiffering_isHermitian (beta : ℝ) : (shiftedDiffering beta).IsHermitian := by
  exact (differingRows_isHermitian.smul (by simp [IsSelfAdjoint])).add
    ((outer_isHermitian 1).smul (by simp [IsSelfAdjoint]))

lemma shiftedDiffering_middle (beta : ℝ) (hb : 0 < beta ∧ beta ≤ 2) :
    1 / 2 ≤ orderedValue (shiftedDiffering_isHermitian beta) 1 := by
  have hhalf : ((1 / 2 : ℝ) • differingRows).IsHermitian :=
    differingRows_isHermitian.smul (by simp [IsSelfAdjoint])
  have hmono := orderedValue_mono_of_quadratic_le ((1 / 2 : ℝ) • differingRows)
    (shiftedDiffering beta) hhalf (shiftedDiffering_isHermitian beta) (fun x => ?_) 1
  · rw [orderedValue_smul_pos differingRows differingRows_isHermitian (1 / 2) (by norm_num)
      hhalf 1, differingRows_spectrum.2.1] at hmono
    norm_num at hmono
    exact hmono
  · rw [shiftedDiffering, Matrix.add_mulVec, dotProduct_add]
    simp only [Matrix.smul_mulVec, dotProduct_smul, quadratic_outer, smul_eq_mul]
    have hcoeff : 0 ≤ (2 - beta) / (2 * beta) :=
      div_nonneg (by linarith) (mul_pos (by norm_num) hb.1).le
    nlinarith [mul_nonneg hcoeff (sq_nonneg (x ⬝ᵥ (1 : Fin 3 → ℝ)))]

lemma differing_rows_spectral_bound {n : ℕ} (A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    (hA : A.IsHermitian) (f : Fin 3 ↪ Fin (n + 3)) (beta : ℝ) (hb : 0 < beta ∧ beta ≤ 2)
    (hsub : A.submatrix f f = shiftedDiffering beta) : 1 / 2 ≤ orderedValue hA 1 := by
  have h := principal_compression_ordered_le f A hA (hA.submatrix f) 1
  rw [orderedValue_congr hsub (hA.submatrix f) (shiftedDiffering_isHermitian beta) 1] at h
  exact (shiftedDiffering_middle beta hb).trans h

end NLA.SP08.Proof

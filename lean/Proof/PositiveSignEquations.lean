/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignSetRoots
public import Proof.BinaryComplement

/-! The sign equations of the bottom vector in the positive-sum case (§6.5): both signs occur,
the scaled vector solves `K z = z + 1`, and the negative side has Perron root below one. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A nonzero vector orthogonal to a strictly positive one takes both signs. -/
lemma orthogonal_both_signs {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (horth : x ⬝ᵥ y = 0) (hy : y ≠ 0) : (∃ i, 0 < y i) ∧ ∃ j, y j < 0 := by
  have hzero_of (hsign : ∀ i, 0 ≤ x i * y i) : y = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hsign i)).mp horth
    funext i
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h | h
    · exact absurd h (hx i).ne'
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply hy
    have hneg : x ⬝ᵥ (-y) = 0 := by rw [dotProduct_neg, horth, neg_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hx i).le (neg_nonneg.mpr (h i)))).mp hneg
    funext i
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h' | h'
    · exact absurd h' (hx i).ne'
    · exact neg_eq_zero.mp h'
  · by_contra h
    push Not at h
    exact hy (hzero_of (fun i => mul_nonneg (hx i).le (h i)))

/-- The row equation of a binary complement `A = 1 - beta H` at a bottom eigenvector. -/
lemma binaryComplement_mulVec {n : ℕ} (a : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    (binaryComplement a H *ᵥ y) i = (∑ j, y j) - (1 - a) * (H *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct, binaryComplement, sub_mul, one_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- Positive-sum normalization: from `Σ y - beta (Hy)_i = -beta r y_i` with `Y=Σ y>0`, the scaled
vector `z = (beta r/Y) y` solves `K z = z + 1` for cell masses `1/r`, with `Σ z/r = beta`. -/
lemma positive_sum_scaled_equation {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta r : ℝ)
    (hb : 0 < beta) (hr : 0 < r) (y : Fin n → ℝ) (hY : 0 < ∑ j, y j)
    (heig : ∀ i, (∑ j, y j) - beta * (H *ᵥ y) i = -beta * r * y i) :
    let z : Fin n → ℝ := fun i => beta * r / (∑ j, y j) * y i
    (∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1) ∧
      ∑ i, (1 / r) * z i = beta := by
  intro z
  have hYne : (∑ j, y j) ≠ 0 := hY.ne'
  constructor
  · intro i
    have hk : kernelAction (fun _ => 1 / r) H z i =
        (1 / r) * (beta * r / (∑ j, y j)) * (H *ᵥ y) i := by
      simp only [kernelAction, Matrix.mulVec, dotProduct, Finset.mul_sum, z]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hrow : (H *ᵥ y) i = ((∑ j, y j) + beta * r * y i) / beta := by
      field_simp
      linarith [heig i]
    rw [hk, hrow]
    simp only [z]
    field_simp
    ring
  · simp only [z, ← Finset.mul_sum]
    field_simp

/-- The negative-side mask: `H` restricted to the negative coordinates of `z`, zero elsewhere. -/
noncomputable def negativeMask {n : ℕ} (z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => if z i < 0 ∧ z j < 0 then H i j else 0

lemma negativeMask_isHermitian {n : ℕ} (z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) : (negativeMask z H).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  have hsym : H j i = H i j := by
    have h := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hH) i) j
    simpa only [Matrix.transpose_apply] using h
  simp only [Matrix.transpose_apply, negativeMask, hsym, and_comm]

/-- The negative side has Perron root below one: with no edges between opposite signs, the
masked solution `u=-z` on the negative side and `u=1` elsewhere solves `u - K u = 1`. -/
lemma negative_side_root_lt_one {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hentries : ∀ i j, 0 ≤ H i j) (r : ℝ) (hr : 0 < r)
    (z : Fin n → ℝ) (hcut : ∀ i j, z i * z j < 0 → H i j = 0)
    (heq : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1) :
    sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
      (negativeMask_isHermitian z H hH)).eigenvalues) < 1 := by
  apply weighted_root_lt_one_of_resolvent hn (fun _ => 1 / r) (fun _ => by positivity)
    (negativeMask z H) (negativeMask_isHermitian z H hH)
    (fun i j => by unfold negativeMask; split_ifs <;> simp [hentries i j])
    (fun i => if z i < 0 then -z i else 1)
    (fun i => by split_ifs with h <;> linarith)
  intro i
  by_cases hi : z i < 0
  · have hfull := heq i
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        -kernelAction (fun _ => 1 / r) (negativeMask z H)
          (fun i => if z i < 0 then -z i else 1) i := by
      simp only [kernelAction, negativeMask, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j < 0
      · simp only [hi, hj, and_self, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · rw [← h0]
          simp
        · have hzero := hcut i j (mul_neg_of_neg_of_pos hi hpos)
          simp only [hzero, hi, hj, and_false, ite_false]
          ring
    simp only [hi, ite_true]
    linarith
  · simp only [hi, ite_false, kernelAction, negativeMask, false_and]
    norm_num

end NLA.SP08.Proof

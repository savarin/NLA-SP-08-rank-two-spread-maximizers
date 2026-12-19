/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ReplacementBottom
public import Proof.WeightedCompression

/-! The positive replacement bottom eigenvalue with a general update vector (§6.5). Fractional
cells use the update vector `sqrt(mass)`; the unweighted statement is the case `u=1`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The rank-one complement `H - (1/beta) u uᵀ` with a general update vector `u`. -/
noncomputable def weightedComplement {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta : ℝ)
    (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := H - (1 / beta) • vecMulVec u u

lemma weightedComplement_isHermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (u : Fin n → ℝ) : (weightedComplement H beta u).IsHermitian :=
  hH.sub ((outer_isHermitian u).smul (by simp [IsSelfAdjoint]))

lemma weightedComplement_one {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta : ℝ) :
    weightedComplement H beta 1 = rankOneComplement H beta := rfl

lemma negative_weighted_quadratic {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta : ℝ)
    (u x : Fin n → ℝ) :
    x ⬝ᵥ (-weightedComplement H beta u *ᵥ x) = -(x ⬝ᵥ (H *ᵥ x)) + (1 / beta) * (x ⬝ᵥ u) ^ 2 := by
  rw [Matrix.neg_mulVec]
  change x ⬝ᵥ (-(weightedComplement H beta u *ᵥ x)) = _
  rw [dotProduct_neg, weightedComplement, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, quadratic_outer]
  simp only [smul_eq_mul]
  ring

/-- A weighted resolvent solution `v - Hv = u` with `u·v = -beta` is an eigenvector at `-1`. -/
lemma weighted_resolvent_witness {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (hb : beta ≠ 0) (u v : Fin n → ℝ)
    (heq : ∀ i, v i - (H *ᵥ v) i = u i) (hsum : u ⬝ᵥ v = -beta) :
    v ≠ 0 ∧ (-weightedComplement H beta u) *ᵥ v = (-1 : ℝ) • v := by
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, dotProduct_zero] at hsum
    exact hb (by linarith)
  refine ⟨hv, ?_⟩
  funext i
  have hmul : ((-weightedComplement H beta u) *ᵥ v) i =
      (1 / beta) * (u ⬝ᵥ v) * u i - (H *ᵥ v) i := by
    rw [Matrix.neg_mulVec, weightedComplement, Matrix.sub_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec]
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
    ring
  rw [hmul, hsum]
  have hinv : (1 / beta) * (-beta) = -1 := by field_simp
  rw [hinv]
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith [heq i]

/-- The weighted replacement: under the penultimate gap of `-H`, the resolvent witness gives
the actual bottom eigenvalue `-1` of `-(H - (1/beta) u uᵀ)`, for any update vector `u`. -/
lemma weighted_replacement_bottom {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (hb : 0 < beta) (u v : Fin (k + 2) → ℝ)
    (heq : ∀ i, v i - (H *ᵥ v) i = u i) (hsum : u ⬝ᵥ v = -beta)
    (hpenult : -1 < orderedValue hH.neg ⟨k, by omega⟩) :
    orderedValue (weightedComplement_isHermitian H hH beta u).neg (Fin.last (k + 1)) = -1 := by
  let T := -weightedComplement H beta u
  let hT := (weightedComplement_isHermitian H hH beta u).neg
  obtain ⟨hv, heig⟩ := weighted_resolvent_witness H beta hb.ne' u v heq hsum
  have hmono := orderedValue_mono_of_quadratic_le (-H) T hH.neg hT (fun x => ?_) ⟨k, by omega⟩
  · exact bottom_eq_of_witness T hT v hv (-1) heig (hpenult.trans_le hmono)
  · rw [negative_quadratic, negative_weighted_quadratic]
    have hcoeff : 0 ≤ 1 / beta := div_nonneg (by norm_num) hb.le
    nlinarith [mul_nonneg hcoeff (sq_nonneg (x ⬝ᵥ u))]

/-- The square-root mass update vector of a weighted cell array. -/
noncomputable def sqrtMass {k : ℕ} (w : Fin k → ℝ) : Fin k → ℝ := fun i => Real.sqrt (w i)

lemma sqrtMass_dot_self {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    sqrtMass w ⬝ᵥ sqrtMass w = ∑ i, w i := by
  simp only [dotProduct, sqrtMass]
  exact Finset.sum_congr rfl (fun i _ => Real.mul_self_sqrt (hw i))

/-- Fractional cells: the replacement bottom with update vector `sqrt(mass)`. -/
lemma sqrtMass_replacement_bottom {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (hb : 0 < beta) (w v : Fin (k + 2) → ℝ)
    (heq : ∀ i, v i - (H *ᵥ v) i = Real.sqrt (w i))
    (hsum : ∑ i, Real.sqrt (w i) * v i = -beta)
    (hpenult : -1 < orderedValue hH.neg ⟨k, by omega⟩) :
    orderedValue (weightedComplement_isHermitian H hH beta (sqrtMass w)).neg
      (Fin.last (k + 1)) = -1 :=
  weighted_replacement_bottom H hH beta hb (sqrtMass w) v heq hsum hpenult

/-- The gap of §6.5: if `H = R + c zzᵀ` with `c ≥ 0` and every eigenvalue of `R` below one,
then every eigenvalue of `-H` except possibly the bottom lies strictly above `-1`. In the
replacement, `c zzᵀ` is the clique of mass `p` and `R` carries the graph with root below one. -/
lemma penultimate_gap_of_rank_one_update {k : ℕ} (H R : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hR : R.IsHermitian) (z : Fin (k + 2) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hHR : H = R + c • vecMulVec z z) (htop : orderedValue hR 0 < 1) :
    -1 < orderedValue hH.neg ⟨k, by omega⟩ := by
  have hB : -H = -R - c • vecMulVec z z := by
    rw [hHR, neg_add, sub_eq_add_neg]
  obtain ⟨_, hshift⟩ := rank_one_downdate_interlacing (-R) (-H) hR.neg hH.neg z c hc hB
  have h := hshift ⟨k, by omega⟩ (by simp)
  have hlast := (ordered_neg_extremes (k := k + 1) R hR).2
  change orderedValue hR.neg (Fin.last (k + 1)) ≤ orderedValue hH.neg ⟨k, by omega⟩ at h
  linarith

/-- The weighted replacement bottom with the gap supplied by the rank-one clique structure. -/
lemma weighted_replacement_bottom_of_update {k : ℕ}
    (H R : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hH : H.IsHermitian) (hR : R.IsHermitian)
    (z : Fin (k + 2) → ℝ) (c : ℝ) (hc : 0 ≤ c) (hHR : H = R + c • vecMulVec z z)
    (htop : orderedValue hR 0 < 1) (beta : ℝ) (hb : 0 < beta) (u v : Fin (k + 2) → ℝ)
    (heq : ∀ i, v i - (H *ᵥ v) i = u i) (hsum : u ⬝ᵥ v = -beta) :
    orderedValue (weightedComplement_isHermitian H hH beta u).neg (Fin.last (k + 1)) = -1 :=
  weighted_replacement_bottom H hH beta hb u v heq hsum
    (penultimate_gap_of_rank_one_update H R hH hR z c hc hHR htop)

/-- In cell coordinates the update `J/beta` becomes `(1/beta) sqrt(mass) sqrt(mass)ᵀ`: the cell
array of the complement is the weighted complement with update `sqrt(mass)`. -/
lemma weightedArray_complement {k : ℕ} (w : Fin k → ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (beta : ℝ) :
    weightedComplement (weightedArray w T) beta (sqrtMass w) =
      weightedArray w (rankOneComplement T beta) := by
  ext i j
  simp only [weightedComplement, rankOneComplement, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, weightedArray_apply, sqrtMass, Pi.one_apply, smul_eq_mul]
  ring

/-- The complement of a repeated array is the repeated array of the complement. -/
lemma repeatedArray_complement {n k : ℕ} (cell : Fin n → Fin k) (T : Matrix (Fin k) (Fin k) ℝ)
    (beta : ℝ) :
    repeatedArray cell (rankOneComplement T beta) =
      rankOneComplement (repeatedArray cell T) beta := by
  ext i j
  simp [repeatedArray, rankOneComplement]

/-- Nonzero spectra: the actual complement `H - J/beta` of a repeated array and the weighted
complement of its cell array with update `sqrt(mass)` share every nonzero eigenvalue. -/
lemma repeated_complement_nonzero_spectrum {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) (beta r : ℝ) (hr : r ≠ 0) :
    r ∈ spectrum ℝ (rankOneComplement (repeatedArray cell T) beta) ↔
      r ∈ spectrum ℝ (weightedComplement (weightedArray (cellMass cell) T) beta
        (sqrtMass (cellMass cell))) := by
  rw [← repeatedArray_complement, weightedArray_complement]
  exact repeated_weighted_nonzero_spectrum cell (rankOneComplement T beta) r hr

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralCoordinates
public import Proof.PositiveStructure

/-! Restrict a nonnegative Perron vector to a closed component and normalize it. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma perron_zero_coordinate_edge {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ)
    (heigen : H *ᵥ w = p • w) (i j : Fin n) (hi : w i = 0) (hj : 0 < w j) : H i j = 0 := by
  have hs : (∑ k, H i k * w k) = 0 := by
    have h := congrFun heigen i
    change (∑ k, H i k * w k) = p * w i at h
    simpa only [hi, mul_zero] using h
  have hterm := Finset.single_le_sum (fun k _ => mul_nonneg (hH i k) (hw k)) (Finset.mem_univ j)
  rw [hs] at hterm
  have hz : H i j * w j = 0 := le_antisymm hterm (mul_nonneg (hH i j) (hw j))
  exact (mul_eq_zero.mp hz).resolve_right hj.ne'

lemma closed_restriction_eigenvector {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (S : Finset (Fin n))
    (hclosed : ∀ i ∈ S, ∀ j ∉ S, H i j = 0) (w : Fin n → ℝ) (p : ℝ)
    (heigen : H *ᵥ w = p • w) :
    H *ᵥ (fun i => if i ∈ S then w i else 0) =
      p • (fun i => if i ∈ S then w i else 0) := by
  classical
  have hsym (i j : Fin n) : H i j = H j i := by
    have h := congrFun (congrFun hH.eq j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  funext i
  change (∑ j, H i j * (if j ∈ S then w j else 0)) = p * (if i ∈ S then w i else 0)
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hentry (j : Fin n) : H i j * (if j ∈ S then w j else 0) = H i j * w j := by
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
      · simp only [ite_eq_right hj, hclosed i hi j hj, zero_mul]
    simp_rw [hentry]
    exact congrFun heigen i
  · rw [ite_eq_right hi, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, hsym i j, hclosed j hj i hi, zero_mul]
    · rw [ite_eq_right hj, mul_zero]

lemma normalized_closed_perron {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (S : Finset (Fin n))
    (hclosed : ∀ i ∈ S, ∀ j ∉ S, H i j = 0) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (heigen : H *ᵥ w = p • w) (hpositive : ∃ i ∈ S, 0 < w i) :
    ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧ H *ᵥ v = p • v ∧
      ∀ i ∉ S, v i = 0 := by
  classical
  let u : Fin n → ℝ := fun i => if i ∈ S then w i else 0
  have hu : u ≠ 0 := by
    obtain ⟨i, hi, hwi⟩ := hpositive
    intro hz
    have hh := congrFun hz i
    change (if i ∈ S then w i else 0) = 0 at hh
    rw [ite_eq_left hi] at hh
    linarith
  have hnorm : 0 < u ⬝ᵥ u := by
    simpa only [dotProduct, pow_two] using sum_sq_pos_of_ne_zero u hu
  have hsqrt : 0 < Real.sqrt (u ⬝ᵥ u) := Real.sqrt_pos.mpr hnorm
  let c := 1 / Real.sqrt (u ⬝ᵥ u)
  have hc : 0 < c := div_pos (by norm_num) hsqrt
  refine ⟨c • u, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ c * u i
    apply mul_nonneg hc.le
    dsimp [u]
    split
    · exact hw i
    · exact le_rfl
  · rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    have hs := Real.sq_sqrt hnorm.le
    dsimp [c]
    field_simp
    nlinarith [hs]
  · rw [Matrix.mulVec_smul, closed_restriction_eigenvector H hH S hclosed w p heigen,
      smul_smul, smul_smul]
    congr 1
    ring
  · intro i hi
    change c * u i = 0
    simp only [u, ite_eq_right hi, mul_zero]

end NLA.SP08.Proof

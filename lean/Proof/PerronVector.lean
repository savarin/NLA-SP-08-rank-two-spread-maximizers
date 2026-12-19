/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RayleighEquality
public import Proof.KernelLowerBound

/-! Nonnegative Perron vectors and spectral-radius control for symmetric nonnegative matrices. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma abs_vector_norm {n : ℕ} (x : Fin n → ℝ) :
    (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = x ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro i _
  nlinarith [sq_abs (x i)]

lemma quadratic_abs_bound {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (x : Fin n → ℝ) :
    |x ⬝ᵥ (D *ᵥ x)| ≤ (fun i => |x i|) ⬝ᵥ (D *ᵥ (fun i => |x i|)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    |∑ i, ∑ j, x i * (D i j * x j)| ≤ ∑ i, |∑ j, x i * (D i j * x j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |x i * (D i j * x j)| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [abs_mul, abs_of_nonneg (hD i j)]

lemma nonnegative_top_eigenvector {n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (hentries : ∀ i j, 0 ≤ D i j) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ w ⬝ᵥ w = 1 ∧
      D *ᵥ w = sSup (Set.range hD.eigenvalues) • w := by
  have hne : (Set.range hD.eigenvalues).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := hne.csSup_mem (Set.finite_range hD.eigenvalues)
  let x : Fin n → ℝ := hD.eigenvectorBasis i
  let w : Fin n → ℝ := fun i => |x i|
  have hx : x ⬝ᵥ x = 1 := eigenvector_dot_self D hD i
  have hw : w ⬝ᵥ w = 1 := (abs_vector_norm x).trans hx
  have hquad : x ⬝ᵥ (D *ᵥ x) = sSup (Set.range hD.eigenvalues) := by
    rw [hD.mulVec_eigenvectorBasis, dotProduct_smul, hx, hi]
    simp only [smul_eq_mul, mul_one]
  have hupper := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) w
  rw [hw, mul_one] at hupper
  have habs := quadratic_abs_bound D hentries x
  rw [hquad] at habs
  refine ⟨w, fun i => abs_nonneg _, hw, ?_⟩
  apply quadratic_eq_upper_eigenvector D hD _
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) w hw
  have hle := le_abs_self (sSup (Set.range hD.eigenvalues))
  linarith

lemma nonnegative_spectral_abs_le_top {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (hentries : ∀ i j, 0 ≤ D i j) :
    ∀ i, |hD.eigenvalues i| ≤ sSup (Set.range hD.eigenvalues) := by
  intro i
  let x : Fin n → ℝ := hD.eigenvectorBasis i
  have hx : x ⬝ᵥ x = 1 := eigenvector_dot_self D hD i
  have hw : (fun i => |x i|) ⬝ᵥ (fun i => |x i|) = 1 := (abs_vector_norm x).trans hx
  have hquad : x ⬝ᵥ (D *ᵥ x) = hD.eigenvalues i := by
    rw [hD.mulVec_eigenvectorBasis, dotProduct_smul, hx]
    simp only [smul_eq_mul, mul_one]
  have hu := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) (fun i => |x i|)
  rw [hw, mul_one] at hu
  have ha := quadratic_abs_bound D hentries x
  rw [hquad] at ha
  exact ha.trans hu

lemma nonnegative_unit_sum_pos {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hunit : w ⬝ᵥ w = 1) : 0 < ∑ i, w i := by
  have hex : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    have hz : w = 0 := by
      funext i
      exact le_antisymm (h i) (hw i)
    rw [hz, zero_dotProduct] at hunit
    norm_num at hunit
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun i _ => hw i) ⟨i, Finset.mem_univ i, hi⟩

lemma weightedArray_nonneg {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 ≤ D i j) : ∀ i j, 0 ≤ weightedArray w D i j := by
  intro i j
  rw [weightedArray_apply]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hD i j)) (Real.sqrt_nonneg _)

end NLA.SP08.Proof

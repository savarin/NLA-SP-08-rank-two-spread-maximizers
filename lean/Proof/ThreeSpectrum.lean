/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeightedCompression

/-! Ordered real roots and eigenvectors of a symmetric three-dimensional compression. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

/-- Convert sorted spectral indices to Mathlib's reused matrix index. -/
noncomputable def sortedIndex3 : Fin 3 ≃ Fin 3 :=
  (finCongr (Fintype.card_fin 3).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))))

noncomputable def sortedValue3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (i : Fin 3) : ℝ := hA.eigenvalues (sortedIndex3 i)

lemma sortedValue3_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (i : Fin 3) :
    sortedValue3 hA i = hA.eigenvalues₀ (finCongr (Fintype.card_fin 3).symm i) := by
  simp [sortedValue3, sortedIndex3, Matrix.IsHermitian.eigenvalues]

lemma sortedValue3_antitone {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    Antitone (sortedValue3 hA) := by
  intro i j hij
  rw [sortedValue3_eq, sortedValue3_eq]
  apply hA.eigenvalues₀_antitone
  change i.val ≤ j.val
  exact hij

lemma sortedValue3_range {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    Set.range hA.eigenvalues = Set.range (sortedValue3 hA) := by
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨sortedIndex3.symm i, ?_⟩
    simp [sortedValue3]
  · rintro ⟨i, rfl⟩
    exact ⟨sortedIndex3 i, rfl⟩

lemma three_charpoly_factor (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    A.charpoly = (X - C (sortedValue3 hA 0)) * (X - C (sortedValue3 hA 1)) *
      (X - C (sortedValue3 hA 2)) := by
  rw [hA.charpoly_eq]
  have h : (∏ i : Fin 3, (X - C (hA.eigenvalues i))) =
      ∏ i : Fin 3, (X - C (sortedValue3 hA i)) := by
    exact (sortedIndex3.prod_comp (fun i => X - C (hA.eigenvalues i))).symm
  change (∏ i : Fin 3, (X - C (hA.eigenvalues i))) = _
  rw [h, Fin.prod_univ_three]

lemma three_trace (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    A.trace = sortedValue3 hA 0 + sortedValue3 hA 1 + sortedValue3 hA 2 := by
  have h : A.trace = ∑ i : Fin 3, hA.eigenvalues i := by simpa using hA.trace_eq_sum_eigenvalues
  rw [← sortedIndex3.sum_comp hA.eigenvalues] at h
  simpa only [Fin.sum_univ_three, sortedValue3] using h

lemma three_det (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    A.det = sortedValue3 hA 0 * sortedValue3 hA 1 * sortedValue3 hA 2 := by
  have h : A.det = ∏ i : Fin 3, hA.eigenvalues i := by simpa using hA.det_eq_prod_eigenvalues
  rw [← sortedIndex3.prod_comp hA.eigenvalues] at h
  simpa only [Fin.prod_univ_three, sortedValue3] using h

lemma three_second_coefficient (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    A.charpoly.coeff 1 = sortedValue3 hA 0 * sortedValue3 hA 1 +
      sortedValue3 hA 0 * sortedValue3 hA 2 + sortedValue3 hA 1 * sortedValue3 hA 2 := by
  have hpoly (u v w : ℝ) :
      (X - C u) * (X - C v) * (X - C w) = (X : ℝ[X]) ^ 3 - C (u + v + w) * X ^ 2 +
        C (u * v + u * w + v * w) * X - C (u * v * w) := by
    simp only [map_add, map_mul]
    ring
  rw [three_charpoly_factor A hA, hpoly]
  simp [Polynomial.coeff_mul_X_pow']

lemma three_spread (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    spread A hA = sortedValue3 hA 0 - sortedValue3 hA 2 := by
  apply spread_eq_sub_of_bounds A hA (sortedValue3 hA 2) (sortedValue3 hA 0)
  · rw [sortedValue3_range]
    exact Set.mem_range_self 2
  · rw [sortedValue3_range]
    exact Set.mem_range_self 0
  · intro i
    let j := sortedIndex3.symm i
    have hval : hA.eigenvalues i = sortedValue3 hA j := by simp [j, sortedValue3]
    rw [hval]
    constructor
    · exact sortedValue3_antitone hA (by omega : j ≤ (2 : Fin 3))
    · exact sortedValue3_antitone hA (by omega : (0 : Fin 3) ≤ j)

lemma three_extrema (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    sSup (Set.range hA.eigenvalues) = sortedValue3 hA 0 ∧
      sInf (Set.range hA.eigenvalues) = sortedValue3 hA 2 := by
  have hne : (Set.range hA.eigenvalues).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hu : IsGreatest (Set.range hA.eigenvalues) (sortedValue3 hA 0) := by
    rw [sortedValue3_range]
    refine ⟨Set.mem_range_self 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact sortedValue3_antitone hA (by omega : (0 : Fin 3) ≤ i)
  have hl : IsLeast (Set.range hA.eigenvalues) (sortedValue3 hA 2) := by
    rw [sortedValue3_range]
    refine ⟨Set.mem_range_self 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact sortedValue3_antitone hA (by omega : i ≤ (2 : Fin 3))
  exact ⟨hu.csSup_eq, hl.csInf_eq⟩

noncomputable def sortedVector3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (i : Fin 3) : Fin 3 → ℝ := hA.eigenvectorBasis (sortedIndex3 i)

lemma sortedVector3_unit {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (i : Fin 3) :
    sortedVector3 hA i ⬝ᵥ sortedVector3 hA i = 1 :=
  eigenvector_dot_self A hA (sortedIndex3 i)

lemma sortedVector3_eigen {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (i : Fin 3) :
    A *ᵥ sortedVector3 hA i = sortedValue3 hA i • sortedVector3 hA i := by
  exact hA.mulVec_eigenvectorBasis (sortedIndex3 i)

lemma sortedVector3_orthogonal {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian)
    (i j : Fin 3) (hij : i ≠ j) : sortedVector3 hA i ⬝ᵥ sortedVector3 hA j = 0 := by
  have h := hA.eigenvectorBasis.inner_eq_zero (sortedIndex3.injective.ne hij)
  have h' : sortedVector3 hA j ⬝ᵥ sortedVector3 hA i = 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, sortedVector3] using h
  exact (dotProduct_comm _ _).trans h'

lemma three_root (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (i : Fin 3) :
    A.charpoly.eval (sortedValue3 hA i) = 0 := by
  have h := (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    (hA.eigenvalues_mem_spectrum_real (sortedIndex3 i)))
  exact h

lemma three_spread_sq (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    spread A hA ^ 2 = A.trace ^ 2 + 2 * A.trace * sortedValue3 hA 1 -
      3 * sortedValue3 hA 1 ^ 2 - 4 * A.charpoly.coeff 1 := by
  rw [three_spread A hA, three_trace A hA, three_second_coefficient A hA]
  ring

lemma dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma top_positive_of_quadratic (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (v : Fin 3 → ℝ) (hv : 0 < v ⬝ᵥ (A *ᵥ v)) : 0 < sortedValue3 hA 0 := by
  have hbound := quadratic_le_of_eigenvalues_le A hA (sSup (Set.range hA.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
  rw [(three_extrema A hA).1] at hbound
  by_contra h
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (dot_self_nonneg v)
  linarith

lemma bottom_negative_of_quadratic (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (v : Fin 3 → ℝ) (hv : v ⬝ᵥ (A *ᵥ v) < 0) : sortedValue3 hA 2 < 0 := by
  have hbound := le_quadratic_of_le_eigenvalues A hA (sInf (Set.range hA.eigenvalues))
    (fun i => csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) v
  rw [(three_extrema A hA).2] at hbound
  by_contra h
  have hnonneg := mul_nonneg (le_of_not_gt h) (dot_self_nonneg v)
  linarith

lemma ordered_value_le_of_quadratic (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (i : Fin 3) (t : ℝ) (hbound : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ t * (v ⬝ᵥ v)) :
    sortedValue3 hA i ≤ t := by
  have h := hbound (sortedVector3 hA i)
  rw [sortedVector3_eigen, dotProduct_smul, sortedVector3_unit] at h
  simpa only [smul_eq_mul, mul_one] using h

lemma ordered_value_ge_of_quadratic (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (i : Fin 3) (t : ℝ) (hbound : ∀ v : Fin 3 → ℝ, t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    t ≤ sortedValue3 hA i := by
  have h := hbound (sortedVector3 hA i)
  rw [sortedVector3_eigen, dotProduct_smul, sortedVector3_unit] at h
  simpa only [smul_eq_mul, mul_one] using h

lemma quadratic_three (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = v 0 ^ 2 * A 0 0 + v 1 ^ 2 * A 1 1 + v 2 ^ 2 * A 2 2 +
      v 0 * v 1 * (A 0 1 + A 1 0) + v 0 * v 2 * (A 0 2 + A 2 0) +
      v 1 * v 2 * (A 1 2 + A 2 1) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma norm_three (v : Fin 3 → ℝ) : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three]
  ring

end NLA.SP08.Proof

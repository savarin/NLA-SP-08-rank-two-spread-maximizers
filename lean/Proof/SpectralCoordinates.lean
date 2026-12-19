/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RayleighEquality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Ordered eigenvectors, spectral coordinates and rectangular constraint kernels. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

noncomputable def orderedIndex (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

noncomputable def orderedValue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : ℝ := hA.eigenvalues (orderedIndex n i)

noncomputable def orderedVector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : Fin n → ℝ := hA.eigenvectorBasis (orderedIndex n i)

lemma orderedValue_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    orderedValue hA i = hA.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) := by
  simp [orderedValue, orderedIndex, Matrix.IsHermitian.eigenvalues]

lemma orderedValue_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Antitone (orderedValue hA) := by
  intro i j hij
  rw [orderedValue_eq, orderedValue_eq]
  apply hA.eigenvalues₀_antitone
  exact hij

lemma orderedVector_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    A *ᵥ orderedVector hA i = orderedValue hA i • orderedVector hA i :=
  hA.mulVec_eigenvectorBasis (orderedIndex n i)

lemma orderedVector_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i j : Fin n) :
    orderedVector hA i ⬝ᵥ orderedVector hA j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    exact eigenvector_dot_self A hA (orderedIndex n i)
  · simp only [hij, ite_false]
    have h := hA.eigenvectorBasis.inner_eq_zero ((orderedIndex n).injective.ne hij)
    have h' : orderedVector hA j ⬝ᵥ orderedVector hA i = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, orderedVector] using h
    exact (dotProduct_comm _ _).trans h'

noncomputable def familyCombination {n k : ℕ} (e : Fin k → Fin n → ℝ)
    (c : Fin k → ℝ) : Fin n → ℝ := ∑ i, c i • e i

lemma family_dot_combination {n k : ℕ} (e : Fin k → Fin n → ℝ)
    (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (c : Fin k → ℝ) (i : Fin k) :
    e i ⬝ᵥ familyCombination e c = c i := by
  simp [familyCombination, dotProduct_sum, dotProduct_smul, he]

lemma family_combination_dot {n k : ℕ} (e : Fin k → Fin n → ℝ)
    (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) (c d : Fin k → ℝ) :
    familyCombination e c ⬝ᵥ familyCombination e d = ∑ i, c i * d i := by
  rw [familyCombination, sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_dotProduct, family_dot_combination e he d i]
  rfl

lemma family_combination_quadratic {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k → Fin n → ℝ) (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (lambda c : Fin k → ℝ) (hAe : ∀ i, A *ᵥ e i = lambda i • e i) :
    familyCombination e c ⬝ᵥ (A *ᵥ familyCombination e c) = ∑ i, lambda i * c i ^ 2 := by
  have hmul : A *ᵥ familyCombination e c = familyCombination e (fun i => lambda i * c i) := by
    simp only [familyCombination, Matrix.mulVec_sum, Matrix.mulVec_smul, hAe]
    apply Finset.sum_congr rfl
    intro i _
    module
  rw [hmul, family_combination_dot e he]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma rectangular_constraint_kernel {k l : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) (hlk : l < k) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ M *ᵥ c = 0 := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin)
    (by simpa only [Module.finrank_pi, Fintype.card_fin] using hlk)
  obtain ⟨c, hc, hne⟩ := (LinearMap.ker M.mulVecLin).ne_bot_iff.mp hk
  exact ⟨c, hne, hc⟩

lemma sum_sq_pos_of_ne_zero {k : ℕ} (c : Fin k → ℝ) (hc : c ≠ 0) : 0 < ∑ i, c i ^ 2 := by
  have hnonneg : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i))
  have hne : c ⬝ᵥ c ≠ 0 := fun h => hc (dotProduct_self_eq_zero.mp h)
  simpa only [dotProduct, sq] using lt_of_le_of_ne' hnonneg hne

lemma orderedVector_expansion {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    familyCombination (orderedVector hA) (fun i => orderedVector hA i ⬝ᵥ x) = x := by
  have h := hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)
  have h' := congrArg WithLp.ofLp h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at h'
  change (∑ i, (x ⬝ᵥ hA.eigenvectorBasis i) • (hA.eigenvectorBasis i : Fin n → ℝ)) = x at h'
  rw [← (orderedIndex n).sum_comp
    (fun i => (x ⬝ᵥ hA.eigenvectorBasis i) • (hA.eigenvectorBasis i : Fin n → ℝ))] at h'
  simpa only [familyCombination, orderedVector, dotProduct_comm] using h'

lemma family_constraint_coefficients {n k l : ℕ} (e : Fin k → Fin n → ℝ)
    (f : Fin l → Fin n → ℝ) (hlk : l < k) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ ∀ j, f j ⬝ᵥ familyCombination e c = 0 := by
  let M : Matrix (Fin l) (Fin k) ℝ := fun j i => f j ⬝ᵥ e i
  obtain ⟨c, hc, hMc⟩ := rectangular_constraint_kernel M hlk
  refine ⟨c, hc, ?_⟩
  intro j
  have h := congrFun hMc j
  change (∑ i, (f j ⬝ᵥ e i) * c i) = 0 at h
  rw [familyCombination, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  simpa only [mul_comm] using h

lemma family_quadratic_lower {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k → Fin n → ℝ) (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (lambda : Fin k → ℝ) (hAe : ∀ i, A *ᵥ e i = lambda i • e i)
    (r : ℝ) (hr : ∀ i, r ≤ lambda i) (c : Fin k → ℝ) :
    r * (familyCombination e c ⬝ᵥ familyCombination e c) ≤
      familyCombination e c ⬝ᵥ (A *ᵥ familyCombination e c) := by
  rw [family_combination_quadratic A e he lambda c hAe, family_combination_dot e he,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (c i))
  nlinarith

lemma ordered_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : Fin n → ℝ) : x ⬝ᵥ x = ∑ i, (orderedVector hA i ⬝ᵥ x) ^ 2 := by
  have h := family_combination_dot (orderedVector hA) (orderedVector_dot hA)
    (fun i => orderedVector hA i ⬝ᵥ x) (fun i => orderedVector hA i ⬝ᵥ x)
  rw [orderedVector_expansion] at h
  simpa only [sq] using h

lemma ordered_quadratic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, orderedValue hA i * (orderedVector hA i ⬝ᵥ x) ^ 2 := by
  have h := family_combination_quadratic A (orderedVector hA) (orderedVector_dot hA)
    (orderedValue hA) (fun i => orderedVector hA i ⬝ᵥ x) (orderedVector_eigen hA)
  rw [orderedVector_expansion] at h
  exact h

noncomputable def spectralPrefix {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hk : k ≤ n) (i : Fin k) : Fin n → ℝ :=
  orderedVector hA (Fin.castLE hk i)

lemma spectralPrefix_dot {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hk : k ≤ n) (i j : Fin k) :
    spectralPrefix hA hk i ⬝ᵥ spectralPrefix hA hk j = if i = j then 1 else 0 := by
  rw [spectralPrefix, spectralPrefix, orderedVector_dot]
  have hiff : Fin.castLE hk i = Fin.castLE hk j ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      exact congrArg (fun q : Fin n => q.val) h
    · exact congrArg (Fin.castLE hk)
  simp only [hiff]

lemma orthogonal_prefix_quadratic_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, i < j → orderedVector hA i ⬝ᵥ x = 0) :
    x ⬝ᵥ (A *ᵥ x) ≤ orderedValue hA j * (x ⬝ᵥ x) := by
  rw [ordered_norm hA x, ordered_quadratic hA x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hij : i < j
  · rw [hx i hij]
    norm_num
  · exact mul_le_mul_of_nonneg_right
      (orderedValue_antitone hA (le_of_not_gt hij)) (sq_nonneg _)

lemma orderedValue_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (heq : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    orderedValue hA i = orderedValue hB i := by
  subst B
  rfl

end NLA.SP08.Proof

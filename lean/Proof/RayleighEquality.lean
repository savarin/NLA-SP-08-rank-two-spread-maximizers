/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.EndpointReduction

/-! Equality in the Rayleigh bounds and orthonormal extreme eigenvectors. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma quadratic_eq_upper_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (u : ℝ) (hu : ∀ i, hA.eigenvalues i ≤ u)
    (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hq : x ⬝ᵥ (A *ᵥ x) = u) :
    A *ᵥ x = u • x := by
  have hp : (u • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      affine_posSemidef A hA (-1) u (by intro i; linarith [hu i])
  have hz : star x ⬝ᵥ ((u • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ x) = 0 := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hx, hq, mul_one, sub_self]
  have hk := hp.dotProduct_mulVec_zero_iff.mp hz
  rw [sub_mulVec, smul_mulVec, one_mulVec] at hk
  exact (sub_eq_zero.mp hk).symm

lemma quadratic_eq_lower_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (l : ℝ) (hl : ∀ i, l ≤ hA.eigenvalues i)
    (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hq : x ⬝ᵥ (A *ᵥ x) = l) :
    A *ᵥ x = l • x := by
  have hp : (A - l • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    simpa only [one_smul, neg_smul, sub_eq_add_neg] using
      affine_posSemidef A hA 1 (-l) (by intro i; linarith [hl i])
  have hz : star x ⬝ᵥ ((A - l • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) = 0 := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hx, hq, mul_one, sub_self]
  have hk := hp.dotProduct_mulVec_zero_iff.mp hz
  rw [sub_mulVec, smul_mulVec, one_mulVec] at hk
  exact sub_eq_zero.mp hk

lemma rayleigh_equality_eigenvectors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (x y : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (heq : x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y) = spread A hA) :
    A *ᵥ x = sSup (Set.range hA.eigenvalues) • x ∧
      A *ᵥ y = sInf (Set.range hA.eigenvalues) • y := by
  have hu (i) := le_csSup (Set.finite_range hA.eigenvalues).bddAbove
    (show hA.eigenvalues i ∈ Set.range hA.eigenvalues from ⟨i, rfl⟩)
  have hl (i) := csInf_le (Set.finite_range hA.eigenvalues).bddBelow
    (show hA.eigenvalues i ∈ Set.range hA.eigenvalues from ⟨i, rfl⟩)
  have hux := quadratic_le_of_eigenvalues_le A hA _ hu x
  have hly := le_quadratic_of_le_eigenvalues A hA _ hl y
  rw [hx, mul_one] at hux
  rw [hy, mul_one] at hly
  dsimp [spread] at heq
  constructor
  · apply quadratic_eq_upper_eigenvector A hA _ hu x hx
    linarith
  · apply quadratic_eq_lower_eigenvector A hA _ hl y hy
    linarith

/-- Orthonormal top and bottom eigenvectors, at the actual finite spectral extrema. -/
structure ExtremePair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  x_unit : x ⬝ᵥ x = 1
  y_unit : y ⬝ᵥ y = 1
  perpendicular : x ⬝ᵥ y = 0
  top_eigen : A *ᵥ x = sSup (Set.range hA.eigenvalues) • x
  bottom_eigen : A *ᵥ y = sInf (Set.range hA.eigenvalues) • y

lemma extremePair_exists {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hpos : 0 < spread A hA) : Nonempty (ExtremePair A hA) := by
  have hne : (Set.range hA.eigenvalues).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := hne.csSup_mem (Set.finite_range hA.eigenvalues)
  obtain ⟨j, hj⟩ := hne.csInf_mem (Set.finite_range hA.eigenvalues)
  have hij : i ≠ j := by
    intro h
    subst j
    dsimp [spread] at hpos
    linarith
  refine ⟨⟨_, _, eigenvector_dot_self A hA i, eigenvector_dot_self A hA j, ?_, ?_, ?_⟩⟩
  · have h := hA.eigenvectorBasis.inner_eq_zero hij
    have h' : (hA.eigenvectorBasis j : Fin n → ℝ) ⬝ᵥ
        (hA.eigenvectorBasis i : Fin n → ℝ) = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h
    exact (dotProduct_comm _ _).trans h'
  · rw [hA.mulVec_eigenvectorBasis, hi]
  · rw [hA.mulVec_eigenvectorBasis, hj]

lemma ExtremePair.score_eq_spread {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} (p : ExtremePair A hA) :
    linearScore (rayleighCoefficient p.x p.y) A = spread A hA := by
  rw [rayleighScore_eq, p.top_eigen, p.bottom_eigen, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, p.x_unit, p.y_unit, mul_one, spread]

end NLA.SP08.Proof

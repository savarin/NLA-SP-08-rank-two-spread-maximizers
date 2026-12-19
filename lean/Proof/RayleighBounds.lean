/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralSupport
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Rayleigh bounds and extreme unit eigenvectors for the endpoint reduction. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Unitary

lemma affine_posSemidef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (s t : ℝ) (h : ∀ i, 0 ≤ s * hA.eigenvalues i + t) :
    (s • A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hd : (diagonal (fun i => s * hA.eigenvalues i + t)).PosSemidef :=
    PosSemidef.diagonal h
  have hdiag : diagonal (fun i => s * hA.eigenvalues i + t) =
      s • diagonal hA.eigenvalues + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [diagonal, hij]
  have hspec : conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal hA.eigenvalues) = A := by
    simpa using hA.spectral_theorem.symm
  have hmatrix : s • A + t • (1 : Matrix (Fin n) (Fin n) ℝ) =
      conjStarAlgAut ℝ _ hA.eigenvectorUnitary (diagonal (fun i => s * hA.eigenvalues i + t)) := by
    rw [hdiag, map_add, map_smul, map_smul, map_one, hspec]
  rw [hmatrix, conjStarAlgAut_apply]
  exact hd.mul_mul_conjTranspose_same _

lemma quadratic_le_of_eigenvalues_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (u : ℝ) (hu : ∀ i, hA.eigenvalues i ≤ u) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ u * (x ⬝ᵥ x) := by
  have hp := affine_posSemidef A hA (-1) u (by intro i; linarith [hu i])
  have h := hp.dotProduct_mulVec_nonneg x
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, neg_mul, one_mul] at h
  linarith

lemma le_quadratic_of_le_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (l : ℝ) (hl : ∀ i, l ≤ hA.eigenvalues i) (x : Fin n → ℝ) :
    l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hp := affine_posSemidef A hA 1 (-l) (by intro i; linarith [hl i])
  have h := hp.dotProduct_mulVec_nonneg x
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, neg_mul, one_mul] at h
  linarith

lemma rayleigh_difference_le_spread {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (x y : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y) ≤ spread A hA := by
  have hu := quadratic_le_of_eigenvalues_le A hA (sSup (Set.range hA.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩) x
  have hl := le_quadratic_of_le_eigenvalues A hA (sInf (Set.range hA.eigenvalues))
    (fun i => csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩) y
  rw [hx, mul_one] at hu
  rw [hy, mul_one] at hl
  exact sub_le_sub hu hl

lemma eigenvector_dot_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (i : Fin n) :
    (hA.eigenvectorBasis i : Fin n → ℝ) ⬝ᵥ (hA.eigenvectorBasis i : Fin n → ℝ) = 1 := by
  calc
    _ = inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    _ = 1 := by simp [hA.eigenvectorBasis.orthonormal.1 i]

lemma exists_extreme_unit_vectors {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    ∃ x y : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧
      spread A hA = x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y) := by
  have hne : (Set.range hA.eigenvalues).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := hne.csSup_mem (Set.finite_range hA.eigenvalues)
  obtain ⟨j, hj⟩ := hne.csInf_mem (Set.finite_range hA.eigenvalues)
  refine ⟨_, _, eigenvector_dot_self A hA i, eigenvector_dot_self A hA j, ?_⟩
  rw [hA.mulVec_eigenvectorBasis, hA.mulVec_eigenvectorBasis, dotProduct_smul,
    dotProduct_smul, eigenvector_dot_self A hA i, eigenvector_dot_self A hA j]
  simp only [smul_eq_mul, mul_one]
  exact congrArg₂ (· - ·) hi.symm hj.symm

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ThreeSpectrum

/-! Three-dimensional coordinate-plane interlacing proved from two eigenvectors. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma combination_norm {n : ℕ} (x y : Fin n → ℝ) (hx : x ⬝ᵥ x = 1)
    (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) (r s : ℝ) :
    (r • x + s • y) ⬝ᵥ (r • x + s • y) = r ^ 2 + s ^ 2 := by
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hx, hy, hxy, hyx]
  ring

lemma combination_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) (u v r s : ℝ)
    (hAx : A *ᵥ x = u • x) (hAy : A *ᵥ y = v • y) :
    (r • x + s • y) ⬝ᵥ (A *ᵥ (r • x + s • y)) = u * r ^ 2 + v * s ^ 2 := by
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  simp only [mulVec_add, mulVec_smul, hAx, hAy, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy, hxy, hyx]
  ring

lemma two_weights_kill_coordinate {n : ℕ} (x y : Fin n → ℝ) (q : Fin n) :
    ∃ r s : ℝ, 0 < r ^ 2 + s ^ 2 ∧ r * x q + s * y q = 0 := by
  by_cases hx : x q = 0
  · exact ⟨1, 0, by norm_num, by simp [hx]⟩
  · refine ⟨y q, -x q, ?_, ?_⟩
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (y q)]
    · ring

lemma middle_le_of_plane_upper (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (q : Fin 3) (t : ℝ)
    (hplane : ∀ v : Fin 3 → ℝ, v q = 0 → v ⬝ᵥ (A *ᵥ v) ≤ t * (v ⬝ᵥ v)) :
    sortedValue3 hA 1 ≤ t := by
  let x := sortedVector3 hA 0
  let y := sortedVector3 hA 1
  have hx := sortedVector3_unit hA 0
  have hy := sortedVector3_unit hA 1
  have hxy := sortedVector3_orthogonal hA 0 1 (by decide)
  obtain ⟨r, s, hpos, hkill⟩ := two_weights_kill_coordinate x y q
  have hcoord : (r • x + s • y) q = 0 := hkill
  have hbound := hplane (r • x + s • y) hcoord
  rw [combination_norm x y hx hy hxy] at hbound
  rw [combination_quadratic A x y hx hy hxy _ _ r s
    (sortedVector3_eigen hA 0) (sortedVector3_eigen hA 1)] at hbound
  have horder := sortedValue3_antitone hA (by decide : (0 : Fin 3) ≤ 1)
  have hgap := mul_nonneg (sub_nonneg.mpr horder) (sq_nonneg r)
  by_contra h
  have hstrict := mul_pos (sub_pos.mpr (lt_of_not_ge h)) hpos
  nlinarith

lemma middle_ge_of_plane_lower (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (q : Fin 3) (t : ℝ)
    (hplane : ∀ v : Fin 3 → ℝ, v q = 0 → t * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    t ≤ sortedValue3 hA 1 := by
  let x := sortedVector3 hA 1
  let y := sortedVector3 hA 2
  have hx := sortedVector3_unit hA 1
  have hy := sortedVector3_unit hA 2
  have hxy := sortedVector3_orthogonal hA 1 2 (by decide)
  obtain ⟨r, s, hpos, hkill⟩ := two_weights_kill_coordinate x y q
  have hcoord : (r • x + s • y) q = 0 := hkill
  have hbound := hplane (r • x + s • y) hcoord
  rw [combination_norm x y hx hy hxy] at hbound
  rw [combination_quadratic A x y hx hy hxy _ _ r s
    (sortedVector3_eigen hA 1) (sortedVector3_eigen hA 2)] at hbound
  have horder := sortedValue3_antitone hA (by decide : (1 : Fin 3) ≤ 2)
  have hgap := mul_nonneg (sub_nonneg.mpr horder) (sq_nonneg s)
  by_contra h
  have hstrict := mul_pos (sub_pos.mpr (lt_of_not_ge h)) hpos
  nlinarith

lemma orthonormal_eigenvectors_not_determined {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (q : Fin n)
    (hdet : ∀ v : Fin n → ℝ, A *ᵥ v = r • v → v q = 0 → v = 0)
    (x y : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (hAx : A *ᵥ x = r • x) (hAy : A *ᵥ y = r • y) : False := by
  let z := y q • x - x q • y
  have hz : A *ᵥ z = r • z := by
    simp only [z, mulVec_sub, mulVec_smul, hAx, hAy, smul_sub]
    module
  have hzq : z q = 0 := by simp [z, mul_comm]
  have hz0 := hdet z hz hzq
  have hyz : y ⬝ᵥ z = 0 := by rw [hz0, dotProduct_zero]
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hy, hyx,
    mul_one, mul_zero, zero_sub] at hyz
  have hx0 := hdet x hAx (neg_eq_zero.mp hyz)
  rw [hx0, zero_dotProduct] at hx
  norm_num at hx

end NLA.SP08.Proof

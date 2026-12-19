/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RayleighEquality

/-! A single symmetric entry change, with the diagonal counted once. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Change `(i,j)` and its symmetric mate by `t`, with a single change when `i=j`. -/
def entryBump {n : ℕ} (i j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun p q => if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then t else 0

lemma entryBump_isHermitian {n : ℕ} (i j : Fin n) (t : ℝ) :
    (entryBump i j t).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro p q
  change (if (q = i ∧ p = j) ∨ (q = j ∧ p = i) then t else 0) = _
  simp only [entryBump, and_comm, or_comm]

lemma entryBump_mulVec {n : ℕ} (i j : Fin n) (t : ℝ) (v : Fin n → ℝ) (p : Fin n) :
    (entryBump i j t *ᵥ v) p =
      if p = i then t * v j else if p = j then t * v i else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    by_cases hp : p = i
    · subst p
      simp [entryBump, Matrix.mulVec, dotProduct, ite_mul]
    · simp [entryBump, Matrix.mulVec, dotProduct, hp]
  · by_cases hpi : p = i
    · subst p
      simp [entryBump, Matrix.mulVec, dotProduct, hij, ite_mul]
    · by_cases hpj : p = j
      · subst p
        simp [entryBump, Matrix.mulVec, dotProduct, Ne.symm hij, ite_mul]
      · simp [entryBump, Matrix.mulVec, dotProduct, hpi, hpj]

lemma entryBump_eigenvector_determined {n : ℕ} (i j : Fin n) (t r : ℝ)
    (ht : t ≠ 0) (hr : r ≠ 0) (v : Fin n → ℝ)
    (hv : entryBump i j t *ᵥ v = r • v) (hvi : v i = 0) : v = 0 := by
  have hi := congrFun hv i
  rw [entryBump_mulVec] at hi
  simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, hvi, mul_zero] at hi
  have hvj : v j = 0 := (mul_eq_zero.mp hi).resolve_left ht
  funext p
  have hp := congrFun hv p
  rw [entryBump_mulVec] at hp
  simp only [hvi, hvj, mul_zero, ite_self, Pi.smul_apply, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left hr

lemma entryBump_common_eigenvalue_zero {n : ℕ} (i j : Fin n) (t r : ℝ) (ht : t ≠ 0)
    (x y : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0)
    (hDx : entryBump i j t *ᵥ x = r • x) (hDy : entryBump i j t *ᵥ y = r • y) :
    r = 0 := by
  by_contra hr
  let z := y i • x - x i • y
  have hz : entryBump i j t *ᵥ z = r • z := by
    simp only [z, mulVec_sub, mulVec_smul, hDx, hDy, smul_sub]
    module
  have hzi : z i = 0 := by simp [z, mul_comm]
  have hz0 := entryBump_eigenvector_determined i j t r ht hr z hz hzi
  have hxz : x ⬝ᵥ z = 0 := by rw [hz0, dotProduct_zero]
  have hyz : y ⬝ᵥ z = 0 := by rw [hz0, dotProduct_zero]
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hxy
  simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hx, hy, hxy, hyx,
    mul_one, mul_zero, zero_sub] at hxz hyz
  have hxi : x i = 0 := neg_eq_zero.mp hyz
  have hx0 := entryBump_eigenvector_determined i j t r ht hr x hDx hxi
  rw [hx0, zero_dotProduct] at hx
  norm_num at hx

lemma entryBump_kernel_coordinates {n : ℕ} (i j : Fin n) (t : ℝ) (ht : t ≠ 0)
    (v : Fin n → ℝ) (hv : entryBump i j t *ᵥ v = 0) : v i = 0 ∧ v j = 0 := by
  have hi := congrFun hv i
  have hj := congrFun hv j
  rw [entryBump_mulVec] at hi hj
  simp only [↓reduceIte, Pi.zero_apply] at hi
  have hvj : v j = 0 := (mul_eq_zero.mp hi).resolve_left ht
  refine ⟨?_, hvj⟩
  by_cases hij : j = i
  · simpa [hij] using hvj
  · simp only [hij, ↓reduceIte, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left ht

lemma entryBump_apply {n : ℕ} (i j p q : Fin n) (t : ℝ) :
    entryBump i j t p q =
      if p = i then (if q = j then t else 0)
      else if p = j then (if q = i then t else 0) else 0 := by
  by_cases hpi : p = i
  · subst p
    by_cases hij : i = j
    · subst j
      simp [entryBump]
    · simp [entryBump, hij]
  · by_cases hpj : p = j
    · subst p
      simp [entryBump, hpi]
    · simp [entryBump, hpi, hpj]

lemma linearScore_entryBump {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (t : ℝ) :
    linearScore E (entryBump i j t) =
      if i = j then E i j * t else (E i j + E j i) * t := by
  classical
  have hrow (p : Fin n) : (∑ q, E p q * entryBump i j t p q) =
      if p = i then E i j * t else if p = j then E j i * t else 0 := by
    by_cases hpi : p = i
    · subst p
      simp [entryBump_apply, mul_ite]
    · by_cases hpj : p = j
      · subst p
        simp [entryBump_apply, hpi, mul_ite]
      · simp [entryBump_apply, hpi, hpj]
  unfold linearScore
  simp_rw [hrow]
  by_cases hij : i = j
  · subst j
    have hdup (p : Fin n) : (if p = i then E i i * t else if p = i then E i i * t else 0) =
        (if p = i then E i i * t else 0) := by split_ifs <;> rfl
    simp_rw [hdup]
    simp
  · have hsplit (p : Fin n) :
        (if p = i then E i j * t else if p = j then E j i * t else 0) =
        (if p = i then E i j * t else 0) + (if p = j then E j i * t else 0) := by
      by_cases hpi : p = i <;> by_cases hpj : p = j <;> simp_all
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [hij]
    ring

lemma linearScore_add {n : ℕ} (E A D : Matrix (Fin n) (Fin n) ℝ) :
    linearScore E (A + D) = linearScore E A + linearScore E D := by
  simp [linearScore, mul_add, Finset.sum_add_distrib]

lemma rayleighCoefficient_symm {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    rayleighCoefficient x y i j = rayleighCoefficient x y j i := by
  dsimp [rayleighCoefficient]
  ring

lemma rayleighScore_entryBump {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    linearScore (rayleighCoefficient x y) (entryBump i j t) =
      (if i = j then 1 else 2) * rayleighCoefficient x y i j * t := by
  rw [linearScore_entryBump]
  rw [rayleighCoefficient_symm x y j i]
  split_ifs <;> ring

lemma entryBump_in_interval {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hbox : EntriesInInterval a A) (i j : Fin n)
    (b : ℝ) (hb : a ≤ b ∧ b ≤ 1) :
    EntriesInInterval a (A + entryBump i j (b - A i j)) := by
  have hsym : A j i = A i j := by
    have h := congrFun (congrFun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  intro p q
  by_cases hpq : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
  · have hval : (A + entryBump i j (b - A i j)) p q = b := by
      simp only [Matrix.add_apply, entryBump, ite_eq_left hpq]
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · ring
      · rw [hsym]
        ring
    rw [hval]
    exact hb
  · simpa [Matrix.add_apply, entryBump, hpq] using hbox p q

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneInterlacing

/-! Ordered eigenvalue comparisons for principal compressions, including repeated roots. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

noncomputable def coordinateLift {m n : ℕ} (f : Fin m ↪ Fin n) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := ∑ j, x j • Pi.single (f j) 1
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

lemma coordinateLift_dot {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : coordinateLift f x ⬝ᵥ y = ∑ j, x j * y (f j) := by
  change (∑ j, x j • Pi.single (f j) 1) ⬝ᵥ y = _
  simp only [sum_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]

lemma coordinateLift_apply {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin m → ℝ) (j : Fin m) :
    coordinateLift f x (f j) = x j := by
  change (∑ i, x i • Pi.single (f i) 1) (f j) = _
  simp [Finset.sum_apply, Pi.single_apply, f.injective.eq_iff]

lemma coordinateLift_inner {m n : ℕ} (f : Fin m ↪ Fin n) (x y : Fin m → ℝ) :
    coordinateLift f x ⬝ᵥ coordinateLift f y = x ⬝ᵥ y := by
  rw [coordinateLift_dot]
  simp only [coordinateLift_apply, dotProduct]

lemma coordinateLift_quadratic {m n : ℕ} (f : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) :
    coordinateLift f x ⬝ᵥ (A *ᵥ coordinateLift f x) = x ⬝ᵥ (A.submatrix f f *ᵥ x) := by
  rw [coordinateLift_dot]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change (fun j => A (f i) j) ⬝ᵥ coordinateLift f x = _
  rw [dotProduct_comm, coordinateLift_dot]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma principal_compression_ordered_le {m n : ℕ} (f : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hB : (A.submatrix f f).IsHermitian) (i : Fin m) :
    orderedValue hB i ≤ orderedValue hA ⟨i.val, lt_of_lt_of_le i.isLt
      (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective)⟩ := by
  have hmn : m ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hk : i.val + 1 ≤ m := by omega
  have hl : i.val ≤ n := by omega
  let e := spectralPrefix hB hk
  let E := fun j => coordinateLift f (e j)
  let F := spectralPrefix hA hl
  obtain ⟨c, hc, hkill⟩ := family_constraint_coefficients E F (by omega : i.val < i.val + 1)
  let y := familyCombination e c
  let x := coordinateLift f y
  have hcombo : x = familyCombination E c := by
    change coordinateLift f (∑ j, c j • e j) = ∑ j, c j • coordinateLift f (e j)
    simp only [map_sum, map_smul]
  have he : ∀ j k, e j ⬝ᵥ e k = if j = k then 1 else 0 := spectralPrefix_dot hB hk
  have hx : 0 < x ⬝ᵥ x := by
    rw [coordinateLift_inner, family_combination_dot e he]
    simpa only [sq] using sum_sq_pos_of_ne_zero c hc
  have hlow := family_quadratic_lower (A.submatrix f f) e he
    (fun j => orderedValue hB (Fin.castLE hk j))
    (fun j => orderedVector_eigen hB (Fin.castLE hk j)) (orderedValue hB i)
    (fun j => orderedValue_antitone hB (by change j.val ≤ i.val; omega)) c
  have hu : x ⬝ᵥ (A *ᵥ x) ≤
      orderedValue hA ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ * (x ⬝ᵥ x) := by
    apply orthogonal_prefix_quadratic_upper hA _ x
    intro j hj
    let q : Fin i.val := ⟨j.val, hj⟩
    have heq : Fin.castLE hl q = j := Fin.ext rfl
    have h := hkill q
    rw [← hcombo] at h
    simpa only [F, spectralPrefix, heq] using h
  rw [coordinateLift_quadratic, coordinateLift_inner] at hu
  change 0 < coordinateLift f y ⬝ᵥ coordinateLift f y at hx
  rw [coordinateLift_inner] at hx
  exact (mul_le_mul_iff_of_pos_right hx).mp (hlow.trans hu)

end NLA.SP08.Proof

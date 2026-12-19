/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalCompression
public import Proof.SpectralScaling

/-! Finite orthonormal test spaces, positive scaling, and bottom compression. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma orderedValue_ge_of_family {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (i : Fin n) (e : Fin (i.val + 1) → Fin n → ℝ)
    (he : ∀ j k, e j ⬝ᵥ e k = if j = k then 1 else 0) (r : ℝ)
    (hquad : ∀ c, r * (familyCombination e c ⬝ᵥ familyCombination e c) ≤
      familyCombination e c ⬝ᵥ (A *ᵥ familyCombination e c)) : r ≤ orderedValue hA i := by
  have hl : i.val ≤ n := by omega
  let f := spectralPrefix hA hl
  obtain ⟨c, hc, hkill⟩ := family_constraint_coefficients e f (by omega : i.val < i.val + 1)
  let x := familyCombination e c
  have hx : 0 < x ⬝ᵥ x := by
    rw [family_combination_dot e he]
    simpa only [sq] using sum_sq_pos_of_ne_zero c hc
  have hu : x ⬝ᵥ (A *ᵥ x) ≤ orderedValue hA i * (x ⬝ᵥ x) := by
    apply orthogonal_prefix_quadratic_upper hA i x
    intro j hj
    let q : Fin i.val := ⟨j.val, hj⟩
    have heq : Fin.castLE hl q = j := Fin.ext rfl
    simpa only [f, spectralPrefix, heq] using hkill q
  exact (mul_le_mul_iff_of_pos_right hx).mp ((hquad c).trans hu)

lemma orderedValue_smul_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) (hB : (c • A).IsHermitian) (i : Fin n) :
    c * orderedValue hA i ≤ orderedValue hB i := by
  have hk : i.val + 1 ≤ n := by omega
  let e := spectralPrefix hA hk
  apply orderedValue_ge_of_family (c • A) hB i e (spectralPrefix_dot hA hk)
  intro v
  have h := family_quadratic_lower A e (spectralPrefix_dot hA hk)
    (fun j => orderedValue hA (Fin.castLE hk j))
    (fun j => orderedVector_eigen hA (Fin.castLE hk j)) (orderedValue hA i)
    (fun j => orderedValue_antitone hA (by change j.val ≤ i.val; omega)) v
  have hm := mul_le_mul_of_nonneg_left h hc
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simpa only [smul_eq_mul, mul_assoc] using hm

lemma orderedValue_smul_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (c : ℝ) (hc : 0 < c) (hB : (c • A).IsHermitian) (i : Fin n) :
    orderedValue hB i = c * orderedValue hA i := by
  have hlo := orderedValue_smul_lower A hA c hc.le hB i
  have heq : (1 / c) • (c • A) = A := by rw [smul_smul, one_div_mul_cancel hc.ne', one_smul]
  have hC : ((1 / c) • (c • A)).IsHermitian := heq.symm ▸ hA
  have hhi := orderedValue_smul_lower (c • A) hB (1 / c) (by positivity) hC i
  have hval : orderedValue hC i = orderedValue hA i := by congr 1
  rw [hval] at hhi
  have hm := mul_le_mul_of_nonneg_left hhi hc.le
  have hid : c * (1 / c * orderedValue hB i) = orderedValue hB i := by field_simp
  rw [hid] at hm
  exact le_antisymm hm hlo

lemma principal_compression_bottom {m n : ℕ} (f : Fin (m + 1) ↪ Fin (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.IsHermitian)
    (hB : (A.submatrix f f).IsHermitian) :
    orderedValue hA (Fin.last n) ≤ orderedValue hB (Fin.last m) := by
  let y := orderedVector hB (Fin.last m)
  let x := coordinateLift f y
  have hx : x ⬝ᵥ x = 1 := by rw [coordinateLift_inner]; exact orderedVector_unit hB _
  have hquad : x ⬝ᵥ (A *ᵥ x) = orderedValue hB (Fin.last m) := by
    rw [coordinateLift_quadratic, orderedVector_eigen, dotProduct_smul, orderedVector_unit]
    simp only [smul_eq_mul, mul_one]
  have h := le_quadratic_of_le_eigenvalues A hA (sInf (Set.range hA.eigenvalues))
    (fun j => csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self j)) x
  rw [(ordered_extrema A hA).2, hx, mul_one, hquad] at h
  exact h

end NLA.SP08.Proof

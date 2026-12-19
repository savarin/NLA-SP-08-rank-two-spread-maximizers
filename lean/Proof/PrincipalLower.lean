/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalCompression

/-! The lower half of principal-compression interlacing. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

noncomputable def spectralSuffix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (l : ℕ) (hl : l ≤ n) (i : Fin (n - l)) : Fin n → ℝ :=
  orderedVector hA ⟨l + i.val, by omega⟩

lemma spectralSuffix_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (l : ℕ) (hl : l ≤ n) (i j : Fin (n - l)) :
    spectralSuffix hA l hl i ⬝ᵥ spectralSuffix hA l hl j = if i = j then 1 else 0 := by
  have hiff : (⟨l + i.val, by omega⟩ : Fin n) = ⟨l + j.val, by omega⟩ ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      have hh := congrArg (fun q : Fin n => q.val) h
      change l + i.val = l + j.val at hh
      omega
    · intro h
      subst j
      rfl
  simp only [spectralSuffix, orderedVector_dot, hiff]

lemma family_quadratic_upper {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k → Fin n → ℝ) (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (lambda : Fin k → ℝ) (hAe : ∀ i, A *ᵥ e i = lambda i • e i)
    (r : ℝ) (hr : ∀ i, lambda i ≤ r) (c : Fin k → ℝ) :
    familyCombination e c ⬝ᵥ (A *ᵥ familyCombination e c) ≤
      r * (familyCombination e c ⬝ᵥ familyCombination e c) := by
  rw [family_combination_quadratic A e he lambda c hAe, family_combination_dot e he,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (c i))
  nlinarith

lemma orthogonal_suffix_quadratic_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, j < i → orderedVector hA i ⬝ᵥ x = 0) :
    orderedValue hA j * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [ordered_norm hA x, ordered_quadratic hA x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hji : j < i
  · rw [hx i hji]
    norm_num
  · exact mul_le_mul_of_nonneg_right
      (orderedValue_antitone hA (le_of_not_gt hji)) (sq_nonneg _)

lemma principal_compression_ordered_lower {m n : ℕ} (f : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hB : (A.submatrix f f).IsHermitian) (i : Fin m) :
    orderedValue hA ⟨n - m + i.val, by
      have hmn : m ≤ n := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
      omega⟩ ≤ orderedValue hB i := by
  have hmn : m ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  let j : Fin n := ⟨n - m + i.val, by omega⟩
  have hi : i.val ≤ m := by omega
  have hj : j.val + 1 ≤ n := by omega
  let e := spectralSuffix hB i.val hi
  let E := fun r => coordinateLift f (e r)
  let F := spectralSuffix hA (j.val + 1) hj
  obtain ⟨c, hc, hkill⟩ := family_constraint_coefficients E F (by
    dsimp [j]
    omega : n - (j.val + 1) < m - i.val)
  let y := familyCombination e c
  let x := coordinateLift f y
  have hcombo : x = familyCombination E c := by
    change coordinateLift f (∑ r, c r • e r) = ∑ r, c r • coordinateLift f (e r)
    simp only [map_sum, map_smul]
  have he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0 := spectralSuffix_dot hB i.val hi
  have hx : 0 < y ⬝ᵥ y := by
    rw [family_combination_dot e he]
    simpa only [sq] using sum_sq_pos_of_ne_zero c hc
  have hu := family_quadratic_upper (A.submatrix f f) e he
    (fun r => orderedValue hB ⟨i.val + r.val, by omega⟩)
    (fun r => orderedVector_eigen hB ⟨i.val + r.val, by omega⟩) (orderedValue hB i)
    (fun r => orderedValue_antitone hB (by change i.val ≤ i.val + r.val; omega)) c
  have hlo : orderedValue hA j * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    apply orthogonal_suffix_quadratic_lower hA j x
    intro r hr
    let q : Fin (n - (j.val + 1)) := ⟨r.val - (j.val + 1), by omega⟩
    have heq : (⟨j.val + 1 + q.val, by omega⟩ : Fin n) = r := by
      apply Fin.ext
      dsimp [q]
      omega
    have h := hkill q
    rw [← hcombo] at h
    simpa only [F, spectralSuffix, heq] using h
  rw [coordinateLift_inner, coordinateLift_quadratic] at hlo
  exact (mul_le_mul_iff_of_pos_right hx).mp (hlo.trans hu)

end NLA.SP08.Proof

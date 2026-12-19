/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralCoordinates
public import Proof.FrobeniusBounds

/-! Weak ordered spectral interlacing for a real symmetric rank-one downdate (§3.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma orderedValue_mono_of_quadratic_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    ∀ i, orderedValue hA i ≤ orderedValue hB i := by
  intro i
  have hk : i.val + 1 ≤ n := by omega
  have hl : i.val ≤ n := by omega
  let e := spectralPrefix hA hk
  let f := spectralPrefix hB hl
  obtain ⟨c, hc, hkill⟩ := family_constraint_coefficients e f (by omega : i.val < i.val + 1)
  let x := familyCombination e c
  have he : ∀ j k, e j ⬝ᵥ e k = if j = k then 1 else 0 := spectralPrefix_dot hA hk
  have hx : 0 < x ⬝ᵥ x := by
    rw [family_combination_dot e he]
    simpa only [sq] using sum_sq_pos_of_ne_zero c hc
  have hlower := family_quadratic_lower A e he
    (fun j => orderedValue hA (Fin.castLE hk j))
    (fun j => orderedVector_eigen hA (Fin.castLE hk j)) (orderedValue hA i)
    (fun j => orderedValue_antitone hA (by change j.val ≤ i.val; omega)) c
  have hupper : x ⬝ᵥ (B *ᵥ x) ≤ orderedValue hB i * (x ⬝ᵥ x) := by
    apply orthogonal_prefix_quadratic_upper hB i x
    intro j hji
    let k : Fin i.val := ⟨j.val, hji⟩
    have heq : Fin.castLE hl k = j := Fin.ext rfl
    have h := hkill k
    simpa only [f, spectralPrefix, heq] using h
  exact (mul_le_mul_iff_of_pos_right hx).mp ((hlower.trans (hAB x)).trans hupper)

lemma rank_one_downdate_value_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hAB : B = A - t • vecMulVec w w) : ∀ i, orderedValue hB i ≤ orderedValue hA i := by
  apply orderedValue_mono_of_quadratic_le B A hB hA
  intro x
  rw [hAB, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    quadratic_outer]
  simp only [smul_eq_mul]
  have hnonneg := mul_nonneg ht (sq_nonneg (x ⬝ᵥ w))
  linarith

lemma rank_one_downdate_shift {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin n → ℝ) (t : ℝ)
    (hAB : B = A - t • vecMulVec w w) (i : Fin n) (hi : i.val + 1 < n) :
    orderedValue hA ⟨i.val + 1, hi⟩ ≤ orderedValue hB i := by
  have hk : i.val + 2 ≤ n := by omega
  have hl : i.val ≤ n := by omega
  let e := spectralPrefix hA hk
  let f : Fin (i.val + 1) → Fin n → ℝ := Fin.cons w (spectralPrefix hB hl)
  obtain ⟨c, hc, hkill⟩ := family_constraint_coefficients e f (by omega : i.val + 1 < i.val + 2)
  let x := familyCombination e c
  have he : ∀ j k, e j ⬝ᵥ e k = if j = k then 1 else 0 := spectralPrefix_dot hA hk
  have hx : 0 < x ⬝ᵥ x := by
    rw [family_combination_dot e he]
    simpa only [sq] using sum_sq_pos_of_ne_zero c hc
  have hlower := family_quadratic_lower A e he
    (fun j => orderedValue hA (Fin.castLE hk j))
    (fun j => orderedVector_eigen hA (Fin.castLE hk j)) (orderedValue hA ⟨i.val + 1, hi⟩)
    (fun j => orderedValue_antitone hA (by change j.val ≤ i.val + 1; omega)) c
  have hupper : x ⬝ᵥ (B *ᵥ x) ≤ orderedValue hB i * (x ⬝ᵥ x) := by
    apply orthogonal_prefix_quadratic_upper hB i x
    intro j hji
    let k : Fin i.val := ⟨j.val, hji⟩
    have heq : Fin.castLE hl k = j := Fin.ext rfl
    have h := hkill k.succ
    simpa only [f, Fin.cons_succ, spectralPrefix, heq] using h
  have hwx : w ⬝ᵥ x = 0 := by simpa only [f, Fin.cons_zero] using hkill 0
  have hxw : x ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans hwx
  have hquad : x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [hAB, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      quadratic_outer, hxw]
    norm_num
  rw [hquad] at hupper
  exact (mul_le_mul_iff_of_pos_right hx).mp (hlower.trans hupper)

lemma rank_one_downdate_interlacing {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hAB : B = A - t • vecMulVec w w) :
    (∀ i, orderedValue hB i ≤ orderedValue hA i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        orderedValue hA ⟨i.val + 1, hi⟩ ≤ orderedValue hB i := by
  exact ⟨rank_one_downdate_value_le A B hA hB w t ht hAB,
    rank_one_downdate_shift A B hA hB w t hAB⟩

end NLA.SP08.Proof

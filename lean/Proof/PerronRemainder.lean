/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ResolventBounds

/-! Exact resolvent differences and Perron remainder, review §§6.3–6.4.

Statements use the resolvent equation explicitly, so they apply at every regular value.
-/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma weightedPair_sub_left {n : ℕ} (w f g h : Fin n → ℝ) :
    weightedPair w (f - g) h = weightedPair w f h - weightedPair w g h := by
  simp only [weightedPair, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma weightedPair_sub_right {n : ℕ} (w f g h : Fin n → ℝ) :
    weightedPair w f (g - h) = weightedPair w f g - weightedPair w f h := by
  simp only [weightedPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma weightedPair_smul_left {n : ℕ} (w f g : Fin n → ℝ) (r : ℝ) :
    weightedPair w (r • f) g = r * weightedPair w f g := by
  simp only [weightedPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma weightedPair_smul_right {n : ℕ} (w f g : Fin n → ℝ) (r : ℝ) :
    weightedPair w f (r • g) = r * weightedPair w f g := by
  rw [weightedPair_comm w f, weightedPair_smul_left, weightedPair_comm w g]

lemma kernelAction_sub {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (f g : Fin n → ℝ) : kernelAction w D (f - g) = kernelAction w D f - kernelAction w D g := by
  funext i
  simp only [kernelAction, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma resolvent_difference_identity {n : ℕ} (w : Fin n → ℝ)
    (D E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian) (uD uE : Fin n → ℝ)
    (hD_eq : ∀ i, uD i - kernelAction w D uD i = 1)
    (hE_eq : ∀ i, uE i - kernelAction w E uE i = 1) :
    weightedPair w 1 uE - weightedPair w 1 uD =
      weightedPair w uE (kernelAction w (E - D) uD) := by
  have hact : kernelAction w (E - D) uD = kernelAction w E uD - kernelAction w D uD := by
    funext i
    simp only [kernelAction, Matrix.sub_apply, Pi.sub_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
  have hD' : kernelAction w D uD = uD - 1 := by
    funext i
    have h := hD_eq i
    change kernelAction w D uD i = uD i - 1
    linarith
  have hE' : kernelAction w E uE = uE - 1 := by
    funext i
    have h := hE_eq i
    change kernelAction w E uE i = uE i - 1
    linarith
  rw [hact, weightedPair_sub_right, weightedPair_action w E hE, hD', hE',
    weightedPair_sub_left, weightedPair_sub_right, weightedPair_comm w uE 1]
  ring

lemma resolvent_monotone {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian) (hDE : ∀ i j, D i j ≤ E i j)
    (uD uE : Fin n → ℝ) (huD : ∀ i, 0 ≤ uD i) (huE : ∀ i, 0 ≤ uE i)
    (hD_eq : ∀ i, uD i - kernelAction w D uD i = 1)
    (hE_eq : ∀ i, uE i - kernelAction w E uE i = 1) :
    weightedPair w 1 uD ≤ weightedPair w 1 uE := by
  have hid := resolvent_difference_identity w D E hE uD uE hD_eq hE_eq
  have hn : 0 ≤ weightedPair w uE (kernelAction w (E - D) uD) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (mul_nonneg (hw i) (huE i))
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hw j) (mul_nonneg (sub_nonneg.mpr (hDE i j)) (huD j))
  linarith

lemma perron_resolvent_remainder {n : ℕ} (w : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (q z : ℝ) (hz : 1 - z * q ≠ 0)
    (f g : Fin n → ℝ) (hf : kernelAction w D f = q • f)
    (hmean : weightedPair w 1 f = q)
    (heq : ∀ i, g i - z * kernelAction w D g i = 1) :
    weightedPair w 1 (kernelAction w D g) - q ^ 2 / (1 - z * q) =
      weightedPair w (kernelAction w D (1 - f)) g := by
  have heq' : g - z • kernelAction w D g = 1 := by
    funext i
    exact heq i
  have hprod : weightedPair w f (kernelAction w D g) = q * weightedPair w f g := by
    rw [weightedPair_action w D hD, hf, weightedPair_smul_left]
  have he := congrArg (weightedPair w f) heq'
  rw [weightedPair_sub_right, weightedPair_smul_right, hprod,
    weightedPair_comm w f 1, hmean] at he
  have hfg : weightedPair w f g = q / (1 - z * q) := by
    apply (eq_div_iff hz).mpr
    nlinarith [he]
  rw [kernelAction_sub, weightedPair_sub_left, hf, weightedPair_smul_left,
    ← weightedPair_action w D hD, hfg]
  ring

lemma resolvent_strict_monotone {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian) (hDE : ∀ i j, D i j ≤ E i j)
    (hstrict : ∃ i j, D i j < E i j) (uD uE : Fin n → ℝ)
    (huD : ∀ i, 1 ≤ uD i) (huE : ∀ i, 1 ≤ uE i)
    (hD_eq : ∀ i, uD i - kernelAction w D uD i = 1)
    (hE_eq : ∀ i, uE i - kernelAction w E uE i = 1) :
    weightedPair w 1 uD < weightedPair w 1 uE := by
  have hid := resolvent_difference_identity w D E hE uD uE hD_eq hE_eq
  have hrow (i : Fin n) : 0 ≤ kernelAction w (E - D) uD i := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hw j).le (mul_nonneg (sub_nonneg.mpr (hDE i j))
      (le_trans (by norm_num) (huD j)))
  obtain ⟨i, j, hij⟩ := hstrict
  have hrowpos : 0 < kernelAction w (E - D) uD i := by
    apply Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le
      (mul_nonneg (sub_nonneg.mpr (hDE i j)) (le_trans (by norm_num) (huD j))))
    exact ⟨j, Finset.mem_univ j, mul_pos (hw j)
      (mul_pos (sub_pos.mpr hij) (lt_of_lt_of_le (by norm_num) (huD j)))⟩
  have hn : 0 < weightedPair w uE (kernelAction w (E - D) uD) := by
    apply Finset.sum_pos' (fun k _ => mul_nonneg
      (mul_nonneg (hw k).le (le_trans (by norm_num) (huE k))) (hrow k))
    exact ⟨i, Finset.mem_univ i, mul_pos
      (mul_pos (hw i) (lt_of_lt_of_le (by norm_num) (huE i))) hrowpos⟩
  linarith

lemma weightedPair_bounds {n : ℕ} (w b g : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, 0 ≤ b i) (lo hi : ℝ) (hg : ∀ i, lo ≤ g i ∧ g i ≤ hi) :
    weightedPair w 1 b * lo ≤ weightedPair w b g ∧
      weightedPair w b g ≤ weightedPair w 1 b * hi := by
  simp only [weightedPair, Pi.one_apply, mul_one, Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hg i).1 (mul_nonneg (hw i) (hb i))
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hg i).2 (mul_nonneg (hw i) (hb i))

lemma perron_residual_mass {n : ℕ} (w : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (_hD : D.IsHermitian) (q : ℝ) (f : Fin n → ℝ)
    (hf : kernelAction w D f = q • f) (hmean : weightedPair w 1 f = q) :
    weightedPair w 1 (kernelAction w D (1 - f)) =
      weightedPair w 1 (kernelAction w D 1) - q ^ 2 := by
  rw [kernelAction_sub, weightedPair_sub_right, hf, weightedPair_smul_right, hmean]
  ring

lemma binary_kernel_frobenius {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hbinary : ∀ i j, D i j = 0 ∨ D i j = 1) :
    frobeniusSq (weightedArray w D) = weightedPair w 1 (kernelAction w D 1) := by
  rw [weightedArray_frobenius w hw]
  simp only [weightedPair, kernelAction, Pi.one_apply, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases hbinary i j with hij | hij <;> rw [hij] <;> ring

lemma perron_resolvent_remainder_bounds {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hnonneg : ∀ i j, 0 ≤ D i j)
    (q z lo hi : ℝ) (hz : 1 - z * q ≠ 0) (f g : Fin n → ℝ)
    (hf : kernelAction w D f = q • f) (hmean : weightedPair w 1 f = q)
    (hf1 : ∀ i, f i ≤ 1) (hg : ∀ i, lo ≤ g i ∧ g i ≤ hi)
    (heq : ∀ i, g i - z * kernelAction w D g i = 1) :
    (weightedPair w 1 (kernelAction w D 1) - q ^ 2) * lo ≤
      weightedPair w 1 (kernelAction w D g) - q ^ 2 / (1 - z * q) ∧
    weightedPair w 1 (kernelAction w D g) - q ^ 2 / (1 - z * q) ≤
      (weightedPair w 1 (kernelAction w D 1) - q ^ 2) * hi := by
  have hb : ∀ i, 0 ≤ kernelAction w D (1 - f) i := by
    intro i
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hw j) (mul_nonneg (hnonneg i j) (sub_nonneg.mpr (hf1 j)))
  rw [perron_resolvent_remainder w D hD q z hz f g hf hmean heq]
  have h := weightedPair_bounds w (kernelAction w D (1 - f)) g hw hb lo hi hg
  rwa [perron_residual_mass w D hD q f hf hmean] at h

lemma resolvent_pressure_identity {n : ℕ} (w : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (heq : ∀ i, u i - kernelAction w D u i = 1) :
    weightedPair w 1 (kernelAction w D u) = weightedPair w 1 u - ∑ i, w i := by
  have heq' : u - kernelAction w D u = 1 := by funext i; exact heq i
  have h := congrArg (weightedPair w 1) heq'
  rw [weightedPair_sub_right] at h
  have hmass : weightedPair w (1 : Fin n → ℝ) 1 = ∑ i, w i := by
    simp only [weightedPair, Pi.one_apply, mul_one]
  rw [hmass] at h
  linarith

lemma resolvent_pressure_positive {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ D i j) (hentry : ∃ i j, 0 < D i j)
    (u : Fin n → ℝ) (hu : ∀ i, 1 ≤ u i)
    (heq : ∀ i, u i - kernelAction w D u i = 1) :
    0 < weightedPair w 1 (kernelAction w D u) := by
  have hcomp := resolvent_strict_monotone w hw 0 D hD hnonneg hentry
    1 u (fun i => le_rfl) hu (by intro i; simp [kernelAction]) heq
  rw [resolvent_pressure_identity w D u heq]
  have hmass : weightedPair w (1 : Fin n → ℝ) 1 = ∑ i, w i := by
    simp only [weightedPair, Pi.one_apply, mul_one]
  rw [hmass] at hcomp
  exact sub_pos.mpr hcomp

lemma resolvent_pressure_zero_iff {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hnonneg : ∀ i j, 0 ≤ D i j)
    (u : Fin n → ℝ) (hu : ∀ i, 1 ≤ u i)
    (heq : ∀ i, u i - kernelAction w D u i = 1) :
    weightedPair w 1 (kernelAction w D u) = 0 ↔ ∀ i j, D i j = 0 := by
  constructor
  · intro hz i j
    by_contra hij
    have hp : 0 < D i j := lt_of_le_of_ne' (hnonneg i j) hij
    have hpos := resolvent_pressure_positive w hw D hD hnonneg ⟨i, j, hp⟩ u hu heq
    linarith
  · intro hz
    have hzero : D = 0 := Matrix.ext hz
    simp only [hzero, kernelAction, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      weightedPair]

end NLA.SP08.Proof

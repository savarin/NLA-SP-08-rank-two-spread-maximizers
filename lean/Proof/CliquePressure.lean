/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordEndpoints
public import Proof.PerronNormalization

/-! The clique pressure root and monotone resolvent cost used in §6.5. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma comparison_clique_pressure_root (C : ℝ) (hC : 4 ≤ C) :
    ∃ p : ℝ, 1 < p ∧ p ≤ 2 ∧ p ^ 2 / (p - 1) = C := by
  by_cases hEq : C = 4
  · exact ⟨2, by norm_num, le_rfl, by norm_num [hEq]⟩
  · have hC' : 4 < C := lt_of_le_of_ne hC (Ne.symm hEq)
    obtain ⟨q, hq0, hq1, hq⟩ := exists_zero_Ioo (by norm_num : (0 : ℝ) < 1)
      (fun q : ℝ => -((1 + q) ^ 2 - C * q)) (by fun_prop)
      (by norm_num) (by nlinarith)
    refine ⟨1 + q, by linarith, by linarith, ?_⟩
    apply (div_eq_iff (by linarith : 1 + q - 1 ≠ 0)).mpr
    nlinarith

lemma pressure_lower_branch_strict (x y : ℝ) (hx : 1 < x) (hxy : x < y) (hy : y ≤ 2) :
    y ^ 2 / (y - 1) < x ^ 2 / (x - 1) := by
  have hy1 : 1 < y := lt_trans hx hxy
  apply (div_lt_div_iff₀ (sub_pos.mpr hy1) (sub_pos.mpr hx)).mpr
  have hpositive : 0 < x + y - x * y := by
    have hm := mul_le_mul_of_nonpos_left hy (by linarith : 1 - x ≤ 0)
    nlinarith
  have hprod := mul_pos (sub_pos.mpr hxy) hpositive
  nlinarith

lemma pressure_root_le_perron_comparison (p p0 C : ℝ) (hp : 1 < p ∧ p ≤ 2)
    (hp0 : 1 < p0) (hpressure : p ^ 2 / (p - 1) = C)
    (hcomparison : p0 ^ 2 / (p0 - 1) ≤ C) : p ≤ p0 := by
  by_contra h
  have hstrict := pressure_lower_branch_strict p0 p hp0 (lt_of_not_ge h) hp.2
  rw [hpressure] at hstrict
  linarith

noncomputable def cliqueCost (eta p : ℝ) : ℝ := p ^ 2 / (1 + eta * p)

lemma clique_cost_mono (eta p q : ℝ) (heta : 0 ≤ eta) (hp : 0 ≤ p) (hpq : p ≤ q) :
    cliqueCost eta p ≤ cliqueCost eta q := by
  have hq : 0 ≤ q := le_trans hp hpq
  have hd1 : 0 < 1 + eta * p := by positivity
  have hd2 : 0 < 1 + eta * q := by positivity
  apply (div_le_div_iff₀ hd1 hd2).mpr
  have hprod := mul_nonneg (sub_nonneg.mpr hpq)
    (show 0 ≤ p + q + eta * p * q by positivity)
  nlinarith

lemma positive_pressure_mass_bound {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, D i j ≤ 1) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (heq : ∀ i, kernelAction w D t i = t i + 1) :
    1 < weightedPair w 1 t ∧ weightedPair w 1 t / (weightedPair w 1 t - 1) ≤ ∑ i, w i := by
  let B := weightedPair w 1 t
  have hcoord : ∀ i, t i + 1 ≤ B := by
    intro i
    rw [← heq i]
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right (hD i j) (ht j).le
    simpa only [Pi.one_apply, one_mul, mul_one] using mul_le_mul_of_nonneg_left h (hw j)
  have hB : 1 < B := lt_of_lt_of_le (by linarith [ht ⟨0, hn⟩]) (hcoord ⟨0, hn⟩)
  refine ⟨hB, ?_⟩
  apply (div_le_iff₀ (sub_pos.mpr hB)).mpr
  have hsum : B ≤ (∑ i, w i) * (B - 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (show t i ≤ B - 1 by linarith [hcoord i]) (hw i)
    simpa only [Pi.one_apply, mul_one] using h
  exact hsum

lemma positive_pressure_spectral_bound {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, D i j ≤ 1) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (heq : ∀ i, kernelAction w D t i = t i + 1) :
    weightedPair w 1 t / (weightedPair w 1 t - 1) ≤
      sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) := by
  let B := weightedPair w 1 t
  let p0 := B / (B - 1)
  let x := fun i => Real.sqrt (w i) * t i
  let hC := weightedArray_isHermitian w D hD
  have hB : 1 < B := (positive_pressure_mass_bound hn w (fun i => (hw i).le)
    D hentries t ht heq).1
  have hcoord : ∀ i, p0 * t i ≤ t i + 1 := by
    intro i
    have hbound : kernelAction w D t i ≤ B := by
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_right (hentries i j) (ht j).le
      simpa only [Pi.one_apply, one_mul, mul_one] using mul_le_mul_of_nonneg_left h (hw j).le
    rw [heq] at hbound
    change B / (B - 1) * t i ≤ t i + 1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sub_pos.mpr hB)).mpr
    nlinarith
  have hnorm : x ⬝ᵥ x = ∑ i, w i * t i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [x]
    nlinarith [Real.sq_sqrt (hw i).le]
  have hxpos : 0 < x ⬝ᵥ x := by
    rw [hnorm]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
      ⟨⟨0, hn⟩, Finset.mem_univ _, mul_pos (hw _) (sq_pos_of_pos (ht _))⟩
  have hquad : x ⬝ᵥ (weightedArray w D *ᵥ x) = ∑ i, w i * t i * (t i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [weightedArray_mulVec_kernel w (fun i => (hw i).le) D t i, heq i]
    dsimp [x]
    calc
      _ = Real.sqrt (w i) ^ 2 * t i * (t i + 1) := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i).le]
  have hlower : p0 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weightedArray w D *ᵥ x) := by
    rw [hnorm, hquad, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hm := mul_le_mul_of_nonneg_left (hcoord i) (mul_nonneg (hw i).le (ht i).le)
    nlinarith
  have hupper := quadratic_le_of_eigenvalues_le (weightedArray w D) hC
    (sSup (Set.range hC.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) x
  exact (mul_le_mul_iff_of_pos_right hxpos).mp (hlower.trans hupper)

lemma replacement_clique_cost_lower {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (eta p : ℝ) (heta : 0 ≤ eta) (hp : 0 ≤ p)
    (hpq : p ≤ sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues))
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i)
    (heq : ∀ i, g i + eta * kernelAction w D g i = 1) :
    cliqueCost eta p ≤ weightedPair w 1 (kernelAction w D g) := by
  let q := sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues)
  have hq : 0 ≤ q := le_trans hp hpq
  obtain ⟨f, hf, hfeigen, hfmean⟩ := weighted_perron_normalization hn w hw D hD hentries
  have hz : 1 - -eta * q ≠ 0 := by
    have hpos : 0 < 1 + eta * q := by positivity
    nlinarith
  have heq' : ∀ i, g i - -eta * kernelAction w D g i = 1 := by
    intro i
    nlinarith [heq i]
  have hrem := perron_resolvent_remainder w D hD q (-eta) hz f g hfeigen hfmean heq'
  have hnonneg : 0 ≤ weightedPair w (kernelAction w D (1 - f)) g := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg _ (hg i)
    apply mul_nonneg (hw i).le
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hw j).le (mul_nonneg (hentries i j).1 (sub_nonneg.mpr (hf j).2))
  have hcost : cliqueCost eta q ≤ weightedPair w 1 (kernelAction w D g) := by
    dsimp [cliqueCost]
    have hid : 1 - -eta * q = 1 + eta * q := by ring
    rw [hid] at hrem
    linarith
  exact (clique_cost_mono eta p q heta hp hpq).trans hcost

end NLA.SP08.Proof

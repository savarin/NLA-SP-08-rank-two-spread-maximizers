/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeNecessary
public import Proof.StrongInterlacing

/-! Exact positivity certificates for the final negative inequalities (§§5.3–5.4). -/

@[expose] public section

namespace NLA.SP08.Proof

noncomputable def noncliqueA (u d delta : ℝ) : ℝ :=
  2 * (4 / 9 : ℝ) * (1 - (d + 2 * delta) * u) +
    (4 / 9 : ℝ) * u ^ 2 * (d ^ 2 + 2 * d * delta)

noncomputable def negativeCostE (g u : ℝ) : ℝ :=
  (2 - g) / 4 - (2 + g) * (1 + g) / 8 + 2 * g * (4 / 9 : ℝ) +
    u ^ 2 * ((4 / 9 : ℝ) * ((2 - g) / 4 - (2 + g) / 8) - 4 * g * (4 / 9 : ℝ) ^ 2)

noncomputable def nonnegativeCostE (g u d delta : ℝ) : ℝ :=
  (1 - g) / 2 + g * (3 / 8 + d / 2 + d ^ 2 / 2 + (delta - d) ^ 2 +
    noncliqueA u d delta) + (4 / 9 : ℝ) * u ^ 2 * ((2 - g) / 4 - (2 + g) / 8) -
      (2 + g) * (1 + g - g * d * u) / 8

lemma negative_cost_positive (g u : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hu : 0 ≤ u ∧ u ≤ 5 / 8) :
    0 < negativeCostE g u := by
  let E0 : ℝ := 1 / 4 + (4 / 9 : ℝ) * u ^ 2 / 4
  let E1 : ℝ := 7 / 18 - (137 / 162 : ℝ) * u ^ 2
  have h0 : 1 / 32 ≤ E0 := by dsimp [E0]; nlinarith [sq_nonneg u]
  have h1 : 1 / 32 ≤ E1 := by dsimp [E1]; nlinarith [mul_nonneg hu.1 (by linarith : 0 ≤ 5 / 8 - u)]
  have hid : negativeCostE g u = (1 - g) * E0 + g * E1 + g * (1 - g) / 8 := by
    dsimp [negativeCostE, E0, E1]
    ring
  rw [hid]
  have hleft := mul_nonneg (by linarith : 0 ≤ 1 - g) (sub_nonneg.mpr h0)
  have hright := mul_nonneg hg.1 (sub_nonneg.mpr h1)
  nlinarith [mul_nonneg hg.1 (by linarith : 0 ≤ 1 - g)]

lemma nonnegative_cost_endpoint (d delta : ℝ) : 0 < nonnegativeCostE 1 (5 / 8) d delta := by
  have hq : 0 < 20543 * d ^ 2 - 15332 * d + 3806 := by
    nlinarith [sq_nonneg (41086 * d - 15332)]
  have hid : nonnegativeCostE 1 (5 / 8) d delta =
      (delta - (119 * d + 80) / 144) ^ 2 +
        (20543 * d ^ 2 - 15332 * d + 3806) / 20736 := by
    dsimp [nonnegativeCostE, noncliqueA]
    ring
  rw [hid]
  nlinarith [sq_nonneg (delta - (119 * d + 80) / 144)]

lemma nonnegative_cost_one (u d delta : ℝ) (hu : 0 ≤ u ∧ u ≤ 5 / 8)
    (hd : 0 ≤ d ∧ d ≤ 1 / 2) (hdelta : 0 ≤ delta) : 0 < nonnegativeCostE 1 u d delta := by
  have hdu : d * u ≤ 5 / 16 := by nlinarith [mul_nonneg hd.1 (by linarith : 0 ≤ 5 / 8 - u)]
  let Q : ℝ := (d * (74 - 64 * d * u - 40 * d) +
    delta * (256 - 128 * d * u - 80 * d) + 8 * u + 5) / 144
  have hQ : 0 ≤ Q := by
    have h1 := mul_nonneg hd.1 (by linarith : 0 ≤ 74 - 64 * d * u - 40 * d)
    have h2 := mul_nonneg hdelta (by linarith : 0 ≤ 256 - 128 * d * u - 80 * d)
    dsimp [Q]
    linarith
  have hid : nonnegativeCostE 1 u d delta = nonnegativeCostE 1 (5 / 8) d delta +
      (5 / 8 - u) * Q := by
    dsimp [nonnegativeCostE, noncliqueA, Q]
    ring
  rw [hid]
  have h := mul_nonneg (by linarith : 0 ≤ 5 / 8 - u) hQ
  linarith [nonnegative_cost_endpoint d delta]

lemma nonnegative_cost_positive (g u d delta : ℝ) (hg : 0 ≤ g ∧ g ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 5 / 8) (hd : 0 ≤ d ∧ d ≤ 1 / 2) (hdelta : 0 ≤ delta) :
    0 < nonnegativeCostE g u d delta := by
  have hdu : 0 ≤ 1 - d * u := by
    nlinarith [mul_nonneg hd.1 (by linarith : 0 ≤ 5 / 8 - u)]
  have h1 := nonnegative_cost_one u d delta hu hd hdelta
  have h0 : 0 < nonnegativeCostE 0 u d delta := by
    dsimp [nonnegativeCostE, noncliqueA]
    nlinarith [sq_nonneg u]
  have hid : nonnegativeCostE g u d delta =
      (1 - g) * nonnegativeCostE 0 u d delta + g * nonnegativeCostE 1 u d delta +
        g * (1 - g) * (1 - d * u) / 8 := by
    dsimp [nonnegativeCostE, noncliqueA]
    ring
  rw [hid]
  have hcurv := mul_nonneg (mul_nonneg hg.1 (by linarith : 0 ≤ 1 - g)) hdu
  by_cases hz : g = 0
  · simpa only [hz, sub_zero, zero_mul, mul_zero, one_mul, zero_div, add_zero] using h0
  · have hgpos : 0 < g := lt_of_le_of_ne hg.1 (Ne.symm hz)
    have hleft := mul_nonneg (by linarith : 0 ≤ 1 - g) h0.le
    have hright := mul_pos hgpos h1
    linarith

lemma negative_d_scalar_exclusion (g u d delta rho tau W : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hu : 0 ≤ u ∧ u ≤ 5 / 8) (hd : d < 0)
    (hdelta : 0 ≤ delta ∧ delta ≤ 9 / 10) (hrho : 0 ≤ rho) (htau : 1 / 4 ≤ tau)
    (hW : g * noncliqueA u d delta + (4 / 9 : ℝ) * u ^ 2 *
      ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W)
    (hnecessary : (2 - g) * tau + g * (rho + delta ^ 2 + d ^ 2 + 2 * W) ≤
      (2 + g) * (1 + g - g * d * u) / 8) : False := by
  have hdu : delta * u ≤ 9 / 16 := by
    have h := mul_le_mul hdelta.2 hu.2 hu.1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
    norm_num at h
    exact h
  have hbracket : -2 * (4 / 9 : ℝ) + 2 * (4 / 9 : ℝ) * delta * u + (2 + g) / 8 ≤ 0 := by
    linarith
  have hdterm := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hd.le hu.1) hbracket
  have ht := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 - g)
  have hn := mul_nonneg hg.1.le hrho
  have hdsq := mul_nonneg hg.1.le (sq_nonneg d)
  have hdt := mul_nonneg hg.1.le hdterm
  have hs := mul_nonneg hg.1.le (sq_nonneg (delta - 2 * (4 / 9 : ℝ) * u))
  have hE := negative_cost_positive g u ⟨hg.1.le, hg.2⟩ hu
  dsimp [negativeCostE] at hE
  dsimp [noncliqueA] at hW
  nlinarith

lemma nonnegative_d_scalar_exclusion (g u d delta rho tau W : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hu : 0 ≤ u ∧ u ≤ 5 / 8)
    (hd : 0 ≤ d ∧ d ≤ 1 / 2) (hdelta : 0 ≤ delta) (htau : 1 / 4 ≤ tau)
    (hloss : 3 / 8 + d / 2 + d ^ 2 / 2 ≤ tau + rho)
    (hW : g * noncliqueA u d delta + (4 / 9 : ℝ) * u ^ 2 *
      ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W)
    (hnecessary : (2 - g) * tau + g * (rho + (delta - d) ^ 2 + 2 * W) ≤
      (2 + g) * (1 + g - g * d * u) / 8) : False := by
  have h1 := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 * (1 - g))
  have h2 := mul_le_mul_of_nonneg_left hloss hg.1.le
  have hE := nonnegative_cost_positive g u d delta ⟨hg.1.le, hg.2⟩ hu hd hdelta
  dsimp [nonnegativeCostE] at hE
  nlinarith

end NLA.SP08.Proof

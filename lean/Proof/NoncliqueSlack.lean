/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeMargins

/-! The nonclique slack estimate retains the middle-spectrum tau term (§5.2). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma nonclique_W_lower (g p d delta rho tau t W bp bm v : ℝ)
    (hg : 0 ≤ g ∧ g ≤ 1) (hp : 0 < p) (hbp : bp ≤ p) (hbm : 0 ≤ bm)
    (hdeq : d = bp - bm - delta) (hrho : 0 ≤ rho) (htau : 1 / 4 ≤ tau)
    (hcost : (4 / 9 : ℝ) ≤ p * (v - p))
    (hW : W = (v - p) * (p - bp) * (p + bm) / p)
    (hmoment : 2 * bp * bm = 2 * p * delta + t - rho - d ^ 2 - 2 * d * delta)
    (hcap : g * t ≤ (2 + g) / 8 - (2 - g) * tau) :
    g * noncliqueA (1 / p) d delta + (4 / 9 : ℝ) * (1 / p) ^ 2 *
      ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W := by
  have hgnonneg := hg.1
  have hbnonneg : 0 ≤ 2 - g := by linarith
  let u := 1 / p
  let F := (p - bp) * (p + bm) / p ^ 2
  have hFnonneg : 0 ≤ F := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hbp) (by linarith)) (sq_nonneg p)
  have hfirst := mul_le_mul_of_nonneg_right hcost hFnonneg
  have hWF : p * (v - p) * F = W := by
    rw [hW]
    dsimp [F]
    field_simp
  rw [hWF] at hfirst
  have hscaled := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 * g)
  have hF : F = 1 - (d + delta) * u - bp * bm * u ^ 2 := by
    rw [hdeq]
    dsimp [F, u]
    field_simp
    ring
  have hu : p * u = 1 := by dsimp [u]; field_simp
  have hid : 2 * g * (4 / 9 : ℝ) * F =
      g * noncliqueA u d delta - g * (4 / 9 : ℝ) * u ^ 2 * t +
        g * (4 / 9 : ℝ) * u ^ 2 * rho := by
    rw [hF]
    dsimp only [noncliqueA]
    linear_combination -g * (4 / 9 : ℝ) * u ^ 2 * hmoment - (8 / 9 : ℝ) * g * delta * u * hu
  have hcap' := mul_le_mul_of_nonneg_left hcap
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 9) (sq_nonneg u))
  have htau' := mul_le_mul_of_nonneg_left htau
    (by positivity : 0 ≤ (4 / 9 : ℝ) * u ^ 2 * (2 - g))
  have hrho' := mul_nonneg (mul_nonneg (mul_nonneg hg.1
    (by norm_num : (0 : ℝ) ≤ 4 / 9)) (sq_nonneg u)) hrho
  change g * noncliqueA u d delta + (4 / 9 : ℝ) * u ^ 2 *
    ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W
  nlinarith [hscaled, hid]

end NLA.SP08.Proof

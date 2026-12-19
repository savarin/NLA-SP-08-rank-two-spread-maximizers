/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ComponentConstraints
public import Proof.NoncliqueSlack

/-! Complete scalar closure of the surviving nonclique case (§§4.6–5.4). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma nonpositive_scalar_exclusion (g p d delta rho tau W : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 8 / 5 < p) (hdelta : 0 < delta)
    (hrho : 0 ≤ rho) (htau : 1 / 4 ≤ tau) (hW : 0 ≤ W)
    (hstrong : 0 ≤ d →
      (d ≤ 1 / 2 → 3 / 8 + d / 2 + d ^ 2 / 2 ≤ tau + rho) ∧
        (1 / 2 ≤ d → d ^ 2 + 1 / 2 ≤ tau + rho))
    (hslack : g * noncliqueA (1 / p) d delta + (4 / 9 : ℝ) * (1 / p) ^ 2 *
      ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W)
    (hnecessary : (2 - g) * tau + g *
      (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W) ≤
        (2 + g) * masterM g (d / p) / 8) : False := by
  have hppos : 0 < p := by linarith
  have hu : 0 ≤ 1 / p ∧ 1 / p ≤ 5 / 8 := by
    constructor
    · positivity
    · apply (div_le_iff₀ hppos).mpr
      linarith
  by_cases hd : d < 0
  · have hdeltaupper := negative_survivor_delta_lt g p d delta rho tau W hg hp hd
      hrho htau hW hnecessary
    rw [max_eq_right hd.le, max_eq_left (by linarith : 0 ≤ -d)] at hnecessary
    have hn : (2 - g) * tau + g * (rho + delta ^ 2 + d ^ 2 + 2 * W) ≤
        (2 + g) * (1 + g - g * d * (1 / p)) / 8 := by
      simpa only [sub_zero, neg_sq, masterM, div_eq_mul_inv, one_div, one_mul, mul_assoc]
        using hnecessary
    exact negative_d_scalar_exclusion g (1 / p) d delta rho tau W hg hu hd
      ⟨hdelta.le, hdeltaupper.le⟩ hrho htau hslack hn
  · have hdnonneg : 0 ≤ d := le_of_not_gt hd
    have hdlt := differing_survivor_lt_half g p d delta rho tau W hg hppos htau hW
      (hstrong hdnonneg).2 hnecessary
    have hloss := (hstrong hdnonneg).1 hdlt.le
    rw [max_eq_left hdnonneg, max_eq_right (by linarith : -d ≤ 0)] at hnecessary
    have hn : (2 - g) * tau + g * (rho + (delta - d) ^ 2 + 2 * W) ≤
        (2 + g) * (1 + g - g * d * (1 / p)) / 8 := by
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, masterM,
        div_eq_mul_inv, one_div, one_mul, mul_assoc] using hnecessary
    exact nonnegative_d_scalar_exclusion g (1 / p) d delta rho tau W hg hu
      ⟨hdnonneg, hdlt.le⟩ hdelta.le htau hloss hslack hn

end NLA.SP08.Proof

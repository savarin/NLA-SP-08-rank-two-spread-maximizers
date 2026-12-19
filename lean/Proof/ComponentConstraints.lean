/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeMargins

/-! Surviving ranges and the clique-component scalar contradiction (§§4.6–4.7). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma differing_survivor_lt_half (g p d delta rho tau W : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 0 < p) (htau : 1 / 4 ≤ tau) (hW : 0 ≤ W)
    (hloss : 1 / 2 ≤ d → d ^ 2 + 1 / 2 ≤ tau + rho)
    (hnecessary : (2 - g) * tau + g *
      (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W) ≤
        (2 + g) * masterM g (d / p) / 8) : d < 1 / 2 := by
  by_contra h
  have hd : 1 / 2 ≤ d := le_of_not_gt h
  have hs := hloss hd
  have h1 := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 * (1 - g))
  have h2 := mul_le_mul_of_nonneg_left hs hg.1.le
  have hdq : 1 / 4 ≤ d ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hdq hg.1.le
  have hdrop := mul_nonneg hg.1.le
    (by nlinarith [sq_nonneg (delta - max d 0), sq_nonneg (max (-d) 0)] :
      0 ≤ (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W)
  have hratio : 0 < d / p := div_pos (by linarith) hp
  have hstrict : 0 < (2 + g) * g * (d / p) := mul_pos (mul_pos (by linarith) hg.1) hratio
  have hbase := mul_nonneg (by linarith : 0 ≤ 1 - g) (by linarith : 0 ≤ 2 + g)
  dsimp [masterM] at hnecessary
  nlinarith

lemma negative_survivor_delta_lt (g p d delta rho tau W : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 8 / 5 < p) (hd : d < 0)
    (hrho : 0 ≤ rho) (htau : 1 / 4 ≤ tau) (hW : 0 ≤ W)
    (hnecessary : (2 - g) * tau + g *
      (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W) ≤
        (2 + g) * masterM g (d / p) / 8) : delta < 9 / 10 := by
  by_contra h
  have hdelta : 9 / 10 ≤ delta := le_of_not_gt h
  have hppos : 0 < p := by linarith
  have hs := negative_part_square (2 + g) p d (by linarith) hppos
  rw [max_eq_left (by linarith : 0 ≤ -d)] at hs
  have hsmall : (2 + g) / (16 * p) ≤ 15 / 128 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * p)).mpr
    nlinarith
  have hnonneg : 0 ≤ (2 + g) / (16 * p) := div_nonneg (by linarith) (by positivity)
  have hsquare : ((2 + g) / (16 * p)) ^ 2 ≤ (15 / 128 : ℝ) ^ 2 := by nlinarith
  rw [max_eq_right hd.le, max_eq_left (by linarith : 0 ≤ -d)] at hnecessary
  have hid : (2 + g) * masterM g (d / p) / 8 =
      (2 + g) * (1 + g) / 8 - g * ((2 + g) * d / (8 * p)) := by
    dsimp [masterM]
    ring
  rw [hid] at hnecessary
  have ht := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 - g)
  have hds : 81 / 100 ≤ delta ^ 2 := by nlinarith
  have hsqbound : -(15 / 128 : ℝ) ^ 2 ≤ d ^ 2 + (2 + g) * d / (8 * p) := by nlinarith
  have hlow := mul_le_mul_of_nonneg_left hsqbound hg.1.le
  have hdel := mul_le_mul_of_nonneg_left hds hg.1.le
  have hdrop := mul_nonneg hg.1.le (by linarith : 0 ≤ rho + 2 * W)
  have hgap : (2 + g) * (1 + g) / 8 <
      (2 - g) / 4 + g * (81 / 100 - (15 / 128 : ℝ) ^ 2) := by
    nlinarith [mul_nonneg hg.1.le (by linarith : 0 ≤ 1 - g)]
  nlinarith

lemma clique_component_scalar_impossible (g p d delta tau W : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 0 < p) (hd : 0 ≤ d ∧ d ≤ 1 / 2)
    (hsize : 1 - d ≤ delta) (htau : 1 / 4 ≤ tau)
    (hloss : d ^ 2 + d + 1 / 2 ≤ tau) (hW : 0 ≤ W)
    (hnecessary : (2 - g) * tau + g * ((delta - d) ^ 2 + 2 * W) ≤
      (2 + g) * masterM g (d / p) / 8) : False := by
  have hcost : 21 / 20 ≤ tau + (delta - d) ^ 2 := by
    have hshift : 0 ≤ delta - d - (1 - 2 * d) := by linarith
    nlinarith [sq_nonneg (d - 3 / 10)]
  have h1 := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 * (1 - g))
  have h2 := mul_le_mul_of_nonneg_left hcost hg.1.le
  have hWterm := mul_nonneg hg.1.le hW
  have hratio := mul_nonneg hg.1.le (div_nonneg hd.1 hp.le)
  have hright := mul_nonneg (by linarith : 0 ≤ 2 + g) hratio
  have hgap := mul_nonneg (by linarith : 0 ≤ 1 - g) (by linarith : 0 ≤ 2 + g)
  dsimp [masterM] at hnecessary
  nlinarith

end NLA.SP08.Proof

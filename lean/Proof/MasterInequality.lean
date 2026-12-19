/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InterlacingLists

/-! The scalar determinant-to-completed-square implication of review §§3.4–3.5.

The matrix rank-one determinant and spectral list hypotheses are separate obligations.
-/

@[expose] public section

namespace NLA.SP08.Proof

def masterM (g x : ℝ) : ℝ := 1 + g - g * x
noncomputable def masterAlpha (g x : ℝ) : ℝ := 2 * g * (1 - x) / masterM g x
noncomputable def masterG (g x : ℝ) : ℝ := (1 - x) * (1 + g * x) / masterM g x
noncomputable def masterB (g p d delta rho tau : ℝ) : ℝ :=
  (2 - g) / 2 * tau + g / 2 * (d ^ 2 + rho) - g * d * delta +
    g * masterG g (d / p) * delta ^ 2

lemma spectral_secant_trace_identity (g n p delta t tau l u : ℝ) (hb : 2 - g ≠ 0)
    (htrace : (2 - g) * (l - u) = n - (2 - g) * (p + delta))
    (hmoment : (2 - g) ^ 2 * (l ^ 2 + u ^ 2 + tau) =
      n ^ 2 - (2 - g) * g * ((p + delta) ^ 2 + t)) :
    (2 - g) * (p + l) * (p - u) =
      (g * t + (2 - g) * tau) / 2 + p ^ 2 + g * p * delta + delta ^ 2 - n * delta := by
  have hzero : (2 * (2 - g)) * ((2 - g) * (p + l) * (p - u) -
      ((g * t + (2 - g) * tau) / 2 + p ^ 2 + g * p * delta + delta ^ 2 - n * delta)) = 0 := by
    linear_combination -hmoment +
      ((2 - g) * (l - u) + n - (2 - g) * (p + delta) + 2 * (2 - g) * p) * htrace
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hb))

lemma spectral_spread_sq_identity (g n q t tau l u : ℝ)
    (htrace : (2 - g) * (l - u) = n - (2 - g) * q)
    (hmoment : (2 - g) ^ 2 * (l ^ 2 + u ^ 2 + tau) =
      n ^ 2 - (2 - g) * g * (q ^ 2 + t)) :
    ((2 - g) * (l + u)) ^ 2 = n ^ 2 + 2 * (2 - g) * n * q -
      (2 - g) * (2 + g) * q ^ 2 - 2 * (2 - g) * g * t - 2 * (2 - g) ^ 2 * tau := by
  linear_combination 2 * hmoment - ((2 - g) * (l - u) + n - (2 - g) * q) * htrace

lemma spectral_deficit_identity (g n q t tau l u : ℝ) (hb : 2 - g ≠ 0) (hc : 2 + g ≠ 0)
    (htrace : (2 - g) * (l - u) = n - (2 - g) * q)
    (hmoment : (2 - g) ^ 2 * (l ^ 2 + u ^ 2 + tau) =
      n ^ 2 - (2 - g) * g * (q ^ 2 + t)) :
    (4 * n ^ 2 / (2 + g) - ((2 - g) * (l + u)) ^ 2) / (2 - g) =
      (2 + g) * (q - n / (2 + g)) ^ 2 + 2 * g * t + 2 * (2 - g) * tau := by
  rw [spectral_spread_sq_identity g n q t tau l u htrace hmoment]
  field_simp [hb, hc]
  ring

lemma masterM_pos (g p d : ℝ) (hg : 0 ≤ g) (hp : 0 < p) (hd : d ≤ p) :
    0 < masterM g (d / p) := by
  have hx : d / p ≤ 1 := (div_le_one hp).mpr hd
  have hprod := mul_nonneg hg (sub_nonneg.mpr hx)
  dsimp [masterM]
  nlinarith

lemma secant_factorization (p bp bm delta : ℝ) :
    (p - bp) * (p + bm) =
      (p - delta) * (p - (bp - bm - delta)) - (bp - delta) * (bm + delta) := by ring

lemma secant_rewrite (p bp bm delta v L g n : ℝ) (hp : p ≠ 0)
    (hsec : v * (p - bp) * (p + bm) ≤
      (p - (bp - bm - delta)) * (L + p ^ 2 + g * p * delta + delta ^ 2 - n * delta)) :
    p * (p - (bp - bm - delta)) * (p - delta) - p * (bp - delta) * (bm + delta) +
      p * ((v - p) * (p - bp) * (p + bm) / p) ≤
        (p - (bp - bm - delta)) * (L + p ^ 2 + g * p * delta + delta ^ 2 - n * delta) := by
  have hid : p * (p - (bp - bm - delta)) * (p - delta) - p * (bp - delta) * (bm + delta) +
      p * ((v - p) * (p - bp) * (p + bm) / p) = v * (p - bp) * (p + bm) := by
    field_simp [hp]
    ring
  rw [hid]
  exact hsec

lemma master_gap_identity (g p d delta n rho tau D W : ℝ)
    (hp : p ≠ 0) (hM : masterM g (d / p) ≠ 0) (hc : 2 + g ≠ 0) :
    let t := 2 * D - 2 * p * delta + d ^ 2 + rho
    let L := (g * t + (2 - g) * tau) / 2
    let h := p + delta - n / (2 + g)
    (2 + g) * h ^ 2 + 4 * L -
      ((2 + g) * (h - masterAlpha g (d / p) * delta) ^ 2 +
        4 / masterM g (d / p) * (masterB g p d delta rho tau + g * W)) =
      4 * g / (p * masterM g (d / p)) *
        ((p - d) * (L + p ^ 2 + g * p * delta + delta ^ 2 - n * delta) -
          (p * (p - d) * (p - delta) - p * D + p * W)) := by
  dsimp only [masterAlpha, masterB, masterG]
  generalize hx : d / p = x at hM ⊢
  have hd : d = p * x := by
    rw [← hx]
    field_simp [hp]
  rw [hd]
  dsimp only [masterM] at hM ⊢
  field_simp [hp, hM, hc]
  ring

lemma master_inequality (g p d delta n t rho tau D W : ℝ)
    (hg : 0 ≤ g) (hp : 0 < p) (hd : d ≤ p)
    (ht : 2 * D = t + 2 * p * delta - d ^ 2 - rho)
    (hsec : p * (p - d) * (p - delta) - p * D + p * W ≤
      (p - d) * ((g * t + (2 - g) * tau) / 2 + p ^ 2 + g * p * delta +
        delta ^ 2 - n * delta)) :
    let L := (g * t + (2 - g) * tau) / 2
    let h := p + delta - n / (2 + g)
    (2 + g) * (h - masterAlpha g (d / p) * delta) ^ 2 +
      4 / masterM g (d / p) * (masterB g p d delta rho tau + g * W) ≤
        (2 + g) * h ^ 2 + 4 * L := by
  have hM := masterM_pos g p d hg hp hd
  have hc : 2 + g ≠ 0 := by linarith
  have hid := master_gap_identity g p d delta n rho tau D W hp.ne' hM.ne' hc
  have ht' : 2 * D - 2 * p * delta + d ^ 2 + rho = t := by linarith
  dsimp only at hid ⊢
  rw [ht'] at hid
  have hn := mul_nonneg (div_nonneg (by positivity : 0 ≤ 4 * g) (mul_pos hp hM).le)
    (sub_nonneg.mpr hsec)
  rw [← hid] at hn
  exact sub_nonneg.mp hn

end NLA.SP08.Proof

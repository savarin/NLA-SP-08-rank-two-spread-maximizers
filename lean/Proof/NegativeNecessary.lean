/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixData

/-! The scalar necessary inequality in review §§4.4–4.5. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma master_B_cap (g p d delta rho tau W h Delta : ℝ) (hg : 0 ≤ g)
    (hp : 0 < p) (hd : d ≤ p)
    (hmaster : (2 + g) * (h - masterAlpha g (d / p) * delta) ^ 2 +
      4 / masterM g (d / p) * (masterB g p d delta rho tau + g * W) ≤ Delta)
    (hcap : Delta ≤ (2 + g) / 4) :
    masterB g p d delta rho tau + g * W ≤ (2 + g) * masterM g (d / p) / 16 := by
  have hM := masterM_pos g p d hg hp hd
  have hsq := mul_nonneg (by linarith : 0 ≤ 2 + g)
    (sq_nonneg (h - masterAlpha g (d / p) * delta))
  have hlin : 4 / masterM g (d / p) * (masterB g p d delta rho tau + g * W) ≤
      (2 + g) / 4 := by linarith
  rw [div_mul_eq_mul_div] at hlin
  have hx := (div_le_iff₀ hM).mp hlin
  nlinarith

lemma masterG_nonneg (g x : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hx : -1 ≤ x ∧ x ≤ 1) :
    0 ≤ masterG g x := by
  have hM : 0 < masterM g x := by
    dsimp [masterM]
    nlinarith [mul_nonneg hg.1 (sub_nonneg.mpr hx.2)]
  have hnum : 0 ≤ 1 + g * x := by nlinarith [mul_nonneg hg.1 (by linarith : 0 ≤ x + 1)]
  exact div_nonneg (mul_nonneg (by linarith) hnum) hM.le

lemma masterG_ge_half (g x : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1 / 2) :
    1 / 2 ≤ masterG g x := by
  have hM : 0 < masterM g x := by
    dsimp [masterM]
    nlinarith [mul_nonneg hg.1 (by linarith : 0 ≤ 1 - x)]
  apply (le_div_iff₀ hM).mpr
  have hn := mul_nonneg (by linarith : 0 ≤ 1 - 2 * x)
    (by nlinarith [mul_nonneg hg.1 hx.1] : 0 ≤ 1 - g + g * x)
  dsimp [masterM]
  nlinarith

lemma masterG_ge_negative_half (g x : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hx : x ≤ 0) :
    x + 1 / 2 ≤ masterG g x := by
  have hM : 0 < masterM g x := by
    dsimp [masterM]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hg.1 hx]
  apply (le_div_iff₀ hM).mpr
  have hn := mul_nonneg_of_nonpos_of_nonpos (by linarith : g - 4 ≤ 0) hx
  dsimp [masterM]
  nlinarith

lemma necessary_B_lower (g p d delta rho tau : ℝ) (hg : 0 ≤ g ∧ g ≤ 1)
    (hp : 0 < p) (hdelta : 0 ≤ delta ∧ delta ≤ p) (hx : d / p < 1 / 2) :
    (2 - g) * tau + g * (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2) ≤
      2 * masterB g p d delta rho tau := by
  by_cases hd : 0 ≤ d
  · have hG := masterG_ge_half g (d / p) hg ⟨div_nonneg hd hp.le, hx.le⟩
    have hn := mul_nonneg (mul_nonneg hg.1 (sq_nonneg delta))
      (by linarith : 0 ≤ 2 * masterG g (d / p) - 1)
    rw [max_eq_left hd, max_eq_right (by linarith : -d ≤ 0)]
    dsimp [masterB]
    nlinarith
  · have hd' : d ≤ 0 := le_of_not_ge hd
    have hG := masterG_ge_negative_half g (d / p) hg (div_nonpos_of_nonpos_of_nonneg hd' hp.le)
    have hn := mul_nonneg (mul_nonneg hg.1 (sq_nonneg delta))
      (by linarith : 0 ≤ masterG g (d / p) - (d / p + 1 / 2))
    have hx' : delta / p ≤ 1 := (div_le_one hp).mpr hdelta.2
    have hcross := mul_nonneg (mul_nonneg (neg_nonneg.mpr hd') hdelta.1)
      (sub_nonneg.mpr hx')
    have hid : d * delta * (delta / p) = (d / p) * delta ^ 2 := by ring
    rw [max_eq_right hd', max_eq_left (by linarith : 0 ≤ -d)]
    dsimp [masterB]
    have hcross' : 0 ≤ -d * delta + (d / p) * delta ^ 2 := by
      nlinarith [hcross, hid]
    nlinarith [mul_nonneg hg.1 hcross']

lemma negative_necessary_inequality (g p d delta rho tau W : ℝ)
    (hg : 0 ≤ g ∧ g ≤ 1) (hp : 0 < p) (hdelta : 0 ≤ delta ∧ delta ≤ p)
    (hx : d / p < 1 / 2)
    (hcap : masterB g p d delta rho tau + g * W ≤
      (2 + g) * masterM g (d / p) / 16) :
    (2 - g) * tau + g *
      (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W) ≤
        (2 + g) * masterM g (d / p) / 8 := by
  have h := necessary_B_lower g p d delta rho tau hg hp hdelta hx
  linarith

lemma negative_part_square (c p d : ℝ) (hc : 0 ≤ c) (hp : 0 < p) :
    (max (-d) 0) ^ 2 + c * d / (8 * p) ≥ -(c / (16 * p)) ^ 2 := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_right (by linarith : -d ≤ 0)]
    have hn := div_nonneg (mul_nonneg hc hd) (by positivity : 0 ≤ 8 * p)
    nlinarith [sq_nonneg (c / (16 * p))]
  · rw [max_eq_left (by linarith : 0 ≤ -d)]
    have hid : (-d) ^ 2 + c * d / (8 * p) + (c / (16 * p)) ^ 2 =
        (d + c / (16 * p)) ^ 2 := by ring
    nlinarith [sq_nonneg (d + c / (16 * p))]

lemma negative_large_ratio_impossible (g p d delta rho tau W bp bm : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 0 < p) (hd : d ≤ p)
    (hdelta : 0 ≤ delta) (hrho : 0 ≤ rho) (htau : d ^ 2 + rho ≤ tau)
    (hbp : bp ≤ p) (hdeq : d = bp - bm - delta) (hproduct : 1 ≤ p * bm)
    (hW : 0 ≤ W)
    (hcap : masterB g p d delta rho tau + g * W ≤
      (2 + g) * masterM g (d / p) / 16) : d / p < 1 / 2 := by
  by_contra h
  have hx : 1 / 2 ≤ d / p := le_of_not_gt h
  have hxupper : d / p ≤ 1 := (div_le_one hp).mpr hd
  have hdlower : p / 2 ≤ d := by
    have hh := (le_div_iff₀ hp).mp hx
    linarith
  have hdpos : 0 < d := by linarith
  have hbm : 0 < bm := by nlinarith
  have hddelta : bm ≤ d - delta := by linarith
  have hG := masterG_nonneg g (d / p) ⟨hg.1.le, hg.2⟩ ⟨by linarith, hxupper⟩
  have ht := mul_nonneg (by linarith : 0 ≤ (2 - g) / 2) (sub_nonneg.mpr htau)
  have hr := mul_nonneg hg.1.le hrho
  have hgd := mul_nonneg (mul_nonneg hg.1.le hG) (sq_nonneg delta)
  have hscale := mul_nonneg (by linarith : 0 ≤ 1 - g) (mul_nonneg hdpos.le hdelta)
  have hB : d ^ 2 - d * delta ≤ masterB g p d delta rho tau := by
    dsimp [masterB]
    nlinarith
  have hdbm := mul_le_mul_of_nonneg_left hddelta hdpos.le
  have hhalf := mul_le_mul_of_nonneg_right hdlower hbm.le
  have hBlower : 1 / 2 ≤ masterB g p d delta rho tau := by nlinarith
  have hM : 0 < masterM g (d / p) := masterM_pos g p d hg.1.le hp hd
  have hMsmall : masterM g (d / p) ≤ 3 / 2 := by
    dsimp [masterM]
    nlinarith [mul_nonneg hg.1.le (by linarith : 0 ≤ d / p - 1 / 2)]
  have hprod := mul_le_mul (by linarith : 2 + g ≤ 3) hMsmall hM.le (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith [mul_nonneg hg.1.le hW]

lemma nonpositive_delta_differing_impossible (g p delta R tau t Delta : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ p + delta)
    (hR : 3 / 8 < R) (htau : 1 / 4 ≤ tau)
    (ht : t = R + p ^ 2 - (p + delta) ^ 2)
    (hlower : 2 * g * t + 2 * (2 - g) * tau ≤ Delta)
    (hcap : Delta ≤ (2 + g) / 4) : 0 < delta := by
  have hgpos := hg.1
  by_contra h
  have hd : delta ≤ 0 := le_of_not_gt h
  have htR : R ≤ t := by nlinarith [mul_nonneg (by linarith : 0 ≤ -delta) hq]
  have h1 := mul_le_mul_of_nonneg_left htR (by positivity : 0 ≤ 2 * g)
  have h2 := mul_lt_mul_of_pos_left hR (by positivity : 0 < 2 * g)
  have h3 := mul_le_mul_of_nonneg_left htau (by linarith : 0 ≤ 2 * (2 - g))
  nlinarith

lemma mixed_incidence_scalar_impossible (g p d delta rho tau W h0 : ℝ)
    (hg : 0 < g ∧ g ≤ 1) (hp : 2 ≤ p) (hW : 0 ≤ W)
    (hrho : h0 + 9 / 1024 < rho)
    (hmix : (2 + g) * (1 + g) / 8 < (2 - g) * tau + g * h0)
    (hnecessary : (2 - g) * tau + g *
      (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W) ≤
        (2 + g) * masterM g (d / p) / 8) : False := by
  have hppos : 0 < p := by linarith
  have hgpos := hg.1
  have hs := negative_part_square (2 + g) p d (by linarith) hppos
  have hsmall : (2 + g) / (16 * p) ≤ 3 / 32 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * p)).mpr
    nlinarith
  have hnonneg : 0 ≤ (2 + g) / (16 * p) := by positivity
  have hsquare : ((2 + g) / (16 * p)) ^ 2 ≤ 9 / 1024 := by nlinarith
  have hmove : (2 - g) * tau + g *
      (rho + (delta - max d 0) ^ 2 + (max (-d) 0) ^ 2 + 2 * W +
        (2 + g) * d / (8 * p)) ≤ (2 + g) * (1 + g) / 8 := by
    have hid : (2 + g) * masterM g (d / p) / 8 =
        (2 + g) * (1 + g) / 8 - g * ((2 + g) * d / (8 * p)) := by
      dsimp [masterM]
      ring
    rw [hid] at hnecessary
    nlinarith [hnecessary]
  have hstrict : g * h0 < g * (rho + (max (-d) 0) ^ 2 + (2 + g) * d / (8 * p)) := by
    apply mul_lt_mul_of_pos_left _ hg.1
    linarith
  nlinarith [mul_nonneg hg.1.le (sq_nonneg (delta - max d 0)),
    mul_nonneg hg.1.le hW]

end NLA.SP08.Proof

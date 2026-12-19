/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordEndpoints

/-! Pressure equality supplies the reciprocal bound needed by the IUI crossing (§7.5). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma clique_pressure_strict_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    x ^ 2 / (1 - x) < y ^ 2 / (1 - y) := by
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 - x) (by linarith : 0 < 1 - y)).mpr
  have hfactor : 0 < (y - x) * (x + y - x * y) := by
    apply mul_pos (by linarith)
    have h := mul_nonneg hx (by linarith : 0 ≤ 1 - y)
    nlinarith
  nlinarith

lemma IUI_pressure_reciprocal (eta a u b0 : ℝ) (heta : 0 < eta ∧ eta < 1)
    (ha : 0 < a) (hu : 0 < u) (hb0 : 0 < b0)
    (hsmall : eta * a < 1) (hden : 0 < 1 - u * (1 + a))
    (hendpoint : b0 < a / (1 + (1 - eta) * a))
    (hpressure : joinRunF 1 a u = b0 ^ 2 / (1 - b0)) :
    (1 + (1 - eta) * a) ^ 2 / a < 1 / u := by
  let C := 1 + (1 - eta) * a
  have hC : 0 < C := by dsimp [C]; nlinarith [mul_pos (by linarith : 0 < 1 - eta) ha]
  have hCa : C - a = 1 - eta * a := by dsimp [C]; ring
  have hthreshold : a / C < 1 := (div_lt_one hC).mpr (by linarith)
  have hbound := clique_pressure_strict_mono b0 (a / C) hb0.le hendpoint hthreshold
  have hformula : (a / C) ^ 2 / (1 - a / C) = a ^ 2 / (C * (1 - eta * a)) := by
    have he : 1 - a / C = (1 - eta * a) / C := by
      apply (eq_div_iff hC.ne').mpr
      have hid : (1 - a / C) * C = C - a := by field_simp
      rw [hid, hCa]
    rw [he]
    field_simp
  rw [hformula, ← hpressure] at hbound
  have hden' : 0 < 1 - 1 * u - 1 ^ 2 * u * a := by nlinarith
  dsimp only [joinRunF] at hbound
  have hcross := (div_lt_div_iff₀ hden' (mul_pos hC (by linarith : 0 < 1 - eta * a))).mp hbound
  let D := (2 + a) * C * (1 - eta * a) + a * (1 + a)
  have hextra := mul_pos (mul_pos (sq_pos_of_pos hu) (by linarith : 0 < 1 + a))
    (mul_pos hC (by linarith : 0 < 1 - eta * a))
  have hA : D < a / u := by
    apply (lt_div_iff₀ hu).mpr
    have hprod : 0 < a * (a - D * u) := by dsimp [D]; nlinarith [hcross, hextra]
    nlinarith
  have hEtaC : 0 < 1 - eta * C := by
    have hid : 1 - eta * C = (1 - eta) * (1 - eta * a) := by dsimp [C]; ring
    rw [hid]
    exact mul_pos (by linarith) (by linarith)
  have hD : C ^ 2 < D := by
    have hid : D - C ^ 2 = C + a * (1 + a) * (1 - eta * C) := by dsimp [D, C]; ring
    have hpos := mul_pos (mul_pos ha (by linarith : 0 < 1 + a)) hEtaC
    linarith
  apply (div_lt_div_iff₀ ha hu).mpr
  have hresult := (lt_div_iff₀ hu).mp (hD.trans hA)
  nlinarith

lemma crossingZ_IUI_negative_of_pressure (eta a u b v b0 : ℝ)
    (heta : 0 < eta ∧ eta < 1) (ha : 0 < a) (hab : a < b) (hu : 0 < u) (hv : 0 < v)
    (hb0 : 0 < b0) (hsmall : eta * a < 1) (hden : 0 < 1 - u * (1 + a))
    (hendpoint : b0 < a / (1 + (1 - eta) * a))
    (hpressure : joinRunF 1 a u = b0 ^ 2 / (1 - b0))
    (hspacing : 1 / u + b - a ≤ 1 / v) : crossingZ 1 eta a u b v < 0 := by
  exact crossingZ_IUI_negative eta a u b v heta ha hab hu hv
    (IUI_pressure_reciprocal eta a u b0 heta ha hu hb0 hsmall hden hendpoint hpressure) hspacing

end NLA.SP08.Proof

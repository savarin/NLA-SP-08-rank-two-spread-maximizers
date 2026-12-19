/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ExchangeSpacing

/-! The reciprocal ordering and crossing sign for UIU pressure endpoints (§7.5). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma UIU_reciprocal (T a u : ℝ) (hmid : 1 / (1 - a) + u ≠ 0) :
    1 / wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1 =
      1 / (1 / (1 - a) + u) - (T - a - u) := by
  dsimp only [wordValue, runValue]
  norm_num
  field_simp [hmid]

lemma UIU_equal_pressure_order (T a u b v : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 1) (hu : 0 < u) (hv : 0 < v)
    (hequal : wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1 =
      wordValue [(.universal, b), (.isolate, v), (.universal, T - b - v)] 1 1) :
    v < u ∧ 1 / u < 1 / v := by
  let Da := 1 / (1 - a)
  let Db := 1 / (1 - b)
  let La := Da + u
  let Lb := Db + v
  have ha1 : a < 1 := hab.trans hb
  have hb0 : 0 < b := ha.trans_lt hab
  have hDa : 1 ≤ Da := by
    dsimp [Da]
    apply (le_div_iff₀ (by linarith : 0 < 1 - a)).mpr
    linarith
  have hDb : 1 < Db := by
    dsimp [Db]
    apply (lt_div_iff₀ (by linarith : 0 < 1 - b)).mpr
    linarith
  have hLa : 1 < La := by dsimp [La]; linarith
  have hLb : 1 < Lb := by dsimp [Lb]; linarith
  have hrecip := congrArg (fun x : ℝ => 1 / x) hequal
  rw [UIU_reciprocal T a u (by change La ≠ 0; linarith),
    UIU_reciprocal T b v (by change Lb ≠ 0; linarith)] at hrecip
  have hY : 1 / La - 1 / Lb = b + v - a - u := by
    change 1 / La - (T - a - u) = 1 / Lb - (T - b - v) at hrecip
    linarith
  have hYmult : Lb - La = (b + v - a - u) * La * Lb := by
    calc
      _ = (1 / La - 1 / Lb) * (La * Lb) := by field_simp
      _ = _ := by rw [hY]; ring
  have hD : Da - Db = -(b - a) * Da * Db := by dsimp [Da, Db]; field_simp; ring
  have hid : (u - v) * (La * Lb - 1) = (b - a) * (La * Lb - Da * Db) := by
    dsimp [La, Lb] at hYmult ⊢
    linear_combination hYmult + hD
  have hprod : 0 < La * Lb - Da * Db := by
    have h1 := mul_pos (by linarith : 0 < Da) hv
    have h2 := mul_pos (by linarith : 0 < Db) hu
    have h3 := mul_pos hu hv
    dsimp [La, Lb]
    nlinarith
  have hden : 0 < La * Lb - 1 := by nlinarith
  have hright := mul_pos (sub_pos.mpr hab) hprod
  rw [← hid] at hright
  have horder : v < u := by nlinarith
  refine ⟨horder, ?_⟩
  apply (div_lt_div_iff₀ hu hv).mpr
  nlinarith

lemma zero_boundary_crossing_reciprocal (epsilon eta a u u0 : ℝ) (ha : 0 < a)
    (hz : crossingZ epsilon eta 0 u0 a u < 0) :
    1 / a + epsilon * (1 - eta) < 1 / u0 := by
  have hid : a ^ 2 * ((1 / a + epsilon * (1 - eta)) - 1 / u0) =
      crossingZ epsilon eta 0 u0 a u := by
    dsimp [crossingZ]
    norm_num
    field_simp
  have hneg : a ^ 2 * ((1 / a + epsilon * (1 - eta)) - 1 / u0) < 0 := by rw [hid]; exact hz
  have hdiff : (1 / a + epsilon * (1 - eta)) - 1 / u0 < 0 := by
    have hs : 0 < a ^ 2 := sq_pos_of_pos ha
    nlinarith
  linarith

lemma crossingZ_UIU_from_equal_pressure (T eta a u b v u0 : ℝ)
    (heta : 0 < eta ∧ eta < 1) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hu : 0 < u) (hv : 0 < v) (hu0 : 0 < u0)
    (hequal0 : wordValue [(.universal, 0), (.isolate, u0), (.universal, T - 0 - u0)] 1 1 =
      wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1)
    (hequal1 : wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1 =
      wordValue [(.universal, b), (.isolate, v), (.universal, T - b - v)] 1 1)
    (hzero : crossingZ (-1) eta 0 u0 a u < 0) : crossingZ (-1) eta a u b v < 0 := by
  have hrecip := zero_boundary_crossing_reciprocal (-1) eta a u u0 ha hzero
  have horder0 := UIU_equal_pressure_order T 0 u0 a u (by norm_num) ha (hab.trans hb) hu0 hu hequal0
  have horder1 := UIU_equal_pressure_order T a u b v ha.le hab hb hu hv hequal1
  apply crossingZ_UIU_negative eta a u b v heta ha hab hb hu hv _ horder1.2.le
  have hr : 1 / a - (1 - eta) < 1 / u0 := by nlinarith [hrecip]
  exact hr.trans horder0.2

end NLA.SP08.Proof

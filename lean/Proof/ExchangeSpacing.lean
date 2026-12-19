/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ExchangePressure

/-! Equal IUI pressures force the strict reciprocal spacing in review §7.5. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma IUI_equal_pressure_spacing (a u b v : ℝ) (ha : 0 < a) (hab : a < b)
    (hu : 0 < u) (hv : 0 < v) (hqa : 0 < 1 - u * (1 + a))
    (hqb : 0 < 1 - v * (1 + b)) (hpressure : joinRunF 1 a u = joinRunF 1 b v) :
    1 / u + b - a < 1 / v := by
  have hb : 0 < b := ha.trans hab
  let Da := 1 / (1 + a)
  let Db := 1 / (1 + b)
  let La := Da - u
  let Lb := Db - v
  have hDa : 0 < Da := by dsimp [Da]; positivity
  have hDb : 0 < Db := by dsimp [Db]; positivity
  have hLaeq : La = (1 - u * (1 + a)) / (1 + a) := by dsimp [La, Da]; field_simp
  have hLbeq : Lb = (1 - v * (1 + b)) / (1 + b) := by dsimp [Lb, Db]; field_simp
  have hLa : 0 < La := by rw [hLaeq]; exact div_pos hqa (by linarith)
  have hLb : 0 < Lb := by rw [hLbeq]; exact div_pos hqb (by linarith)
  have hD : Da - Db = (b - a) * Da * Db := by dsimp [Da, Db]; field_simp; ring
  have hfa : 1 / La - 1 - a - u = joinRunF 1 a u := by
    rw [hLaeq]
    dsimp only [joinRunF]
    norm_num
    have hqa'' : 1 - a * u - u ≠ 0 := by nlinarith
    ring_nf
    field_simp [hqa'']
    ring
  have hfb : 1 / Lb - 1 - b - v = joinRunF 1 b v := by
    rw [hLbeq]
    dsimp only [joinRunF]
    norm_num
    have hqb'' : 1 - b * v - v ≠ 0 := by nlinarith
    ring_nf
    field_simp [hqb'']
    ring
  have hY : 1 / La - 1 / Lb = a + u - b - v := by rw [hpressure] at hfa; linarith
  have hYmult : Lb - La = (a + u - b - v) * La * Lb := by
    calc
      _ = (1 / La - 1 / Lb) * (La * Lb) := by field_simp
      _ = _ := by rw [hY]; ring
  have hspacing : (u - v) * (1 - La * Lb) = (b - a) * (Da * Db - La * Lb) := by
    dsimp [La, Lb] at hYmult ⊢
    linear_combination hYmult + hD
  have hgap : (u - v - u * v * (b - a)) * (1 - La * Lb) =
      (b - a) * (u * Lb + v * La + u * v * La * Lb) := by
    dsimp [La, Lb] at hspacing ⊢
    linear_combination hspacing
  have hDa1 : Da ≤ 1 := by dsimp [Da]; apply (div_le_one (by linarith)).mpr; linarith
  have hDb1 : Db ≤ 1 := by dsimp [Db]; apply (div_le_one (by linarith)).mpr; linarith
  have hprod := mul_lt_mul (by dsimp [La]; linarith : La < Da)
    (by dsimp [Lb]; linarith : Lb ≤ Db) hLb hDa.le
  have hprod1 := mul_le_mul hDa1 hDb1 hDb.le (by norm_num : (0 : ℝ) ≤ 1)
  have hden : 0 < 1 - La * Lb := by nlinarith
  have hright : 0 < (b - a) * (u * Lb + v * La + u * v * La * Lb) := by positivity
  rw [← hgap] at hright
  have hQ : 0 < u - v - u * v * (b - a) := (mul_pos_iff_of_pos_right hden).mp hright
  have hleft : 1 / u + b - a = (1 + (b - a) * u) / u := by field_simp; ring
  rw [hleft]
  apply (div_lt_div_iff₀ hu hv).mpr
  nlinarith

lemma crossingZ_IUI_from_equal_pressure (eta a u b v b0 : ℝ)
    (heta : 0 < eta ∧ eta < 1) (ha : 0 < a) (hab : a < b) (hu : 0 < u) (hv : 0 < v)
    (hb0 : 0 < b0) (hsmall : eta * a < 1)
    (hqa : 0 < 1 - u * (1 + a)) (hqb : 0 < 1 - v * (1 + b))
    (hendpoint : b0 < a / (1 + (1 - eta) * a))
    (hpressure : joinRunF 1 a u = b0 ^ 2 / (1 - b0))
    (hequal : joinRunF 1 a u = joinRunF 1 b v) : crossingZ 1 eta a u b v < 0 := by
  exact crossingZ_IUI_negative_of_pressure eta a u b v b0 heta ha hab hu hv hb0 hsmall
    hqa hendpoint hpressure (IUI_equal_pressure_spacing a u b v ha hab hu hv hqa hqb hequal).le

end NLA.SP08.Proof

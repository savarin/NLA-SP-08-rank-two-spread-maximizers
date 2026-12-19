/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordExchange

/-! Positivity of the crossing function `H(w)` (§7.3). With `D_a=1/(1+wa)` and `L_a=D_a-wu`,
`H(w)(1-D_aD_b)=D_aD_b-L_aL_b`; both sides change sign together with `w`, so `H(w)>0`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- The crossing identity `H(w)(1-D_aD_b) = D_aD_b-L_aL_b`. -/
lemma crossingH_mul_identity (a u b v w : ℝ) (hA : 1 + w * a ≠ 0) (hB : 1 + w * b ≠ 0)
    (hden : a + b + w * a * b ≠ 0) :
    crossingH a u b v w * (1 - 1 / (1 + w * a) * (1 / (1 + w * b))) =
      1 / (1 + w * a) * (1 / (1 + w * b)) -
        (1 / (1 + w * a) - w * u) * (1 / (1 + w * b) - w * v) := by
  unfold crossingH crossingNumerator
  field_simp
  ring

/-- `H(w) > 0` on both sides of `w = 0`. Only `L_b > 0` is needed: for `w > 0` it gives
`D_aD_b-L_aL_b = D_a(D_b-L_b)+L_b(D_a-L_a) > 0`; for `w < 0`, `L > D ≥ 1` holds anyway. -/
lemma crossingH_pos (a u b v w : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hw : w ≠ 0) (hA : 0 < 1 + w * a) (hB : 0 < 1 + w * b) (hden : 0 < a + b + w * a * b)
    (hLb : 0 < 1 / (1 + w * b) - w * v) :
    0 < crossingH a u b v w := by
  have hid := crossingH_mul_identity a u b v w hA.ne' hB.ne' hden.ne'
  set Da := 1 / (1 + w * a)
  set Db := 1 / (1 + w * b)
  have hDa : Da * (1 + w * a) = 1 := by simp only [Da]; field_simp
  have hDb : Db * (1 + w * b) = 1 := by simp only [Db]; field_simp
  have hDa0 : 0 < Da := by simp only [Da]; positivity
  have hDb0 : 0 < Db := by simp only [Db]; positivity
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · -- `w < 0`: `D ≥ 1`, `L > D`, so both sides are negative
    have hwa : w * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le ha
    have hwb : w * b < 0 := mul_neg_of_neg_of_pos hneg hb
    have hDa1 : 1 ≤ Da := by nlinarith
    have hDb1 : 1 < Db := by nlinarith
    have hwu : 0 < -(w * u) := by nlinarith
    have hwv : 0 < -(w * v) := by nlinarith
    have hX : 1 - Da * Db < 0 := by nlinarith
    have hY : Da * Db - (Da - w * u) * (Db - w * v) < 0 := by nlinarith
    by_contra hH
    push Not at hH
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hH hX.le]
  · -- `w > 0`: `D ≤ 1`, `0 < L < D`, so both sides are positive
    have hwa : 0 ≤ w * a := mul_nonneg hpos.le ha
    have hwb : 0 < w * b := mul_pos hpos hb
    have hDa1 : Da ≤ 1 := by nlinarith
    have hDb1 : Db < 1 := by nlinarith
    have hwu : 0 < w * u := mul_pos hpos hu
    have hwv : 0 < w * v := mul_pos hpos hv
    have hX : 0 < 1 - Da * Db := by nlinarith
    have hY : 0 < Da * Db - (Da - w * u) * (Db - w * v) := by nlinarith
    by_contra hH
    push Not at hH
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hH hX.le]

/-- The subtraction formula of §7.3: with `Y_a = 1/L_a + w(T_0-a-u)` and `r_0 = (b+v-a-u)/(b-a)`,
`L_aL_b(Y_b-Y_a) = w(b-a)[(1-L_aL_b)r_0-(1-D_aD_b)]`. -/
lemma crossing_subtraction_formula (a u b v w T0 : ℝ) (hA : 1 + w * a ≠ 0)
    (hB : 1 + w * b ≠ 0) (hLa : 1 / (1 + w * a) - w * u ≠ 0)
    (hLb : 1 / (1 + w * b) - w * v ≠ 0) (hab : b - a ≠ 0) :
    (1 / (1 + w * a) - w * u) * (1 / (1 + w * b) - w * v) *
        ((1 / (1 / (1 + w * b) - w * v) + w * (T0 - b - v)) -
          (1 / (1 / (1 + w * a) - w * u) + w * (T0 - a - u))) =
      w * (b - a) * ((1 - (1 / (1 + w * a) - w * u) * (1 / (1 + w * b) - w * v)) *
          ((b + v - a - u) / (b - a)) - (1 - 1 / (1 + w * a) * (1 / (1 + w * b)))) := by
  set Da := 1 / (1 + w * a)
  set Db := 1 / (1 + w * b)
  have hDa : Da * (1 + w * a) = 1 := by simp only [Da]; field_simp
  have hDb : Db * (1 + w * b) = 1 := by simp only [Db]; field_simp
  have hdiff : Da - Db = w * (b - a) * (Da * Db) := by
    have h : Da - Db = Da * (Db * (1 + w * b)) - Db * (Da * (1 + w * a)) := by
      rw [hDb, hDa]; ring
    rw [h]; ring
  have hr0 : (b - a) * ((b + v - a - u) / (b - a)) = b + v - a - u := by field_simp
  have h1 : (Da - w * u) * (Db - w * v) * (1 / (Db - w * v)) = Da - w * u := by field_simp
  have h2 : (Da - w * u) * (Db - w * v) * (1 / (Da - w * u)) = Db - w * v := by field_simp
  have hexp : (Da - w * u) * (Db - w * v) *
      ((1 / (Db - w * v) + w * (T0 - b - v)) - (1 / (Da - w * u) + w * (T0 - a - u))) =
      (Da - w * u) * (Db - w * v) * (1 / (Db - w * v)) -
        (Da - w * u) * (Db - w * v) * (1 / (Da - w * u)) +
        (Da - w * u) * (Db - w * v) * (w * (a + u - b - v)) := by ring
  rw [hexp, h1, h2]
  linear_combination hdiff - (w * (1 - (Da - w * u) * (Db - w * v))) * hr0

/-- Endpoint ordering (§7.3): two words of the same type with equal value at the feasible
argument and initial lengths `a < b` have `v < u`, since `r_0 = 1/(1+H(w)) < 1`. -/
lemma endpoint_order_of_equal_value (a u b v w T0 : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hu : 0 < u) (hv : 0 < v) (hw : w ≠ 0) (hA : 0 < 1 + w * a) (hB : 0 < 1 + w * b)
    (hden : 0 < a + b + w * a * b) (hLa : 0 < 1 / (1 + w * a) - w * u)
    (hLb : 0 < 1 / (1 + w * b) - w * v)
    (hY : 1 / (1 / (1 + w * b) - w * v) + w * (T0 - b - v) =
      1 / (1 / (1 + w * a) - w * u) + w * (T0 - a - u)) : v < u := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hsub := crossing_subtraction_formula a u b v w T0 hA.ne' hB.ne' hLa.ne' hLb.ne' hba
  rw [hY, sub_self, mul_zero] at hsub
  have hH := crossingH_pos a u b v w ha hb hu hv hw hA hB hden hLb
  have hid := crossingH_mul_identity a u b v w hA.ne' hB.ne' hden.ne'
  set Da := 1 / (1 + w * a)
  set Db := 1 / (1 + w * b)
  set La := Da - w * u
  set Lb := Db - w * v
  set r0 := (b + v - a - u) / (b - a)
  set H := crossingH a u b v w
  have hX : 1 - Da * Db ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    have : 0 < Da * Db - La * Lb ∨ Da * Db - La * Lb < 0 := by
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · right
        have hDa0 : 0 < Da := by simp only [Da]; positivity
        have hDb0 : 0 < Db := by simp only [Db]; positivity
        have hwu : 0 < -(w * u) := by nlinarith
        have hwv : 0 < -(w * v) := by nlinarith
        simp only [La, Lb]
        nlinarith
      · left
        have hDa0 : 0 < Da := by simp only [Da]; positivity
        have hwu : 0 < w * u := mul_pos hpos hu
        have hwv : 0 < w * v := mul_pos hpos hv
        simp only [La, Lb] at hLb ⊢
        nlinarith
    rcases this with h | h <;> linarith
  have heq : (1 - La * Lb) * r0 = 1 - Da * Db := by
    have h2 : w * (b - a) ≠ 0 := mul_ne_zero hw hba
    have := (mul_eq_zero.mp hsub.symm).resolve_left h2
    linarith
  have hLL : 1 - La * Lb = (1 + H) * (1 - Da * Db) := by linarith
  rw [hLL] at heq
  have hr : (1 + H) * r0 = 1 := by
    have h3 : (1 - Da * Db) * ((1 + H) * r0 - 1) = 0 := by linarith
    have := (mul_eq_zero.mp h3).resolve_left hX
    linarith
  have hr1 : r0 < 1 := by nlinarith
  have hba' : 0 < b - a := sub_pos.mpr hab
  have : b + v - a - u < b - a := by
    have h4 : r0 * (b - a) = b + v - a - u := by
      simp only [r0]
      field_simp
    nlinarith
  linarith

end NLA.SP08.Proof

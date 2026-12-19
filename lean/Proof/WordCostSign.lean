/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CrossingPositivity

/-! The sign of the cost change between two words of the same type (§7.3).

With `D = 1/(1+wa)`, `L = D - wu` and `Y = 1/L + w(T_0-a-u)`, two words `(a,u)`, `(b,v)` with
equal `Y` at a feasible argument `w0` satisfy, at any other argument `w1`,
`L_aL_b (Y_b - Y_a)(w1) = w1 (b-a) (1 - D_aD_b)(w1) r_0 (H(w1) - H(w0))` with `r_0 > 0`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- At the argument of equal value, `(1 + H(w0)) r_0 = 1` and `r_0 > 0`. -/
lemma equal_value_ratio (a u b v w T0 : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hu : 0 < u) (hv : 0 < v) (hw : w ≠ 0) (hA : 0 < 1 + w * a) (hB : 0 < 1 + w * b)
    (hden : 0 < a + b + w * a * b) (hLa : 0 < 1 / (1 + w * a) - w * u)
    (hLb : 0 < 1 / (1 + w * b) - w * v)
    (hY : 1 / (1 / (1 + w * b) - w * v) + w * (T0 - b - v) =
      1 / (1 / (1 + w * a) - w * u) + w * (T0 - a - u)) :
    (1 + crossingH a u b v w) * ((b + v - a - u) / (b - a)) = 1 ∧
      0 < (b + v - a - u) / (b - a) := by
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
  refine ⟨hr, ?_⟩
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **The value difference at a second argument** (§7.3): with equal values at `w0`,
`L_aL_b (Y_b - Y_a)(w1) = w1 (b-a) (1 - D_aD_b)(w1) r_0 (H(w1) - H(w0))`. -/
lemma value_difference_crossing (a u b v w0 w1 T0 : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hu : 0 < u) (hv : 0 < v) (hw0 : w0 ≠ 0) (hA0 : 0 < 1 + w0 * a) (hB0 : 0 < 1 + w0 * b)
    (hden0 : 0 < a + b + w0 * a * b) (hLa0 : 0 < 1 / (1 + w0 * a) - w0 * u)
    (hLb0 : 0 < 1 / (1 + w0 * b) - w0 * v)
    (hY0 : 1 / (1 / (1 + w0 * b) - w0 * v) + w0 * (T0 - b - v) =
      1 / (1 / (1 + w0 * a) - w0 * u) + w0 * (T0 - a - u))
    (hA1 : 1 + w1 * a ≠ 0) (hB1 : 1 + w1 * b ≠ 0) (hden1 : a + b + w1 * a * b ≠ 0)
    (hLa1 : 1 / (1 + w1 * a) - w1 * u ≠ 0) (hLb1 : 1 / (1 + w1 * b) - w1 * v ≠ 0) :
    0 < (b + v - a - u) / (b - a) ∧
    (1 / (1 + w1 * a) - w1 * u) * (1 / (1 + w1 * b) - w1 * v) *
        ((1 / (1 / (1 + w1 * b) - w1 * v) + w1 * (T0 - b - v)) -
          (1 / (1 / (1 + w1 * a) - w1 * u) + w1 * (T0 - a - u))) =
      w1 * (1 - 1 / (1 + w1 * a) * (1 / (1 + w1 * b))) * (b - a) *
        ((b + v - a - u) / (b - a)) * (crossingH a u b v w1 - crossingH a u b v w0) := by
  obtain ⟨hr, hr0⟩ := equal_value_ratio a u b v w0 T0 ha hab hu hv hw0 hA0 hB0 hden0 hLa0 hLb0 hY0
  refine ⟨hr0, ?_⟩
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [crossing_subtraction_formula a u b v w1 T0 hA1 hB1 hLa1 hLb1 hba]
  have hid := crossingH_mul_identity a u b v w1 hA1 hB1 hden1
  linear_combination (-(w1 * (b - a) * ((b + v - a - u) / (b - a)))) * hid +
    (w1 * (b - a) * (1 - 1 / (1 + w1 * a) * (1 / (1 + w1 * b)))) * hr

/-- The value of the three-run word `I(a)U(u)I(c)`: `1/(1/(1+za) - zu) + zc`. -/
lemma IUI_wordValue (a u c z : ℝ) (hA : 1 + z * a ≠ 0) :
    wordValue [(.isolate, a), (.universal, u), (.isolate, c)] z 1 =
      1 / (1 / (1 + z * a) - z * u) + z * c := by
  simp only [wordValue, runValue]
  have e : 1 - z * u * (1 + z * a) = (1 + z * a) * (1 / (1 + z * a) - z * u) := by
    field_simp
  rw [e, ← div_div, div_self hA]

/-- **The cost sign for IUI** (§§7.3–7.4, `epsilon = 1`): two IUI words of the same total mass
and equal value at `z = 1` differ at `z = -eta` by a positive multiple of `crossingZ 1`. -/
lemma IUI_cost_sign (eta a u b v T0 : ℝ) (heta : 0 < eta) (ha : 0 ≤ a) (hab : a < b)
    (hu : 0 < u) (hv : 0 < v) (hLa : 0 < 1 / (1 + a) - u) (hLb : 0 < 1 / (1 + b) - v)
    (hetab : eta * b < 1)
    (hequal : wordValue [(.isolate, a), (.universal, u), (.isolate, T0 - a - u)] 1 1 =
      wordValue [(.isolate, b), (.universal, v), (.isolate, T0 - b - v)] 1 1) :
    ∃ P : ℝ, 0 < P ∧
      wordValue [(.isolate, b), (.universal, v), (.isolate, T0 - b - v)] (-eta) 1 -
        wordValue [(.isolate, a), (.universal, u), (.isolate, T0 - a - u)] (-eta) 1 =
        P * crossingZ 1 eta a u b v := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hetaa : eta * a < 1 := by nlinarith
  have hEa : 0 < 1 + -eta * a := by linarith
  have hEb : 0 < 1 + -eta * b := by linarith
  have hA0 : 0 < 1 + 1 * a := by linarith
  have hB0 : 0 < 1 + 1 * b := by linarith
  have hLa0 : 0 < 1 / (1 + 1 * a) - 1 * u := by simpa only [one_mul] using hLa
  have hLb0 : 0 < 1 / (1 + 1 * b) - 1 * v := by simpa only [one_mul] using hLb
  have hden0 : 0 < a + b + 1 * a * b := by positivity
  have hden1 : 0 < a + b + -eta * a * b := by nlinarith
  have hLa1 : 0 < 1 / (1 + -eta * a) - -eta * u := by
    have : 0 < 1 / (1 + -eta * a) := by positivity
    nlinarith
  have hLb1 : 0 < 1 / (1 + -eta * b) - -eta * v := by
    have : 0 < 1 / (1 + -eta * b) := by positivity
    nlinarith
  rw [IUI_wordValue a u _ 1 hA0.ne', IUI_wordValue b v _ 1 hB0.ne'] at hequal
  rw [IUI_wordValue a u _ (-eta) hEa.ne', IUI_wordValue b v _ (-eta) hEb.ne']
  obtain ⟨hr0, hdiff⟩ := value_difference_crossing a u b v 1 (-eta) T0 ha hab hu hv one_ne_zero
    hA0 hB0 hden0 hLa0 hLb0 (by linarith) hEa.ne' hEb.ne' hden1.ne' hLa1.ne' hLb1.ne'
  have hsign := crossing_sign_identity 1 eta a u b v (by norm_num) hu.ne' hv.ne'
  set Da := 1 / (1 + -eta * a) with hDa
  set Db := 1 / (1 + -eta * b) with hDb
  set La := Da - -eta * u
  set Lb := Db - -eta * v
  set r0 := (b + v - a - u) / (b - a)
  set Z := crossingZ 1 eta a u b v
  set d0 := a + b + 1 * a * b
  set d1 := a + b + -eta * a * b
  have hX : (crossingH a u b v (-eta) - crossingH a u b v 1) * (d0 * d1) =
      (1 + eta) * u * v * Z := by
    simp only [crossingH]
    rw [div_sub_div _ _ hden1.ne' hden0.ne']
    have e1 : a + b - 1 * eta * a * b = d1 := by simp only [d1]; ring
    have e2 : -1 * eta = -eta := by ring
    rw [e1, e2, one_mul] at hsign
    field_simp
    linear_combination hsign
  have hDa1 : 1 ≤ Da := by
    rw [hDa, le_div_iff₀ hEa]; nlinarith
  have hDb1 : 1 < Db := by
    rw [hDb, lt_div_iff₀ hEb]; nlinarith
  have hDD : 1 < Da * Db := by nlinarith
  have hW : 0 < -eta * (1 - Da * Db) := by nlinarith [mul_pos heta (sub_pos.mpr hDD)]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hLL : 0 < La * Lb := mul_pos hLa1 hLb1
  have hdd : 0 < d0 * d1 := mul_pos hden0 hden1
  refine ⟨-eta * (1 - Da * Db) * (b - a) * r0 * ((1 + eta) * u * v) / (La * Lb * (d0 * d1)),
    ?_, ?_⟩
  · have : 0 < (1 + eta) * u * v := by positivity
    positivity
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_pos hLL hdd).ne']
    linear_combination (d0 * d1) * hdiff + (-eta * (1 - Da * Db) * (b - a) * r0) * hX

/-- The reciprocal value of the three-run word `U(a)I(u)U(c)` at `z`, written with `w = -z`:
`1/Y = 1/(1/(1+wa) - wu) + wc`, provided the runs stay feasible. -/
lemma UIU_wordValue (a u c z : ℝ) (hL : 1 / (1 + -z * a) - -z * u ≠ 0)
    (hY : 1 / (1 / (1 + -z * a) - -z * u) + -z * c ≠ 0) :
    wordValue [(.universal, a), (.isolate, u), (.universal, c)] z 1 =
      1 / (1 / (1 / (1 + -z * a) - -z * u) + -z * c) := by
  simp only [wordValue, runValue]
  have e1 : 1 / (1 - z * a * 1) = 1 / (1 + -z * a) := by ring_nf
  rw [e1]
  set y := 1 / (1 + -z * a) + z * u with hy
  have hL' : y ≠ 0 := by
    rw [hy]; convert hL using 1; ring
  have e2 : 1 / (1 / (1 + -z * a) - -z * u) = 1 / y := by rw [hy]; ring_nf
  rw [e2] at hY ⊢
  have hden : 1 - z * c * y ≠ 0 := by
    intro h0
    apply hY
    field_simp
    linear_combination h0
  field_simp
  ring

/-- **The cost sign for UIU** (§§7.3–7.4, `epsilon = -1`): two UIU words of the same total mass
and equal value at `z = 1` differ at `z = -eta` by a positive multiple of `crossingZ (-1)`. -/
lemma UIU_cost_sign (eta a u b v T0 : ℝ) (heta : 0 < eta) (ha : 0 ≤ a) (hab : a < b)
    (hb1 : b < 1) (hu : 0 < u) (hv : 0 < v) (hYa : 0 < 1 / (1 / (1 + -1 * a) - -1 * u) +
      -1 * (T0 - a - u)) (hYb : 0 < 1 / (1 / (1 + -1 * b) - -1 * v) + -1 * (T0 - b - v))
    (hLa : 0 < 1 / (1 + eta * a) - eta * u) (hLb : 0 < 1 / (1 + eta * b) - eta * v)
    (hYa' : 0 < 1 / (1 / (1 + eta * a) - eta * u) + eta * (T0 - a - u))
    (hYb' : 0 < 1 / (1 / (1 + eta * b) - eta * v) + eta * (T0 - b - v))
    (hequal : wordValue [(.universal, a), (.isolate, u), (.universal, T0 - a - u)] 1 1 =
      wordValue [(.universal, b), (.isolate, v), (.universal, T0 - b - v)] 1 1) :
    ∃ P : ℝ, 0 < P ∧
      wordValue [(.universal, b), (.isolate, v), (.universal, T0 - b - v)] (-eta) 1 -
        wordValue [(.universal, a), (.isolate, u), (.universal, T0 - a - u)] (-eta) 1 =
        P * crossingZ (-1) eta a u b v := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hA0 : 0 < 1 + -1 * a := by linarith
  have hB0 : 0 < 1 + -1 * b := by linarith
  have hLa0 : 0 < 1 / (1 + -1 * a) - -1 * u := by
    have : 0 < 1 / (1 + -1 * a) := by positivity
    linarith
  have hLb0 : 0 < 1 / (1 + -1 * b) - -1 * v := by
    have : 0 < 1 / (1 + -1 * b) := by positivity
    linarith
  have hden0 : 0 < a + b + -1 * a * b := by nlinarith
  have hEa : 0 < 1 + eta * a := by positivity
  have hEb : 0 < 1 + eta * b := by positivity
  have hden1 : 0 < a + b + eta * a * b := by positivity
  have hze : ∀ x : ℝ, - -eta * x = eta * x := fun x => by ring
  have hwv : ∀ c d t : ℝ, 0 < 1 + -1 * c → 0 < 1 / (1 + -1 * c) - -1 * d →
      0 < 1 / (1 / (1 + -1 * c) - -1 * d) + -1 * t →
      wordValue [(.universal, c), (.isolate, d), (.universal, t)] 1 1 =
        1 / (1 / (1 / (1 + -1 * c) - -1 * d) + -1 * t) := by
    intro c d t h1 h2 h3
    have := UIU_wordValue c d t 1 (by simpa using h2.ne') (by simpa using h3.ne')
    simpa using this
  have hwe : ∀ c d t : ℝ, 0 < 1 + eta * c → 0 < 1 / (1 + eta * c) - eta * d →
      0 < 1 / (1 / (1 + eta * c) - eta * d) + eta * t →
      wordValue [(.universal, c), (.isolate, d), (.universal, t)] (-eta) 1 =
        1 / (1 / (1 / (1 + eta * c) - eta * d) + eta * t) := by
    intro c d t h1 h2 h3
    have := UIU_wordValue c d t (-eta) (by rw [hze, hze]; exact h2.ne')
      (by rw [hze, hze, hze]; exact h3.ne')
    rw [hze, hze, hze] at this
    exact this
  rw [hwv a u _ hA0 hLa0 hYa, hwv b v _ hB0 hLb0 hYb] at hequal
  rw [hwe a u _ hEa hLa hYa', hwe b v _ hEb hLb hYb']
  have hequal' : 1 / (1 / (1 + -1 * b) - -1 * v) + -1 * (T0 - b - v) =
      1 / (1 / (1 + -1 * a) - -1 * u) + -1 * (T0 - a - u) := by
    have := congrArg (fun x : ℝ => 1 / x) hequal
    simp only [one_div_one_div] at this
    exact this.symm
  obtain ⟨hr0, hdiff⟩ := value_difference_crossing a u b v (-1) eta T0 ha hab hu hv
    (by norm_num) hA0 hB0 hden0 hLa0 hLb0 hequal' hEa.ne' hEb.ne' hden1.ne' hLa.ne' hLb.ne'
  have hsign := crossing_sign_identity (-1) eta a u b v (by norm_num) hu.ne' hv.ne'
  set Da := 1 / (1 + eta * a) with hDa
  set Db := 1 / (1 + eta * b) with hDb
  set La := Da - eta * u
  set Lb := Db - eta * v
  set r0 := (b + v - a - u) / (b - a)
  set Z := crossingZ (-1) eta a u b v
  set d0 := a + b + -1 * a * b
  set d1 := a + b + eta * a * b
  set Ya := 1 / La + eta * (T0 - a - u)
  set Yb := 1 / Lb + eta * (T0 - b - v)
  have hX : (crossingH a u b v eta - crossingH a u b v (-1)) * (d0 * d1) =
      -((1 + eta) * u * v * Z) := by
    simp only [crossingH]
    rw [div_sub_div _ _ hden1.ne' hden0.ne']
    have e1 : a + b - -1 * eta * a * b = d1 := by simp only [d1]; ring
    have e2 : - -1 * eta = eta := by ring
    rw [e1, e2] at hsign
    field_simp
    linear_combination -hsign
  have hDa1 : Da ≤ 1 := by
    rw [hDa, div_le_iff₀ hEa]; nlinarith
  have hDb1 : Db < 1 := by
    rw [hDb, div_lt_iff₀ hEb]; nlinarith
  have hDa0 : 0 < Da := by positivity
  have hDb0 : 0 < Db := by positivity
  have hW : 0 < eta * (1 - Da * Db) := by
    have : Da * Db < 1 := by nlinarith
    exact mul_pos heta (by linarith)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hLL : 0 < La * Lb := mul_pos hLa hLb
  have hdd : 0 < d0 * d1 := mul_pos hden0 hden1
  have hYY : 0 < Ya * Yb := mul_pos hYa' hYb'
  refine ⟨eta * (1 - Da * Db) * (b - a) * r0 * ((1 + eta) * u * v) /
    (La * Lb * (d0 * d1) * (Ya * Yb)), ?_, ?_⟩
  · have : 0 < (1 + eta) * u * v := by positivity
    positivity
  · have hsub : 1 / Yb - 1 / Ya = (Ya - Yb) / (Ya * Yb) := by
      field_simp
    rw [div_mul_eq_mul_div, eq_div_iff (mul_pos (mul_pos hLL hdd) hYY).ne', hsub]
    have hYdiff : La * Lb * (Ya - Yb) = -(eta * (1 - Da * Db) * (b - a) * r0 *
        (crossingH a u b v eta - crossingH a u b v (-1))) := by
      linear_combination -hdiff
    field_simp
    linear_combination (d0 * d1) * hYdiff - (eta * (1 - Da * Db) * (b - a) * r0) * hX

end NLA.SP08.Proof

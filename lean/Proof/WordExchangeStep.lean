/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ExchangeUIU
public import Proof.WordCostSign
public import Proof.WordEndpoints

/-! The three-run exchange step of the word lemma (§§7.2, 7.5): an alternating three-run prefix
is replaced by a two-run word of the same mass and value at `z = 1`, with no larger value at
`z = -eta`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- The value at `z = 1` of `I(a)U(u)I(c)`: `1 + (a+u+c) + G(a,u)`. -/
lemma IUI_value_one (a u c : ℝ) (hden : 0 < 1 - u * (1 + a)) :
    wordValue [(.isolate, a), (.universal, u), (.isolate, c)] 1 1 =
      1 + (a + u + c) + joinRunF 1 a u := by
  have h := join_run_resolvent 1 a u (by nlinarith)
  simp only [wordValue] at h ⊢
  simp only [runValue] at h ⊢
  linarith

/-- The pressure of `I(a)U(u)` lies below that of any clique of larger mass `T < 1`
(`(a+u)^2 den - num (1-a-u) = a^2`). -/
lemma IUI_pressure_capacity (a u T : ℝ) (ha : 0 ≤ a) (hu : 0 < u) (hau : a + u < T)
    (hT1 : T < 1) (hden : 0 < 1 - u * (1 + a)) : joinRunF 1 a u < T ^ 2 / (1 - T) := by
  have h1 : joinRunF 1 a u ≤ (a + u) ^ 2 / (1 - (a + u)) := by
    unfold joinRunF
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [sq_nonneg a]
  have h2 := clique_pressure_strict_mono (a + u) T (by linarith) hau hT1
  linarith

/-- `G(a, ·)` increases on the feasible range. -/
lemma joinRunF_one_strict_mono (a u x : ℝ) (ha : 0 ≤ a) (hu : 0 < u) (hux : u < x)
    (hdx : 0 < 1 - x * (1 + a)) : joinRunF 1 a u < joinRunF 1 a x := by
  have hdu : 0 < 1 - u * (1 + a) := by nlinarith
  unfold joinRunF
  rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have hnu : 0 < u * (u + 2 * a + 1 * a * (u + a)) := by positivity
  have hnx : u * (u + 2 * a + 1 * a * (u + a)) < x * (x + 2 * a + 1 * a * (x + a)) := by
    have hb : 0 < (1 + a) * (x + u) + 2 * a + a ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr hux) hb]
  have hd : 1 - 1 * x - 1 ^ 2 * x * a < 1 - 1 * u - 1 ^ 2 * u * a := by nlinarith
  have hx0 : 0 < x * (x + 2 * a + 1 * a * (x + a)) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hd hx0, mul_lt_mul_of_pos_right hnx (by nlinarith :
    (0 : ℝ) < 1 - 1 * x - 1 ^ 2 * x * a)]

/-- §7.2 for IUI: the join endpoint `I(T-v)U(v)` of the same pressure has `v < T - a`. -/
lemma IUI_join_order (T G a u v : ℝ) (ha : 0 < a) (hu : 0 < u) (hau : a + u < T)
    (hG : joinRunF 1 a u = G) (hG0 : 0 < G)
    (hcap : T < 1 → G < T ^ 2 / (1 - T)) (hvT : v < T) (hv1 : v < 1)
    (hvden : 0 < 1 - v * (1 + T - v)) (hvG : joinRunF 1 (T - v) v = G) : v < T - a := by
  have hT : 0 < T := by linarith
  by_contra hcon
  push Not at hcon
  have hpv : joinPressurePolynomial T G v = 0 := by
    rw [join_run_pressure_total, div_eq_iff (by nlinarith)] at hvG
    unfold joinPressurePolynomial
    linarith
  have hpm := joinPressure_upper_negative T G hT hG0 hcap
  have hpx : joinPressurePolynomial T G (T - a) < 0 := by
    unfold joinPressurePolynomial
    have hnum : 0 < (T - a) * (T * (2 + T) - (1 + T) * (T - a)) := by
      have : 0 < T - a := by linarith
      have : 0 < T * (2 + T) - (1 + T) * (T - a) := by nlinarith
      positivity
    rcases le_or_gt (1 - (T - a) * (1 + a)) 0 with hd | hd
    · have e : 1 - (1 + T) * (T - a) + (T - a) ^ 2 = 1 - (T - a) * (1 + a) := by ring
      rw [e]
      nlinarith
    · have hlt := joinRunF_one_strict_mono a u (T - a) ha.le hu (by linarith) hd
      rw [hG] at hlt
      unfold joinRunF at hlt
      rw [lt_div_iff₀ (by nlinarith)] at hlt
      nlinarith
  set m := min T 1 with hm
  have hvm : v < m := lt_min hvT hv1
  have key : (m - (T - a)) * joinPressurePolynomial T G v -
      (m - v) * joinPressurePolynomial T G (T - a) - (v - (T - a)) * joinPressurePolynomial T G m =
      -(G + 1 + T) * (m - (T - a)) * (v - (T - a)) * (m - v) := by
    unfold joinPressurePolynomial; ring
  rw [hpv] at key
  have h1 : 0 < m - v := by linarith
  have h2 : 0 ≤ v - (T - a) := by linarith
  have h3 : 0 < m - (T - a) := by linarith
  have h4 : 0 ≤ (G + 1 + T) * (m - (T - a)) * (v - (T - a)) * (m - v) := by positivity
  nlinarith [mul_pos h1 (neg_pos.mpr hpx), mul_nonneg h2 (neg_pos.mpr hpm).le]

/-- **The IUI exchange step** (§§7.2, 7.5): `I(a)U(u)I(T-a-u)` with `a, u, T-a-u > 0` is replaced
by a clique endpoint `I(0)U(v)I(T-v)` or a join endpoint `I(b)U(v)` with `b + v = T`, of the same
value at `z = 1` and no larger value at `z = -eta`. -/
lemma IUI_exchange_step (eta a u T : ℝ) (heta : 0 < eta ∧ eta < 1) (ha : 0 < a) (hu : 0 < u)
    (hau : a + u < T) (hden : 0 < 1 - u * (1 + a)) (hbudget : eta * T < 1) :
    ∃ b v : ℝ, 0 ≤ b ∧ 0 < v ∧ b + v ≤ T ∧ (b = 0 ∨ b + v = T) ∧ 0 < 1 - v * (1 + b) ∧
      wordValue [(.isolate, b), (.universal, v), (.isolate, T - b - v)] 1 1 =
        wordValue [(.isolate, a), (.universal, u), (.isolate, T - a - u)] 1 1 ∧
      wordValue [(.isolate, b), (.universal, v), (.isolate, T - b - v)] (-eta) 1 ≤
        wordValue [(.isolate, a), (.universal, u), (.isolate, T - a - u)] (-eta) 1 := by
  have hT : 0 < T := by linarith
  have hL : ∀ x y : ℝ, 0 ≤ x → 0 < 1 - y * (1 + x) → 0 < 1 / (1 + x) - y := by
    intro x y hx hy
    have e : 1 / (1 + x) - y = (1 - y * (1 + x)) / (1 + x) := by field_simp
    rw [e]; exact div_pos hy (by linarith)
  set G := joinRunF 1 a u with hGdef
  have hG0 : 0 < G := by
    rw [hGdef]; unfold joinRunF
    exact div_pos (by positivity) (by nlinarith)
  have hcap : T < 1 → G < T ^ 2 / (1 - T) := fun h =>
    IUI_pressure_capacity a u T ha.le hu hau h hden
  obtain ⟨u0, ⟨hu00, hu0T, hu01, hu0G⟩, -⟩ := clique_pressure_endpoint T G hT hG0 hcap
  obtain ⟨v, ⟨hv0, hvT, hv1, hvden, hvG⟩, -⟩ := join_pressure_endpoint T G hT hG0 hcap
  have hvord := IUI_join_order T G a u v ha hu hau hGdef.symm hG0 hcap hvT hv1 hvden hvG
  have hval : wordValue [(.isolate, a), (.universal, u), (.isolate, T - a - u)] 1 1 =
      1 + T + G := by
    rw [IUI_value_one a u _ hden]; ring
  have hden0 : 0 < 1 - u0 * (1 + 0) := by linarith
  have hval0 : wordValue [(.isolate, 0), (.universal, u0), (.isolate, T - 0 - u0)] 1 1 =
      1 + T + G := by
    rw [IUI_value_one 0 u0 _ hden0]
    have hj : joinRunF 1 0 u0 = G := by
      rw [← hu0G]; unfold joinRunF; congr 1 <;> ring
    rw [hj]; ring
  by_cases hcmp : wordValue [(.isolate, 0), (.universal, u0), (.isolate, T - 0 - u0)] (-eta) 1 ≤
      wordValue [(.isolate, a), (.universal, u), (.isolate, T - a - u)] (-eta) 1
  · exact ⟨0, u0, le_rfl, hu00, by linarith, Or.inl rfl, hden0, by rw [hval0, hval], hcmp⟩
  · push Not at hcmp
    have hetaa : eta * a < 1 := by nlinarith
    obtain ⟨P, hP, hPeq⟩ := IUI_cost_sign eta 0 u0 a u T heta.1 le_rfl ha hu00 hu
      (hL 0 u0 le_rfl hden0) (hL a u ha.le hden) hetaa (by rw [hval0, hval])
    have hZ0 : crossingZ 1 eta 0 u0 a u < 0 := by
      have : P * crossingZ 1 eta 0 u0 a u < 0 := by rw [← hPeq]; linarith
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hP.le hc]
    have hrec := zero_boundary_crossing_reciprocal 1 eta a u u0 ha hZ0
    have hendpoint : u0 < a / (1 + (1 - eta) * a) := by
      have h := mul_lt_mul_of_pos_left hrec (mul_pos ha hu00)
      have e1 : a * u0 * (1 / a + 1 * (1 - eta)) = u0 * (1 + (1 - eta) * a) := by
        field_simp
      have e2 : a * u0 * (1 / u0) = a := by field_simp
      rw [e1, e2] at h
      rw [lt_div_iff₀ (by nlinarith)]
      linarith
    set b := T - v with hb
    have hab : a < b := by linarith
    have hvden' : 0 < 1 - v * (1 + b) := by
      have e : 1 - v * (1 + b) = 1 - v * (1 + T - v) := by rw [hb]; ring
      rw [e]; exact hvden
    have hpress : joinRunF 1 a u = joinRunF 1 b v := by rw [hvG]
    have hspacing := IUI_equal_pressure_spacing a u b v ha hab hu hv0 hden hvden' hpress
    have hZ := crossingZ_IUI_negative_of_pressure eta a u b v u0 heta ha hab hu hv0 hu00 hetaa
      hden hendpoint (by rw [hu0G]) hspacing.le
    have hvalb : wordValue [(.isolate, b), (.universal, v), (.isolate, T - b - v)] 1 1 =
        1 + T + G := by
      rw [IUI_value_one b v _ hvden', hvG]; ring
    have hetab : eta * b < 1 := by nlinarith
    obtain ⟨P', hP', hP'eq⟩ := IUI_cost_sign eta a u b v T heta.1 ha.le hab hu hv0
      (hL a u ha.le hden) (hL b v (by linarith) hvden') hetab (by rw [hval, hvalb])
    refine ⟨b, v, by linarith, hv0, by linarith, Or.inr (by ring), hvden',
      by rw [hvalb, hval], ?_⟩
    have : P' * crossingZ 1 eta a u b v < 0 := mul_neg_of_pos_of_neg hP' hZ
    linarith

/-- The value at `z = 1` of `U(a)I(u)U(c)`: `y/(1 - c y)` with `y = 1/(1-a) + u`. -/
lemma UIU_value_one (a u c : ℝ) :
    wordValue [(.universal, a), (.isolate, u), (.universal, c)] 1 1 =
      (1 / (1 - a) + u) / (1 - c * (1 / (1 - a) + u)) := by
  simp only [wordValue, runValue]
  ring_nf

/-- **The UIU exchange step** (§§7.2, 7.5): `U(a)I(u)U(T-a-u)` with `a, u, T-a-u > 0`, `a < 1`
and a feasible last run is replaced by a join endpoint `U(0)I(u0)U(T-u0)` or a clique endpoint
`U(b)I(T-b)`, of the same value at `z = 1` and no larger value at `z = -eta`. -/
lemma UIU_exchange_step (eta a u T : ℝ) (heta : 0 < eta ∧ eta < 1) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 < u) (hau : a + u < T) (hfeas : 0 < 1 - (T - a - u) * (1 / (1 - a) + u))
    (hbudget : eta * T < 1) :
    ∃ b v : ℝ, 0 ≤ b ∧ 0 ≤ v ∧ b + v ≤ T ∧ (b = 0 ∨ b + v = T) ∧ b < 1 ∧
      0 < 1 - (T - b - v) * (1 / (1 - b) + v) ∧
      wordValue [(.universal, b), (.isolate, v), (.universal, T - b - v)] 1 1 =
        wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1 ∧
      wordValue [(.universal, b), (.isolate, v), (.universal, T - b - v)] (-eta) 1 ≤
        wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] (-eta) 1 := by
  have hT : 0 < T := by linarith
  have h1a : 0 < 1 - a := by linarith
  set c := T - a - u with hc
  have hc0 : 0 < c := by linarith
  set y := 1 / (1 - a) + u with hy
  have hy1 : 1 < y := by
    have : 1 ≤ 1 / (1 - a) := by rw [le_div_iff₀ h1a]; linarith
    linarith
  set G := wordValue [(.universal, a), (.isolate, u), (.universal, c)] 1 1 - 1 - T with hGdef
  have hval : wordValue [(.universal, a), (.isolate, u), (.universal, c)] 1 1 = 1 + T + G := by
    rw [hGdef]; ring
  have hY : wordValue [(.universal, a), (.isolate, u), (.universal, c)] 1 1 = y / (1 - c * y) := by
    rw [UIU_value_one]
  -- the first clique: `G > a^2/(1-a)`
  have hGa : a ^ 2 / (1 - a) < G := by
    have e : 1 / (1 - a) = 1 + a + a ^ 2 / (1 - a) := by field_simp; ring
    have hgt : y + c < y / (1 - c * y) := by
      rw [lt_div_iff₀ hfeas]
      nlinarith [mul_pos hc0 (by nlinarith : (0 : ℝ) < y ^ 2 + c * y - 1)]
    rw [hGdef, hY]
    have : y = 1 + a + a ^ 2 / (1 - a) + u := by rw [hy, e]
    linarith
  have hG0 : 0 < G := lt_of_le_of_lt (by positivity) hGa
  -- capacity: `G < T^2/(1-T)` when `T < 1`
  have hcap : T < 1 → G < T ^ 2 / (1 - T) := by
    intro hT1
    have h1T : 0 < 1 - T := by linarith
    have hlt : y / (1 - c * y) < 1 / (1 - T) := by
      rw [div_lt_div_iff₀ hfeas h1T]
      have hy' : y * (1 - a) = 1 + u * (1 - a) := by rw [hy]; field_simp
      have hk : (1 - a) * (1 - a - u) < 1 := by nlinarith
      have hmain : y * (1 - a - u) < 1 := by
        have : y * (1 - a - u) * (1 - a) < 1 * (1 - a) := by
          have e2 : y * (1 - a - u) * (1 - a) = (1 + u * (1 - a)) * (1 - a - u) := by
            rw [← hy']; ring
          rw [e2]; nlinarith
        exact lt_of_mul_lt_mul_right this h1a.le
      have e3 : T - c = a + u := by rw [hc]; ring
      nlinarith
    have e4 : 1 / (1 - T) = 1 + T + T ^ 2 / (1 - T) := by field_simp; ring
    rw [hGdef, hY]
    linarith
  obtain ⟨b, ⟨hb0, hbT, hb1, hbG⟩, -⟩ := clique_pressure_endpoint T G hT hG0 hcap
  obtain ⟨w, ⟨hw0, hwT, hw1, hwden, hwG⟩, -⟩ := join_pressure_endpoint T G hT hG0 hcap
  have hab : a < b := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with hlt | heq
    · have := clique_pressure_strict_mono b a hb0.le hlt ha1
      linarith
    · rw [heq] at hbG
      linarith
  have hLeta : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → eta * (x + z) < 1 → 0 < 1 / (1 + eta * x) - eta * z := by
    intro x z hx hz hb
    have hex : 0 ≤ eta * x := mul_nonneg heta.1.le hx
    have hez : 0 ≤ eta * z := mul_nonneg heta.1.le hz
    have e : 1 / (1 + eta * x) - eta * z = (1 - eta * z * (1 + eta * x)) / (1 + eta * x) := by
      field_simp
    rw [e]
    apply div_pos _ (by linarith)
    nlinarith
  have hYneg : ∀ x z t : ℝ, x < 1 → 0 ≤ z → 0 < 1 - t * (1 / (1 - x) + z) →
      0 < 1 / (1 / (1 + -1 * x) - -1 * z) + -1 * t := by
    intro x z t hx hz ht
    have hq : 0 < 1 / (1 - x) + z := by
      have : 0 < 1 / (1 - x) := by apply div_pos one_pos; linarith
      linarith
    have e : 1 / (1 / (1 + -1 * x) - -1 * z) + -1 * t = (1 - t * (1 / (1 - x) + z)) /
        (1 / (1 - x) + z) := by
      rw [show 1 + -1 * x = 1 - x by ring, show 1 / (1 - x) - -1 * z = 1 / (1 - x) + z by ring]
      field_simp
      ring
    rw [e]; exact div_pos ht hq
  have hYeta : ∀ x z t : ℝ, 0 ≤ t → 0 < 1 / (1 + eta * x) - eta * z →
      0 < 1 / (1 / (1 + eta * x) - eta * z) + eta * t := by
    intro x z t ht hq
    have : 0 ≤ eta * t := mul_nonneg heta.1.le ht
    have : 0 < 1 / (1 / (1 + eta * x) - eta * z) := by positivity
    linarith
  set v := T - b with hv
  have hv0 : 0 < v := by linarith
  set u0 := T - w with hu0
  have hu00 : 0 < u0 := by linarith
  have hvalb : wordValue [(.universal, b), (.isolate, v), (.universal, T - b - v)] 1 1 =
      1 + T + G := by
    rw [show T - b - v = 0 by rw [hv]; ring, ← hbG]
    have e : wordValue [(.universal, b), (.isolate, v), (.universal, 0)] 1 1 =
        1 / (1 - b) + v := by
      simp only [wordValue, runValue]; ring
    have h1b : 1 - b ≠ 0 := by linarith
    rw [e, hv]
    field_simp
    ring
  have hvalw : wordValue [(.universal, 0), (.isolate, u0), (.universal, T - 0 - u0)] 1 1 =
      1 + T + G := by
    have hjr := join_run_resolvent 1 u0 w (by rw [hu0]; nlinarith)
    rw [hwG] at hjr
    rw [show T - 0 - u0 = w by rw [hu0]; ring]
    have h1 : runValue .universal 0 1 1 = 1 := by simp [runValue]
    simp only [wordValue]
    rw [h1]
    have : u0 + w = T := by rw [hu0]; ring
    linarith
  have hfw : 0 < 1 - (T - 0 - u0) * (1 / (1 - 0) + u0) := by
    rw [show T - 0 - u0 = w by rw [hu0]; ring, show 1 / (1 - (0 : ℝ)) + u0 = 1 + T - w by
      rw [hu0]; ring]
    exact hwden
  by_cases hcmp :
      wordValue [(.universal, 0), (.isolate, u0), (.universal, T - 0 - u0)] (-eta) 1 ≤
        wordValue [(.universal, a), (.isolate, u), (.universal, c)] (-eta) 1
  · exact ⟨0, u0, le_rfl, hu00.le, by linarith, Or.inl rfl, by norm_num, hfw,
      by rw [hvalw, hval], hcmp⟩
  · push Not at hcmp
    have hequal0 : wordValue [(.universal, 0), (.isolate, u0), (.universal, T - 0 - u0)] 1 1 =
        wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1 := by
      rw [hvalw, ← hc, hval]
    have hequal1 : wordValue [(.universal, a), (.isolate, u), (.universal, T - a - u)] 1 1 =
        wordValue [(.universal, b), (.isolate, v), (.universal, T - b - v)] 1 1 := by
      rw [hvalb, ← hc, hval]
    have hLa := hLeta a u ha.le hu.le (by nlinarith)
    have hu0b : eta * (0 + u0) < 1 := by nlinarith
    obtain ⟨P, hP, hPeq⟩ := UIU_cost_sign eta 0 u0 a u T heta.1 le_rfl ha ha1 hu00 hu
      (hYneg 0 u0 _ (by norm_num) hu00.le hfw) (hYneg a u _ ha1 hu.le hfeas)
      (hLeta 0 u0 le_rfl hu00.le hu0b) hLa
      (hYeta 0 u0 _ (by linarith) (hLeta 0 u0 le_rfl hu00.le hu0b))
      (hYeta a u _ hc0.le hLa) hequal0
    have hzero : crossingZ (-1) eta 0 u0 a u < 0 := by
      have : P * crossingZ (-1) eta 0 u0 a u < 0 := by rw [← hPeq]; linarith
      by_contra hcz
      push Not at hcz
      nlinarith [mul_nonneg hP.le hcz]
    have hZ := crossingZ_UIU_from_equal_pressure T eta a u b v u0 heta ha hab hb1 hu hv0 hu00
      hequal0 hequal1 hzero
    have hfb : 0 < 1 - (T - b - v) * (1 / (1 - b) + v) := by
      rw [show T - b - v = 0 by rw [hv]; ring]; norm_num
    have hbv : b + v = T := by rw [hv]; ring
    have hLb := hLeta b v hb0.le hv0.le (by rw [hbv]; exact hbudget)
    have hT0 : T - b - v = 0 := by rw [hv]; ring
    have hYa1 : 0 < 1 / (1 / (1 + -1 * a) - -1 * u) + -1 * (T - a - u) :=
      hYneg a u (T - a - u) ha1 hu.le hfeas
    have hYb1 : 0 < 1 / (1 / (1 + -1 * b) - -1 * v) + -1 * (T - b - v) :=
      hYneg b v (T - b - v) hb1 hv0.le hfb
    have hYa2 : 0 < 1 / (1 / (1 + eta * a) - eta * u) + eta * (T - a - u) :=
      hYeta a u (T - a - u) hc0.le hLa
    have hYb2 : 0 < 1 / (1 / (1 + eta * b) - eta * v) + eta * (T - b - v) :=
      hYeta b v (T - b - v) hT0.symm.le hLb
    obtain ⟨P', hP', hP'eq⟩ := UIU_cost_sign eta a u b v T heta.1 ha.le hab hb1 hu hv0
      hYa1 hYb1 hLa hLb hYa2 hYb2 hequal1
    refine ⟨b, v, hb0.le, hv0.le, by linarith, Or.inr (by ring), hb1, hfb,
      hequal1.symm.trans (by rw [← hc]), ?_⟩
    have : P' * crossingZ (-1) eta a u b v < 0 := mul_neg_of_pos_of_neg hP' hZ
    linarith

end NLA.SP08.Proof

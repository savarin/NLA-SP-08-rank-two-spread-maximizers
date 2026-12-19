/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ExchangeSpacing
public import Proof.CliquePressure

/-! Scalar facts about the initial join `I(B)U(v)` of the join branch (§§8.2–8.4, 8.7–8.9).
`G = v[B(2+B) + v(1+B)]/(1 - v(1+B))` is its pressure and
`K = v[B(2-eta B) + v(1-eta B)]/(1 + eta v(1-eta B))` its cost, both from (D7.1);
`C = 1 + (1-eta)B`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- (D8.1): at the join `I(B)U(v)` with clique pressure below the threshold `B/C`,
`v · D < B`, and `D ≥ 2`, so `v < B/2`. -/
lemma join_v_upper (B v G eta : ℝ) (hB : 0 < B) (hv : 0 < v) (heta : 0 < eta)
    (heta1 : eta < 1) (hetaB : eta * B < 1) (hden : 0 < 1 - v * (1 + B))
    (hG : G * (1 - v * (1 + B)) = v * (B * (2 + B) + v * (1 + B)))
    (hGlt : G < B ^ 2 / ((1 + (1 - eta) * B) * (1 - eta * B))) :
    v * ((2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) + B * (1 + B)) < B ∧
      v < B / 2 := by
  have hC : 0 < 1 + (1 - eta) * B := by nlinarith
  have hE : 0 < 1 - eta * B := by linarith
  have hCE : 0 < (1 + (1 - eta) * B) * (1 - eta * B) := mul_pos hC hE
  have h1 : v * (B * (2 + B)) < G * (1 - v * (1 + B)) := by
    rw [hG]; nlinarith [mul_pos hv hv]
  have h2 : G * (1 - v * (1 + B)) <
      B ^ 2 / ((1 + (1 - eta) * B) * (1 - eta * B)) * (1 - v * (1 + B)) :=
    mul_lt_mul_of_pos_right hGlt hden
  have h3 : v * (B * (2 + B)) * ((1 + (1 - eta) * B) * (1 - eta * B)) <
      B ^ 2 * (1 - v * (1 + B)) := by
    have := lt_trans h1 h2
    rw [div_mul_eq_mul_div, lt_div_iff₀ hCE] at this
    exact this
  have hmain : v * ((2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) + B * (1 + B)) < B := by
    have h4 : B * (v * ((2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) + B * (1 + B))) <
        B * B := by nlinarith
    exact lt_of_mul_lt_mul_left h4 hB.le
  refine ⟨hmain, ?_⟩
  have hD : 2 ≤ (2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) + B * (1 + B) := by
    rcases le_total B 1 with hB1 | hB1
    · have hc1 : 1 ≤ 1 + (1 - eta) * B := by nlinarith
      have he1 : 1 - B ≤ 1 - eta * B := by nlinarith
      have : (2 + B) * (1 - B) ≤ (2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) := by
        have h5 : 0 ≤ 1 - B := by linarith
        calc (2 + B) * (1 - B) = (2 + B) * 1 * (1 - B) := by ring
          _ ≤ (2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by linarith)) he1 h5
            exact mul_nonneg (by linarith) hC.le
      nlinarith
    · have : 0 < (2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) := by positivity
      nlinarith
  nlinarith

/-- §8.2: at equal pressure `G(B,v) = G_b`, a join cost below the clique cost forces the clique
mass below the threshold `B/C`, `C = 1 + (1-eta)B`. -/
lemma join_clique_threshold (B v b eta : ℝ) (hB : 0 < B) (hv : 0 < v) (hb : 0 < b)
    (hb1 : b < 1) (heta : 0 ≤ eta)
    (hG : v * (B * (2 + B) + v * (1 + B)) * (1 - b) = b ^ 2 * (1 - v * (1 + B)))
    (hK : v * (B * (2 - eta * B) + v * (1 - eta * B)) * (1 + eta * b) <
      b ^ 2 * (1 + eta * v * (1 - eta * B))) :
    b * (1 + (1 - eta) * B) < B := by
  have hBb : 0 < B + b := by linarith
  have hR : v * (B + b) < b ^ 2 := by
    by_contra h
    push Not at h
    set v0 := b ^ 2 / (B + b) with hv0def
    have hv0 : v0 * (B + b) = b ^ 2 := by rw [hv0def]; field_simp
    have hv0pos : 0 < v0 := by positivity
    have hvv0 : v0 ≤ v := by
      by_contra h'
      push Not at h'
      nlinarith
    have hRv0 : 0 < v0 * (B * (2 + B) + v0 * (1 + B)) * (1 - b) - b ^ 2 * (1 - v0 * (1 + B)) := by
      have e : (v0 * (B * (2 + B) + v0 * (1 + B)) * (1 - b) - b ^ 2 * (1 - v0 * (1 + B))) *
          (B + b) ^ 2 = B ^ 2 * b ^ 2 * (1 + B) * (1 - b) := by
        rw [hv0def]; field_simp; ring
      have hpos : 0 < B ^ 2 * b ^ 2 * (1 + B) * (1 - b) := by
        have : 0 < 1 - b := by linarith
        positivity
      rw [← e] at hpos
      exact pos_of_mul_pos_left hpos (by positivity)
    have hmono : v0 * (B * (2 + B) + v0 * (1 + B)) * (1 - b) - b ^ 2 * (1 - v0 * (1 + B)) ≤
        v * (B * (2 + B) + v * (1 + B)) * (1 - b) - b ^ 2 * (1 - v * (1 + B)) := by
      have h1b : 0 < 1 - b := by linarith
      have hd : 0 ≤ v - v0 := by linarith
      have : 0 ≤ (v - v0) * ((B * (2 + B)) * (1 - b) + (v + v0) * (1 + B) * (1 - b) +
          b ^ 2 * (1 + B)) := by positivity
      nlinarith
    linarith
  have hid : (1 + B) * (1 - b) * (v * (B * (2 - eta * B) + v * (1 - eta * B)) * (1 + eta * b) -
      b ^ 2 * (1 + eta * v * (1 - eta * B))) =
      (1 + eta) * (v * (B + b) - b ^ 2) * (B - b * (1 + (1 - eta) * B)) := by
    linear_combination (1 - eta * B) * (1 + eta * b) * hG
  have hneg : (1 + eta) * (v * (B + b) - b ^ 2) * (B - b * (1 + (1 - eta) * B)) < 0 := by
    rw [← hid]
    apply mul_neg_of_pos_of_neg
    · have : 0 < 1 - b := by linarith
      positivity
    · linarith
  have hfac : (1 + eta) * (v * (B + b) - b ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have := pos_of_mul_neg_right hneg hfac.le
  linarith

/-- §8.4: the cost-to-pressure ratio of a join below the clique threshold,
`G (1 - eta B) < K (1 + B)`, from the exact identity
`K(1+B) - G(1-eta B) = (1+eta) v (B^2 - G C (1-eta B)) / (1 + eta v (1-eta B))`. -/
lemma join_ratio_lower (B v G eta : ℝ) (hv : 0 < v) (heta : 0 ≤ eta)
    (hden : 0 < 1 - v * (1 + B)) (hDk : 0 < 1 + eta * v * (1 - eta * B))
    (hG : G * (1 - v * (1 + B)) = v * (B * (2 + B) + v * (1 + B)))
    (hGlt : G * ((1 + (1 - eta) * B) * (1 - eta * B)) < B ^ 2) :
    G * (1 - eta * B) <
      v * (B * (2 - eta * B) + v * (1 - eta * B)) / (1 + eta * v * (1 - eta * B)) * (1 + B) := by
  have hkey : v * (B * (2 - eta * B) + v * (1 - eta * B)) * (1 + B) -
      G * (1 - eta * B) * (1 + eta * v * (1 - eta * B)) =
      (1 + eta) * v * (B ^ 2 - G * ((1 + (1 - eta) * B) * (1 - eta * B))) := by
    apply mul_left_cancel₀ hden.ne'
    linear_combination (-((1 - eta * B) * (1 + eta * v * (1 - eta * B)) -
      (1 + eta) * v * (1 + (1 - eta) * B) * (1 - eta * B))) * hG
  have hpos : 0 < (1 + eta) * v * (B ^ 2 - G * ((1 + (1 - eta) * B) * (1 - eta * B))) := by
    have : 0 < B ^ 2 - G * ((1 + (1 - eta) * B) * (1 - eta * B)) := by linarith
    positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hDk]
  linarith

/-- §§8.3–8.4: `s0 = 1/(1 + √c)` solves `2 + (c-1)s - 1/s = 0`, and `s0 < 3/8` once `c > 3`. -/
lemma pressure_root_s0 (c : ℝ) (hc : 3 < c) :
    let s0 := 1 / (1 + Real.sqrt c)
    0 < s0 ∧ 2 + (c - 1) * s0 - 1 / s0 = 0 ∧ s0 < 3 / 8 := by
  intro s0
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hpos : 0 < 1 + Real.sqrt c := by linarith
  have h53 : 5 / 3 < Real.sqrt c := by nlinarith
  refine ⟨by positivity, ?_, ?_⟩
  · change 2 + (c - 1) * (1 / (1 + Real.sqrt c)) - 1 / (1 / (1 + Real.sqrt c)) = 0
    rw [one_div_one_div]
    field_simp
    nlinarith
  · change 1 / (1 + Real.sqrt c) < 3 / 8
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith

/-- §8.3, the square completion behind (D8.2): with `s0` the root of `2 + (c-1)s - 1/s = 0`
and the pressure equation `c d = 2 + (c-1)s1 - 1/s1 + G`, `2 (s1 - s0) G ≤ c d^2`
(it equals `c (d - zG)^2 + z (2 - cz) G^2` with `z = s1 s0/(1 + (c-1) s1 s0) < 2/c`). -/
lemma pressure_square_completion (c d G s1 s0 : ℝ) (hc : 2 < c) (hs1 : 0 < s1)
    (hs0 : 0 < s0) (hroot : 2 + (c - 1) * s0 - 1 / s0 = 0)
    (hpress : c * d = 2 + (c - 1) * s1 - 1 / s1 + G) :
    2 * (s1 - s0) * G ≤ c * d ^ 2 := by
  have hm : 0 < 1 + (c - 1) * s1 * s0 := by
    have : 0 < (c - 1) * s1 * s0 := by
      have : 0 < c - 1 := by linarith
      positivity
    linarith
  set z := s1 * s0 / (1 + (c - 1) * s1 * s0) with hz
  have hz0 : 0 < z := by positivity
  have hdiff : s1 - s0 = z * (c * d - G) := by
    have e : c * d - G = (s1 - s0) * (1 + (c - 1) * s1 * s0) / (s1 * s0) := by
      have h1 : c * d - G = 2 + (c - 1) * s1 - 1 / s1 := by linarith
      have h2 : 1 / s0 = 2 + (c - 1) * s0 := by linarith
      rw [h1]
      field_simp
      rw [div_eq_iff hs0.ne'] at h2
      linear_combination (-s1) * h2
    have hm' : (0 : ℝ) < 1 + s1 * s0 * (c - 1) := by
      linarith [show s1 * s0 * (c - 1) = (c - 1) * s1 * s0 by ring]
    rw [e, hz]
    field_simp
  have hzc : z * c < 2 := by
    have hz1 : z * (c - 1) < 1 := by
      rw [hz, div_mul_eq_mul_div, div_lt_one hm]
      nlinarith
    nlinarith
  have hsq : c * d ^ 2 - 2 * (s1 - s0) * G = c * (d - z * G) ^ 2 + z * (2 - c * z) * G ^ 2 := by
    rw [hdiff]; ring
  have : 0 ≤ c * (d - z * G) ^ 2 + z * (2 - c * z) * G ^ 2 := by
    have : 0 ≤ 2 - c * z := by linarith
    positivity
  linarith

/-- §8.4: a join with small independent mass `B ≤ 2/3` contradicts the allowance (D6.1).
With `K/G ≥ (1-eta B)/(1+B)`, `eta ≤ 4/5` and `p ≥ 1`, `(1+eta p)K > G/2`; with `s0 < 3/8`,
(D8.2) gives `D(H) > G/4 ≥ 5v^2/4 > h^2 > c h^2/4`. -/
lemma small_join_scalar (h v B G K eta p s0 c Dh : ℝ) (hh : 0 < h) (hhv : h ≤ v)
    (hvB : 2 * v < B) (hB : B ≤ 2 / 3) (heta0 : 0 ≤ eta) (heta : eta ≤ 4 / 5) (hp : 1 ≤ p)
    (hG : v * (2 * B + v) ≤ G) (hratio : G * (1 - eta * B) ≤ K * (1 + B)) (hs0 : s0 < 3 / 8)
    (hD82 : 2 * ((1 + eta * p) * K - s0 * G) ≤ Dh) (hallow : Dh ≤ c * h ^ 2 / 4)
    (hc : c < 4) : False := by
  have hv : 0 < v := lt_of_lt_of_le hh hhv
  have hG5 : 5 * v ^ 2 < G := by nlinarith
  have hG0 : 0 < G := by nlinarith
  have hB0 : 0 < B := by linarith
  have hetaB : eta * B ≤ 2 / 3 * eta := by nlinarith
  have hK0 : 0 < K := by
    have : 0 < G * (1 - eta * B) := mul_pos hG0 (by nlinarith)
    have h1B : 0 < 1 + B := by linarith
    nlinarith
  have h3 : 3 * G * (1 - 2 / 3 * eta) ≤ 5 * K := by nlinarith
  have hq : 5 / 2 < (1 + eta) * (3 - 2 * eta) := by
    nlinarith [mul_nonneg heta0 (by linarith : (0 : ℝ) ≤ 4 / 5 - eta)]
  have hKhalf : G / 2 < (1 + eta) * K := by
    have : G * ((1 + eta) * (3 - 2 * eta)) ≤ 5 * ((1 + eta) * K) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + eta)]
    nlinarith
  have hKp : (1 + eta) * K ≤ (1 + eta * p) * K := by
    nlinarith [mul_nonneg (mul_nonneg heta0 hK0.le) (by linarith : (0 : ℝ) ≤ p - 1)]
  have hDh : G / 4 < Dh := by nlinarith
  have hhh : h ^ 2 ≤ v ^ 2 := by nlinarith
  nlinarith

/-- §8.7: (D8.1) at independent mass `x` keeps `u (1 - eta x) < 1/4`, since
`D ≥ (1 - eta x)((2+x) + x(1+x))` and `4x < (2+x) + x(1+x)`. -/
lemma join_mass_quarter (x u eta : ℝ) (hx : 0 < x) (hu : 0 ≤ u) (heta : 0 ≤ eta)
    (heta1 : eta ≤ 1) (hex : eta * x < 1)
    (hD : u * ((2 + x) * (1 + (1 - eta) * x) * (1 - eta * x) + x * (1 + x)) < x) :
    u * (1 - eta * x) < 1 / 4 := by
  have hE : 0 < 1 - eta * x := by linarith
  have hlow : (1 - eta * x) * ((2 + x) + x * (1 + x)) ≤
      (2 + x) * (1 + (1 - eta) * x) * (1 - eta * x) + x * (1 + x) := by
    have h1 : 0 ≤ (2 + x) * (1 - eta * x) * ((1 - eta) * x) := by
      have : 0 ≤ 1 - eta := by linarith
      positivity
    have h2 : 0 ≤ x * (1 + x) * (eta * x) := by positivity
    nlinarith
  have hq : 4 * x < (2 + x) + x * (1 + x) := by nlinarith [sq_nonneg (x - 1)]
  have hF : 0 < (2 + x) + x * (1 + x) := by positivity
  have : u * (1 - eta * x) * ((2 + x) + x * (1 + x)) < x := by
    have := mul_le_mul_of_nonneg_left hlow hu
    nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- §8.7: with both denominators `R < 1 + eta/4`, `r1 R_x R_y ≤ (1+eta)^2`, `r1 = 1 + 3 eta/2`;
the margin `(1+eta)^2 - r1 (1+eta/4)^2` is `3 eta^2 (2-eta)/32`. -/
lemma join_denominator_bound (eta Rx Ry : ℝ) (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1)
    (hRx0 : 0 < Rx) (hRy0 : 0 < Ry) (hRx : Rx < 1 + eta / 4) (hRy : Ry < 1 + eta / 4) :
    (1 + 3 * eta / 2) * (Rx * Ry) ≤ (1 + eta) ^ 2 := by
  have hprod : Rx * Ry ≤ (1 + eta / 4) ^ 2 := by
    rw [sq]; exact mul_le_mul hRx.le hRy.le hRy0.le (by linarith)
  have hm : (1 + 3 * eta / 2) * (1 + eta / 4) ^ 2 ≤ (1 + eta) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg eta) (by linarith : (0 : ℝ) ≤ 2 - eta)]
  nlinarith [mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ 1 + 3 * eta / 2)]

/-- (D8.4): for independent mass `x ≥ 2/3`, `1 + x ≤ r1 x (D - C^2)`, `r1 = 1 + 3 eta/2`,
using `D - C^2 = C + x (1+x) (1-eta) (1 - eta x)`. -/
lemma join_D84 (x eta : ℝ) (hx : 2 / 3 ≤ x) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hex : eta * x < 1) :
    1 + x ≤ (1 + 3 * eta / 2) * x * ((2 + x) * (1 + (1 - eta) * x) * (1 - eta * x) +
      x * (1 + x) - (1 + (1 - eta) * x) ^ 2) := by
  set k := 1 - eta with hk
  have hk0 : 0 < k := by linarith
  have hk1 : k ≤ 1 := by linarith
  have hiden : (2 + x) * (1 + k * x) * (1 - eta * x) + x * (1 + x) - (1 + k * x) ^ 2 =
      (1 + k * x) + x * (1 + x) * k * (1 - eta * x) := by
    rw [hk]; ring
  rw [hiden]
  have hE : 0 < 1 - eta * x := by linarith
  have hx0 : 0 < x := by linarith
  have hr1 : 1 + 3 * eta / 2 = (5 - 3 * k) / 2 := by rw [hk]; ring
  rw [hr1]
  rcases le_total 1 x with hx1 | hx1
  · have h1 : (1 + k) * (1 + x) ≤ 2 * x * (1 + k * x) := by nlinarith
    have h2 : 2 ≤ (5 - 3 * k) / 2 * (1 + k) := by nlinarith
    have h3 : 0 ≤ x * (1 + x) * k * (1 - eta * x) := by positivity
    have h5 : 0 ≤ (5 - 3 * k) / 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h1 h5
    have h6 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 1 + x)
    have h7 := mul_nonneg (mul_nonneg h5 hx0.le) h3
    have e : (5 - 3 * k) / 2 * x * ((1 + k * x) + x * (1 + x) * k * (1 - eta * x)) =
        (5 - 3 * k) / 2 * (2 * x * (1 + k * x)) / 2 +
          (5 - 3 * k) / 2 * x * (x * (1 + x) * k * (1 - eta * x)) := by ring
    rw [e]
    nlinarith
  · have hxA : 2 * (1 + x) ≤ 5 * x := by linarith
    have hC : 1 + 2 * k / 3 ≤ 1 + k * x := by nlinarith
    have hEk : k ≤ 1 - eta * x := by rw [hk]; nlinarith
    have hx2 : 4 / 9 ≤ x ^ 2 := by nlinarith
    have hA0 : 0 < 1 + x := by linarith
    have s1 : 2 * (1 + x) / 5 * (1 + 2 * k / 3) ≤ x * (1 + k * x) := by
      have : 2 * (1 + x) / 5 * (1 + 2 * k / 3) ≤ 2 * (1 + x) / 5 * (1 + k * x) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
      nlinarith
    have s2 : 4 / 9 * (1 + x) * k * k ≤ x * (x * (1 + x) * k * (1 - eta * x)) := by
      have e : x * (x * (1 + x) * k * (1 - eta * x)) = x ^ 2 * ((1 + x) * k) * (1 - eta * x) := by
        ring
      rw [e]
      have hp : 0 ≤ (1 + x) * k := by positivity
      calc 4 / 9 * (1 + x) * k * k = 4 / 9 * ((1 + x) * k) * k := by ring
        _ ≤ x ^ 2 * ((1 + x) * k) * (1 - eta * x) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hx2 hp) hEk hk0.le
          positivity
    have hpoly : 1 ≤ (5 - 3 * k) / 2 * (2 / 5 * (1 + 2 * k / 3) + 4 / 9 * k * k) := by
      nlinarith [mul_nonneg (sq_nonneg k) (by linarith : (0 : ℝ) ≤ 16 - 15 * k)]
    have hsum : (1 + x) * (2 / 5 * (1 + 2 * k / 3) + 4 / 9 * k * k) ≤
        x * ((1 + k * x) + x * (1 + x) * k * (1 - eta * x)) := by nlinarith
    have h5 : 0 < (5 - 3 * k) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum h5.le]

/-- §8.8, the final margin: with `gamma = 1+a`, `beta = 1-a`, `c = 3+a`, `u0 = (2+3a)/5`, the
lower bound for `D/v^2` is `c/4 + (32a^3 - 40a^2 + 33a + 75)/60 > c/4`. -/
lemma full_join_margin (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    (3 + a) / 4 < (1 + a) * ((1 - a) - (3 + a) * a) +
      2 * (1 + a) * ((2 + 3 * a) / 5) * (2 / 3 + (1 + a)) - (1 - a) * (1 + a) ^ 2 / 3 := by
  have e : (1 + a) * ((1 - a) - (3 + a) * a) +
      2 * (1 + a) * ((2 + 3 * a) / 5) * (2 / 3 + (1 + a)) - (1 - a) * (1 + a) ^ 2 / 3 =
      (3 + a) / 4 + (32 * a ^ 3 - 40 * a ^ 2 + 33 * a + 75) / 60 := by ring
  rw [e]
  have : 0 < 32 * a ^ 3 - 40 * a ^ 2 + 33 * a + 75 := by nlinarith [pow_pos ha 3, sq_nonneg a]
  linarith

/-- §8.9: `D(H) > c v_f^2/4 + v^2 - v_f^2 ≥ c v^2/4 ≥ c h^2/4` (as `c < 4`, `v_f ≤ v`, `h ≤ v`)
contradicts the allowance `D(H) ≤ c h^2/4`; only the initial `v ≥ h` is used. -/
lemma join_branch_closure (c v vf h Dh : ℝ) (hc0 : 0 < c) (hc : c < 4) (hvf : 0 ≤ vf)
    (hvfv : vf ≤ v) (hh : 0 < h) (hhv : h ≤ v) (hD : c * vf ^ 2 / 4 + (v ^ 2 - vf ^ 2) < Dh)
    (hallow : Dh ≤ c * h ^ 2 / 4) : False := by
  have h1 : vf ^ 2 ≤ v ^ 2 := by nlinarith
  have h2 : h ^ 2 ≤ v ^ 2 := by nlinarith
  have h3 : c * v ^ 2 / 4 ≤ c * vf ^ 2 / 4 + (v ^ 2 - vf ^ 2) := by nlinarith
  nlinarith

/-- §8.1: at fixed total mass `T` the join pressure `G(T-v, v)` increases with `v`
(`N(w)D(v) - N(v)D(w) = (w-v)[(T-v)(T-w) + (T-v) + (T-w)]`). -/
lemma join_pressure_mass_mono (T v w : ℝ) (hvw : v < w) (hwT : w ≤ T)
    (hDv : 0 < 1 - v * (1 + T - v)) (hDw : 0 < 1 - w * (1 + T - w)) :
    joinRunF 1 (T - v) v < joinRunF 1 (T - w) w := by
  rw [join_run_pressure_total, join_run_pressure_total,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have hb : 0 < (T - v) * (T - w) + (T - v) + (T - w) := by
    have : 0 < T - v := by linarith
    have : 0 ≤ T - w := by linarith
    positivity
  nlinarith [mul_pos (sub_pos.mpr hvw) hb]

/-- §8.1, the whole-vertex bound: a join `I(T-v)U(v)` whose pressure is at least that of
`I(T-h)U(h)` has `v ≥ h`. -/
lemma join_universal_mass_lower (T h v : ℝ) (hhT : h ≤ T)
    (hDh : 0 < 1 - h * (1 + T - h)) (hDv : 0 < 1 - v * (1 + T - v))
    (hG : joinRunF 1 (T - h) h ≤ joinRunF 1 (T - v) v) : h ≤ v := by
  by_contra hc
  push Not at hc
  have := join_pressure_mass_mono T v h hc hhT hDv hDh
  linarith

/-- **(D8.2)** (§8.3). With `beta = 1 - a`, `c = 3 + a`, `eta = 1/L`, the pressure equation
`p^2/(p-1) = N + beta + G` and `K ≤ K_H - K_p`, `K_H = L(N - beta L)`, completing the square of
`chi` at `L` and `-1` gives `D(H) = (4N^2/c - beta^2(L+1)^2)/beta ≥ 2((1+eta p)K - s0 G)`. -/
lemma small_join_D82 (a N L eta q G K : ℝ) (ha : 0 < a) (ha1 : a < 1) (hL : 0 < L)
    (heta : eta * L = 1) (hq : 1 < q) (hpress : q ^ 2 / (q - 1) = N + (1 - a) + G)
    (hK : K ≤ L * (N - (1 - a) * L) - cliqueCost eta q) :
    2 * ((1 + eta * q) * K - 1 / (1 + Real.sqrt (3 + a)) * G) ≤
      (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) := by
  obtain ⟨hs0, hroot, -⟩ := pressure_root_s0 (3 + a) (by linarith)
  set s0 := 1 / (1 + Real.sqrt (3 + a)) with hs0def
  have hq1 : q - 1 ≠ 0 := by linarith
  have hb : 1 - a ≠ 0 := by linarith
  have hc : 3 + a ≠ 0 := by linarith
  have hL0 : L ≠ 0 := hL.ne'
  have heta' : eta = 1 / L := by field_simp; linarith
  have hG : G = q ^ 2 / (q - 1) - N - (1 - a) := by linarith
  have hpress' : (3 + a) * (q - N / (3 + a)) =
      2 + (3 + a - 1) * (q - 1) - 1 / (q - 1) + G := by
    rw [hG]
    field_simp
    ring
  have hsq := pressure_square_completion (3 + a) (q - N / (3 + a)) G (q - 1) s0 (by linarith)
    (by linarith) hs0 hroot hpress'
  have hpos : 0 < 1 + eta * q := by
    rw [heta']
    positivity
  have hden : 1 + eta * q ≠ 0 := hpos.ne'
  have hid : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) =
      (3 + a) * (q - N / (3 + a)) ^ 2 +
        2 * ((1 + eta * q) * (L * (N - (1 - a) * L) - cliqueCost eta q) - (q - 1) * G) +
        (1 - a) * (L - 1 + q - N / (1 - a)) ^ 2 := by
    rw [hG]
    unfold cliqueCost
    rw [heta']
    field_simp
    ring
  rw [hid]
  have h1 := mul_le_mul_of_nonneg_left hK hpos.le
  have h2 : 0 ≤ (1 - a) * (L - 1 + q - N / (1 - a)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- **`eta < 4/5`** (§6.1). If `n ≥ 4`, `N = n h ≥ 2`, and the spread comparison
`(4N^2/c - beta^2(L+1)^2)/beta ≤ c h^2/4` holds with `beta = 1 - a`, `c = 3 + a`, then
`L > 5/4`, that is `eta = 1/L < 4/5`. -/
lemma eta_four_fifths (a n h N L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hn : 4 ≤ n) (hh : 0 < h)
    (hNh : N = n * h) (hN : 2 ≤ N) (hL : 0 < L)
    (hcmp : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) ≤ (3 + a) * h ^ 2 / 4) :
    5 / 4 < L := by
  by_contra hcon
  push Not at hcon
  have hb : 0 < 1 - a := by linarith
  have hc : 0 < 3 + a := by linarith
  have hX : (L + 1) ^ 2 ≤ 81 / 16 := by nlinarith
  have h1 : 4 * N ^ 2 / (3 + a) ≤ (1 - a) ^ 2 * (L + 1) ^ 2 + (1 - a) * ((3 + a) * h ^ 2 / 4) := by
    have := (div_le_iff₀ hb).mp hcmp
    linarith
  have h2 : 4 * N ^ 2 ≤ (3 + a) * ((1 - a) ^ 2 * (81 / 16) + (1 - a) * ((3 + a) * h ^ 2 / 4)) := by
    have := (div_le_iff₀ hc).mp h1
    nlinarith [mul_le_mul_of_nonneg_left hX (sq_nonneg (1 - a))]
  have hh4 : 16 * h ^ 2 ≤ N ^ 2 := by
    rw [hNh]
    nlinarith [mul_le_mul hn hn (by norm_num) (by linarith), sq_nonneg h]
  have hf1 : (1 - a) ^ 2 * (3 + a) ≤ 3 := by nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) ha]
  have hf2 : (1 - a) * (3 + a) ^ 2 ≤ 9 := by nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) ha]
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hh4 (mul_nonneg hb.le (sq_nonneg (3 + a))),
    mul_le_mul_of_nonneg_left hf2 (sq_nonneg h)]

end NLA.SP08.Proof

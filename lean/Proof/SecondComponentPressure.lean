/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ExceptionalPair

/-! Pressure estimates for the remaining second component (§§10.2–10.4), as scalar steps. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- §10.4: for `0 ≤ q ≤ b` and `eta ≥ 0`, `K_b - K_q ≤ b^2 - q^2`. -/
lemma clique_cost_sub_le_sq (eta q b : ℝ) (heta : 0 ≤ eta) (hq : 0 ≤ q) (hqb : q ≤ b) :
    cliqueCost eta b - cliqueCost eta q ≤ b ^ 2 - q ^ 2 := by
  have hb : 0 ≤ b := le_trans hq hqb
  have h1 : 0 < 1 + eta * b := by positivity
  have h2 : 0 < 1 + eta * q := by positivity
  simp only [cliqueCost]
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_iff₀ (by positivity)]
  have hbq : 0 ≤ b - q := by linarith
  nlinarith [mul_nonneg (mul_nonneg heta hbq) (by positivity : 0 ≤ b ^ 2 + b * q + q ^ 2),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg heta heta) hb) hq)
      (mul_nonneg hbq (by linarith : 0 ≤ b + q))]

/-- §10.4, (D10.7) second step: for `0 ≤ q ≤ b ≤ 1` and `0 < b + q - bq`,
`(1 - q)(b + q)/(b + q - bq) ≤ 1 - q^2`. -/
lemma second_component_fraction (q b : ℝ) (hq : 0 ≤ q) (hqb : q ≤ b) (hb : b ≤ 1)
    (hden : 0 < b + q - b * q) :
    (1 - q) * (b + q) / (b + q - b * q) ≤ 1 - q ^ 2 := by
  rw [div_le_iff₀ hden]
  have h1 : 0 ≤ 1 - q := by linarith
  have h2 : 0 ≤ 1 - b := by linarith
  nlinarith [mul_nonneg (mul_nonneg h1 h2) (mul_nonneg hq hq)]

/-- §10.3, (D10.4): from `U/h > (k/4)(1 + t/s)` and `V/h > (k/4)(b/p)^2(1 + s/t)` with
`k, s, t > 0`, `A_* = 1/4 + (U/h)(U/h + V/h) > 1/4 + (k^2/16)((1 + t/s)^2 + 4(b/p)^2)`. -/
lemma second_component_A_lower (k s t bp Us Vs : ℝ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t)
    (hU : k / 4 * (1 + t / s) < Us) (hV : k / 4 * bp ^ 2 * (1 + s / t) < Vs) :
    1 / 4 + k ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * bp ^ 2) < 1 / 4 + Us * (Us + Vs) := by
  have hts : 0 < t / s := div_pos ht hs
  have hst : 0 < s / t := div_pos hs ht
  have hprod : (1 + t / s) * (1 + s / t) = 2 + t / s + s / t := by
    field_simp
    ring
  have hamgm : 4 ≤ (1 + t / s) * (1 + s / t) := by
    rw [hprod]
    have : t / s * (s / t) = 1 := by field_simp
    nlinarith [sq_nonneg (t / s - s / t)]
  have hU0 : 0 < k / 4 * (1 + t / s) := by positivity
  have hV0 : 0 ≤ k / 4 * bp ^ 2 * (1 + s / t) := by positivity
  have hUU : (k / 4 * (1 + t / s)) ^ 2 < Us ^ 2 := by
    exact pow_lt_pow_left₀ hU hU0.le (by norm_num)
  have hUV : (k / 4 * (1 + t / s)) * (k / 4 * bp ^ 2 * (1 + s / t)) ≤ Us * Vs := by
    apply mul_le_mul hU.le hV.le hV0 (by linarith)
  have hcross : k ^ 2 / 16 * (4 * bp ^ 2) ≤
      (k / 4 * (1 + t / s)) * (k / 4 * bp ^ 2 * (1 + s / t)) := by
    have : (k / 4 * (1 + t / s)) * (k / 4 * bp ^ 2 * (1 + s / t)) =
        k ^ 2 / 16 * bp ^ 2 * ((1 + t / s) * (1 + s / t)) := by ring
    rw [this]
    have hk2 : 0 ≤ k ^ 2 / 16 * bp ^ 2 := by positivity
    nlinarith
  nlinarith

/-- §10.5: (D10.8) `(1 - lam) R_* > 1/4` and `1 - lam > 1/A_*`, with `0 ≤ beta A_* ≤ 1`,
`A_* > 0`, `R_* ≥ 0`, contradict (D10.6) `(1 - lam - beta) R_* ≤ (1 - beta A_*)/4`. -/
lemma final_interpolation (beta lam Rs As : ℝ) (hb : 0 < beta) (hA : 0 < As)
    (hbA : beta * As ≤ 1) (hRs : 0 ≤ Rs) (h1 : 1 / 4 < (1 - lam) * Rs)
    (h2 : 1 / As < 1 - lam) (hD106 : (1 - lam - beta) * Rs ≤ (1 - beta * As) / 4) : False := by
  have hid : (1 - lam - beta) * Rs - (1 - beta * As) / 4 =
      (1 - beta * As) * ((1 - lam) * Rs - 1 / 4) + beta * As * Rs * (1 - lam - 1 / As) := by
    field_simp
    ring
  have hRs0 : 0 < Rs := by
    by_contra h
    have : Rs = 0 := le_antisymm (not_lt.mp h) hRs
    rw [this] at h1
    linarith
  have hpos1 : 0 ≤ (1 - beta * As) * ((1 - lam) * Rs - 1 / 4) :=
    mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 < beta * As * Rs * (1 - lam - 1 / As) := by
    have : 0 < 1 - lam - 1 / As := by linarith
    positivity
  linarith

/-- §10.3, (D10.3): the pressure equation `p^2/(p-1) - b^2/(1-b) = N + beta` with `p = 1 + s`,
`b = 1 - t`, `N < cp`, `N ≥ c(p - h/sqrt 2)`, `h = p/k` and `c = 4 - beta` gives
`1 - s/t < s(3s + t)` and `s/t < 1 + s((2 sqrt 2/k)(1 + s) - 2s)`. -/
lemma second_component_pressure_bounds (s t N beta k : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hb : 0 < beta ∧ beta < 1) (hk : 0 < k)
    (hpress : (1 + s) ^ 2 / s - (1 - t) ^ 2 / t = N + beta)
    (hNc : N < (4 - beta) * (1 + s))
    (hNlow : (4 - beta) * ((1 + s) - (1 + s) / k / Real.sqrt 2) ≤ N) :
    1 - s / t < s * (3 * s + t) ∧
      s / t < 1 + s * ((2 * Real.sqrt 2 / k) * (1 + s) - 2 * s) := by
  have hexp : 1 - s / t = s * (N - (4 - beta) * (1 + s) + (3 - beta) * s + t) := by
    have h1 : (1 + s) ^ 2 / s - (1 - t) ^ 2 / t = 1 / s - 1 / t + 4 + s - t := by
      field_simp
      ring
    have h2 : 1 / s - 1 / t = N + beta - 4 - s + t := by linarith
    have h3 : 1 - s / t = s * (1 / s - 1 / t) := by
      field_simp
    rw [h3, h2]
    ring
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rw [hexp]
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith [hb.1]
  · have hlow : (4 - beta) * (1 + s) / k / Real.sqrt 2 < (2 * Real.sqrt 2 / k) * (1 + s) := by
      have hrw : (2 * Real.sqrt 2 / k) * (1 + s) = 4 * (1 + s) / k / Real.sqrt 2 := by
        field_simp
        nlinarith [hsq2]
      rw [hrw]
      apply div_lt_div_of_pos_right _ hsqrt
      apply div_lt_div_of_pos_right _ hk
      nlinarith [hb.1]
    have hge : -( (4 - beta) * (1 + s) / k / Real.sqrt 2) ≤ N - (4 - beta) * (1 + s) := by
      have : (4 - beta) * ((1 + s) - (1 + s) / k / Real.sqrt 2) =
          (4 - beta) * (1 + s) - (4 - beta) * (1 + s) / k / Real.sqrt 2 := by ring
      linarith
    have hmid : s * (-((4 - beta) * (1 + s) / k / Real.sqrt 2) + (3 - beta) * s + t) ≤
        1 - s / t := by
      rw [hexp]
      apply mul_le_mul_of_nonneg_left _ hs.le
      linarith
    have hlt : s * (-((2 * Real.sqrt 2 / k) * (1 + s)) + 2 * s) <
        s * (-((4 - beta) * (1 + s) / k / Real.sqrt 2) + (3 - beta) * s + t) := by
      apply mul_lt_mul_of_pos_left _ hs
      nlinarith [hb.2]
    have key : 1 + s * ((2 * Real.sqrt 2 / k) * (1 + s) - 2 * s) - s / t =
        (1 - s / t) - s * (-((2 * Real.sqrt 2 / k) * (1 + s)) + 2 * s) := by ring
    linarith

/-- §10.3: the root identities `beta(Lhat + p) s U = p^2(p - b)` and
`beta(Lhat + b) t V = b^2(p - b)` (at `z = -p`, `z = -b`), with `p = 1 + s`, `b = 1 - t`,
`beta Lhat ≤ N < cp`, `beta(Lhat + b) ≥ 0` and `p = k h`, give
`U/h > (k/4)(1 + t/s)` and `V/h > (k/4)(b/p)^2(1 + s/t)`. -/
lemma second_component_UV_lower (s t beta Lh N U V k h : ℝ) (hs : 0 < s) (ht : 0 < t)
    (ht1 : t < 1) (hbeta : 0 < beta) (hL : 0 ≤ beta * (Lh + (1 - t))) (hLN : beta * Lh ≤ N)
    (hN : N < (4 - beta) * (1 + s)) (hh : 0 < h) (hk : 1 + s = k * h)
    (hU : beta * (Lh + (1 + s)) * s * U = (1 + s) ^ 2 * (s + t))
    (hV : beta * (Lh + (1 - t)) * t * V = (1 - t) ^ 2 * (s + t)) :
    k / 4 * (1 + t / s) < U / h ∧ k / 4 * ((1 - t) / (1 + s)) ^ 2 * (1 + s / t) < V / h := by
  set X := beta * (Lh + (1 + s)) with hX
  set Y := beta * (Lh + (1 - t)) with hY
  have hp : 0 < 1 + s := by linarith
  have hb : 0 < 1 - t := by linarith
  have hst : 0 < s + t := by linarith
  have hX4 : X < 4 * (1 + s) := by
    rw [hX]
    nlinarith
  have hYX : Y ≤ X := by
    rw [hX, hY]
    nlinarith
  have hY0 : 0 < Y := by
    rcases eq_or_lt_of_le hL with h0 | h0
    · exfalso
      rw [← h0] at hV
      have : 0 < (1 - t) ^ 2 * (s + t) := by positivity
      linarith
    · exact h0
  have hX0 : 0 < X := lt_of_lt_of_le hY0 hYX
  have hkh : k = (1 + s) / h := by
    rw [hk]
    field_simp
  constructor
  · rw [hkh, lt_div_iff₀ hh]
    have hgoal : (1 + s) / h / 4 * (1 + t / s) * h = (1 + s) * (s + t) / (4 * s) := by
      field_simp
    rw [hgoal, div_lt_iff₀ (by positivity)]
    have h1 : X * ((1 + s) * (s + t)) < (4 * (1 + s)) * ((1 + s) * (s + t)) :=
      mul_lt_mul_of_pos_right hX4 (by positivity)
    have h2 : X * (U * (4 * s)) = 4 * ((1 + s) ^ 2 * (s + t)) := by
      rw [← hU]
      ring
    have h3 : X * ((1 + s) * (s + t)) < X * (U * (4 * s)) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hX0.le
  · rw [hkh, lt_div_iff₀ hh]
    have hgoal : (1 + s) / h / 4 * ((1 - t) / (1 + s)) ^ 2 * (1 + s / t) * h =
        (1 - t) ^ 2 * (s + t) / (4 * (1 + s) * t) := by
      field_simp
      ring
    rw [hgoal, div_lt_iff₀ (by positivity)]
    have hY4 : Y < 4 * (1 + s) := lt_of_le_of_lt hYX hX4
    have h1 : Y * ((1 - t) ^ 2 * (s + t)) < (4 * (1 + s)) * ((1 - t) ^ 2 * (s + t)) :=
      mul_lt_mul_of_pos_right hY4 (by positivity)
    have h2 : Y * (V * (4 * (1 + s) * t)) = 4 * (1 + s) * ((1 - t) ^ 2 * (s + t)) := by
      rw [show Y * (V * (4 * (1 + s) * t)) = 4 * (1 + s) * (Y * t * V) by ring, hV]
    have h3 : Y * ((1 - t) ^ 2 * (s + t)) < Y * (V * (4 * (1 + s) * t)) := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hY0.le

/-- §10.4, (D10.5): from (D10.2) `2(1 + eta) kappa + beta UV ≤ c w d_*^2` with `UV = w U(U + V)`,
`A_* = 1/4 + U(U+V)/h^2`, `d_* ≤ h/2`, `c = 4 - beta`, `0 < w ≤ 1/2`, `eta ≥ 0` and `kappa ≥ 0`:
`beta A_* ≤ 1` and `kappa ≤ h^2 (1 - beta A_*)/4`. -/
lemma small_allowed_saving (beta eta kappa w h ds UU A : ℝ) (hb : 0 < beta ∧ beta < 1)
    (heta : 0 ≤ eta) (hk : 0 ≤ kappa) (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hh : 0 < h)
    (hds0 : 0 ≤ ds) (hds : ds ≤ h / 2) (hA : A = 1 / 4 + UU / h ^ 2)
    (hD102 : 2 * (1 + eta) * kappa + beta * (w * UU) ≤ (4 - beta) * w * ds ^ 2) :
    beta * A ≤ 1 ∧ kappa ≤ h ^ 2 * (1 - beta * A) / 4 := by
  have hds2 : ds ^ 2 ≤ h ^ 2 / 4 := by nlinarith
  have hUU : UU = h ^ 2 * (A - 1 / 4) := by
    rw [hA]
    field_simp
    ring
  have hmain : 2 * (1 + eta) * kappa ≤ w * h ^ 2 * (1 - beta * A) := by
    have h1 : (4 - beta) * w * ds ^ 2 ≤ (4 - beta) * w * (h ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hds2 (by nlinarith [hb.2])
    rw [hUU] at hD102
    nlinarith
  have hk2 : 0 ≤ 2 * (1 + eta) * kappa := by positivity
  have hbA : beta * A ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have : w * h ^ 2 * (1 - beta * A) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  refine ⟨hbA, ?_⟩
  have h1 : w * h ^ 2 * (1 - beta * A) ≤ 1 / 2 * h ^ 2 * (1 - beta * A) := by
    have : 0 ≤ h ^ 2 * (1 - beta * A) := mul_nonneg (sq_nonneg h) (by linarith)
    nlinarith
  have h2 : 2 * kappa ≤ 2 * (1 + eta) * kappa := by nlinarith
  linarith

/-- §10.4, (D10.6): `K_Q - K_q ≥ (1 - beta) R`, `K_b - K_q ≤ lam R` and
`kappa = K_Q - K_b ≤ h^2 (1 - beta A_*)/4` give `(1 - lam - beta) R_* ≤ (1 - beta A_*)/4`
for `R = h^2 R_*`. -/
lemma D106_of_parts (beta lam R Rs h KQ Kq Kb A : ℝ) (hh : 0 < h) (hR : R = h ^ 2 * Rs)
    (hQ : (1 - beta) * R ≤ KQ - Kq) (hb : Kb - Kq ≤ lam * R)
    (hk : KQ - Kb ≤ h ^ 2 * (1 - beta * A) / 4) :
    (1 - lam - beta) * Rs ≤ (1 - beta * A) / 4 := by
  have h1 : (1 - lam - beta) * R ≤ h ^ 2 * (1 - beta * A) / 4 := by linarith
  rw [hR] at h1
  have h2 : h ^ 2 * ((1 - lam - beta) * Rs) ≤ h ^ 2 * ((1 - beta * A) / 4) := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- §10.4, (D10.7) first step: from the exact remainder at one,
`(b - q)(b + q - bq)/((1 - b)(1 - q)) ≤ R(1 + (1 - b)(T - b))/(1 - b)`, with `0 < q ≤ b < 1`,
`R > 0` and `lam = (b^2 - q^2)/R`: `lam ≤ (1 + (1-b)(T-b))(1-q)(b+q)/(b+q-bq)`. -/
lemma D107_first (q b R T lam : ℝ) (hq : 0 < q) (hqb : q ≤ b) (hb1 : b < 1) (hR : 0 < R)
    (hlam : lam * R = b ^ 2 - q ^ 2)
    (hrem : (b - q) * (b + q - b * q) / ((1 - b) * (1 - q)) ≤
      R * (1 + (1 - b) * (T - b)) / (1 - b)) :
    lam ≤ (1 + (1 - b) * (T - b)) * (1 - q) * (b + q) / (b + q - b * q) := by
  have h1b : 0 < 1 - b := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hden : 0 < b + q - b * q := by nlinarith
  have hrem' : (b - q) * (b + q - b * q) ≤ R * (1 + (1 - b) * (T - b)) * (1 - q) := by
    rw [div_le_div_iff₀ (by positivity) h1b] at hrem
    have : (b - q) * (b + q - b * q) * (1 - b) ≤
        R * (1 + (1 - b) * (T - b)) * (1 - q) * (1 - b) := by nlinarith
    exact le_of_mul_le_mul_right this h1b
  rw [le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_right hrem' (by linarith : 0 ≤ b + q)
  have hsq : (b - q) * (b + q - b * q) * (b + q) = lam * R * (b + q - b * q) := by
    rw [hlam]
    ring
  have : lam * R * (b + q - b * q) ≤
      R * ((1 + (1 - b) * (T - b)) * (1 - q) * (b + q)) := by nlinarith
  have h2 : R * (lam * (b + q - b * q)) ≤ R * ((1 + (1 - b) * (T - b)) * (1 - q) * (b + q)) := by
    linarith
  exact le_of_mul_le_mul_left h2 hR

/-- §10.6: (D10.6) in mass units. From `(1 - lam - beta) R ≤ h^2 (1 - beta A_*)/4`,
`M = R + q^2`, `lam R = b^2 - q^2`, `q^2 ≥ 0` and `beta ≥ 0`:
`(1 - beta) M ≤ b^2 + (h^2/4)(1 - beta A_*)`. -/
lemma D106_mass_units (beta lam R M q2 b h A : ℝ) (hb : 0 ≤ beta) (hq2 : 0 ≤ q2)
    (hM : M = R + q2) (hlam : lam * R = b ^ 2 - q2)
    (hD106 : (1 - lam - beta) * R ≤ h ^ 2 * (1 - beta * A) / 4) :
    (1 - beta) * M ≤ b ^ 2 + h ^ 2 / 4 * (1 - beta * A) := by
  rw [hM]
  nlinarith

end NLA.SP08.Proof

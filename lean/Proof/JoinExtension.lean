/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.JoinSize
public import Proof.WordExchangeStep

/-! The extension of the join to all mass `N - p` and its squared-mass compensation (§§8.5–8.7):
the full difference quotient (D8.3) and the finite compensation (D8.5). -/

@[expose] public section

namespace NLA.SP08.Proof

/-- The join value times its denominator. -/
lemma joinRunF_mul_den (z a u : ℝ) (h : 1 - z * u - z ^ 2 * u * a ≠ 0) :
    joinRunF z a u * (1 - z * u - z ^ 2 * u * a) = u * (u + 2 * a + z * a * (u + a)) := by
  unfold joinRunF
  rw [div_mul_cancel₀ _ h]

/-- **(D8.3), multiplied out** (§8.6). For joins `(x, u)` and `(y, w)` with
`R_x = 1 + eta u (1 - eta x)`, `A_x = 1 + x`, `C_x = 1 + (1 - eta) x`:
`(K(x,u) - K(y,w)) R_x R_y [A_x u + A_y w - A_x A_y u w]
  = (1 + eta) (-Z) u w (u - w) + P3 d_x d_y (G(x,u) - G(y,w))`,
with `-Z u w = x^2 u + y^2 w - (x+y) C_x C_y u w + eta (1-eta) x^2 y^2 u w` and an explicit
cubic `P3`; the last term vanishes for joins with the same `G`. -/
lemma join_difference_identity (eta x u y w : ℝ)
    (hRx : 1 + eta * u * (1 - eta * x) ≠ 0) (hRy : 1 + eta * w * (1 - eta * y) ≠ 0)
    (hdx : 1 - u * (1 + x) ≠ 0) (hdy : 1 - w * (1 + y) ≠ 0) :
    (joinRunF (-eta) x u - joinRunF (-eta) y w) * (1 + eta * u * (1 - eta * x)) *
        (1 + eta * w * (1 - eta * y)) * ((1 + x) * u + (1 + y) * w - (1 + x) * (1 + y) * u * w) =
      (1 + eta) * (x ^ 2 * u + y ^ 2 * w -
          (x + y) * (1 + (1 - eta) * x) * (1 + (1 - eta) * y) * u * w +
          eta * (1 - eta) * x ^ 2 * y ^ 2 * u * w) * (u - w) +
        (eta ^ 3 * u * w * x * y - eta ^ 2 * u * w * x - eta ^ 2 * u * w * y + eta * u * w -
            eta * u * x - eta * w * y + u + w) *
          (1 - u * (1 + x)) * (1 - w * (1 + y)) * (joinRunF 1 x u - joinRunF 1 y w) := by
  have hKx := joinRunF_mul_den (-eta) x u (by
    have e : 1 - -eta * u - (-eta) ^ 2 * u * x = 1 + eta * u * (1 - eta * x) := by ring
    rw [e]; exact hRx)
  have hKy := joinRunF_mul_den (-eta) y w (by
    have e : 1 - -eta * w - (-eta) ^ 2 * w * y = 1 + eta * w * (1 - eta * y) := by ring
    rw [e]; exact hRy)
  have hGx := joinRunF_mul_den 1 x u (by
    have e : 1 - 1 * u - 1 ^ 2 * u * x = 1 - u * (1 + x) := by ring
    rw [e]; exact hdx)
  have hGy := joinRunF_mul_den 1 y w (by
    have e : 1 - 1 * w - 1 ^ 2 * w * y = 1 - w * (1 + y) := by ring
    rw [e]; exact hdy)
  set Br := (1 + x) * u + (1 + y) * w - (1 + x) * (1 + y) * u * w with hBr
  set P3 := eta ^ 3 * u * w * x * y - eta ^ 2 * u * w * x - eta ^ 2 * u * w * y + eta * u * w -
    eta * u * x - eta * w * y + u + w with hP3
  linear_combination (1 + eta * w * (1 - eta * y)) * Br * hKx -
    (1 + eta * u * (1 - eta * x)) * Br * hKy - P3 * (1 - w * (1 + y)) * hGx +
    P3 * (1 - u * (1 + x)) * hGy

/-- **The core of the compensation** (§8.7): with `r_1 = 1 + 3 eta/2`, (D8.1) `u D_x < x` at
`x ≥ 2/3`, and `x ≤ y`, `0 < w ≤ u`: `2 r_1 (-Z) u w ≥ (u + w)(A_x u + A_y w)`. -/
lemma join_compensation_core (eta x u y w : ℝ) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hx : 2 / 3 ≤ x) (hxy : x ≤ y) (hw : 0 < w) (hwu : w ≤ u) (hex : eta * x < 1)
    (hDx : u * ((2 + x) * (1 + (1 - eta) * x) * (1 - eta * x) + x * (1 + x)) < x) :
    (u + w) * ((1 + x) * u + (1 + y) * w) ≤
      2 * (1 + 3 * eta / 2) * (x ^ 2 * u + y ^ 2 * w -
        (x + y) * (1 + (1 - eta) * x) * (1 + (1 - eta) * y) * u * w +
        eta * (1 - eta) * x ^ 2 * y ^ 2 * u * w) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < u := lt_of_lt_of_le hw hwu
  have hk : 0 < 1 - eta := by linarith
  have hex' : 0 < 1 - eta * x := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + (1 - eta) * x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (2 + x) * (1 + (1 - eta) * x) * (1 - eta * x) + x * (1 + x) :=
    ⟨_, rfl⟩
  rw [← hD] at hDx
  rw [← hC]
  have h84 := join_D84 x eta hx heta0 heta1 hex
  rw [← hD, ← hC] at h84
  have hDC : D - C ^ 2 = C + x * (1 + x) * (1 - eta) * (1 - eta * x) := by
    rw [hD, hC]; ring
  have hC0 : 0 < C := by rw [hC]; positivity
  have hDC0 : 0 ≤ D - C ^ 2 := by rw [hDC]; positivity
  -- `x (-Z u w) = x^3 (u - w) + u w P + (x^2 + y^2) w (x - u D)`
  obtain ⟨mZ, hmZ⟩ : ∃ m, m = x ^ 2 * u + y ^ 2 * w -
      (x + y) * C * (1 + (1 - eta) * y) * u * w + eta * (1 - eta) * x ^ 2 * y ^ 2 * u * w :=
    ⟨_, rfl⟩
  rw [← hmZ]
  have hsplit : x * mZ = x ^ 3 * (u - w) + u * w * (x * (2 * x * (D - C ^ 2) +
      eta * (1 - eta) * x ^ 4) + x * (3 + 4 * (1 - eta) * x + (1 - eta) ^ 2 * x ^ 2) * (y - x) +
      (D - (1 - eta) * x * C + eta * (1 - eta) * x ^ 3) * (y - x) ^ 2) +
      (x ^ 2 + y ^ 2) * w * (x - u * D) := by
    rw [hmZ, hD, hC]; ring
  have hc2 : 0 ≤ D - (1 - eta) * x * C + eta * (1 - eta) * x ^ 3 := by
    have e : D - (1 - eta) * x * C = (D - C ^ 2) + C := by rw [hC]; ring
    have h3 : 0 ≤ eta * (1 - eta) * x ^ 3 := by positivity
    linarith
  have hc1 : 1 ≤ (1 + 3 * eta / 2) * (3 + 4 * (1 - eta) * x + (1 - eta) ^ 2 * x ^ 2) := by
    have h1 : 0 ≤ 4 * (1 - eta) * x + (1 - eta) ^ 2 * x ^ 2 := by positivity
    nlinarith
  have hxy0 : 0 ≤ y - x := by linarith
  have huw : 0 < u * w := mul_pos hu hw
  -- `r_1 x (-Z u w) ≥ r_1 x^3 (u - w) + u w x (2 A_x + (y - x))`
  have hlow : (1 + 3 * eta / 2) * (x * mZ) ≥
      (1 + 3 * eta / 2) * x ^ 3 * (u - w) + u * w * (x * (2 * (1 + x) + (y - x))) := by
    rw [hsplit]
    have t1 : 2 * x * (1 + x) ≤ (1 + 3 * eta / 2) * (x * (2 * x * (D - C ^ 2))) := by
      nlinarith
    have t2 : x * (y - x) ≤
        (1 + 3 * eta / 2) * (x * (3 + 4 * (1 - eta) * x + (1 - eta) ^ 2 * x ^ 2) * (y - x)) := by
      have := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hx0.le hxy0)
      linear_combination this
    have t3 : 0 ≤ (1 + 3 * eta / 2) * (x * (eta * (1 - eta) * x ^ 4)) := by positivity
    have t4 : 0 ≤ (1 + 3 * eta / 2) *
        ((D - (1 - eta) * x * C + eta * (1 - eta) * x ^ 3) * (y - x) ^ 2) := by positivity
    have t5 : 0 ≤ (1 + 3 * eta / 2) * ((x ^ 2 + y ^ 2) * w * (x - u * D)) := by
      have : 0 ≤ x - u * D := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) (le_refl 0)) huw.le
    nlinarith
  have hlow' : (1 + 3 * eta / 2) * mZ ≥
      (1 + 3 * eta / 2) * x ^ 2 * (u - w) + u * w * ((1 + x) + (1 + y)) := by
    have e1 : (1 + 3 * eta / 2) * (x * mZ) = x * ((1 + 3 * eta / 2) * mZ) := by ring
    have e2 : (1 + 3 * eta / 2) * x ^ 3 * (u - w) + u * w * (x * (2 * (1 + x) + (y - x))) =
        x * ((1 + 3 * eta / 2) * x ^ 2 * (u - w) + u * w * ((1 + x) + (1 + y))) := by ring
    rw [e1, e2] at hlow
    exact le_of_mul_le_mul_left hlow hx0
  -- `A_x u ≤ r_1 x^2`
  have hAx : (1 + x) * u ≤ (1 + 3 * eta / 2) * x ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h84 hu.le
    have h2 : (1 + 3 * eta / 2) * x * (D - C ^ 2) * u ≤ (1 + 3 * eta / 2) * x * D * u := by
      have : 0 ≤ (1 + 3 * eta / 2) * x * C ^ 2 * u := by positivity
      nlinarith
    have h3 : (1 + 3 * eta / 2) * x * D * u ≤ (1 + 3 * eta / 2) * x * x := by
      have h0 : 0 ≤ (1 + 3 * eta / 2) * x := by positivity
      have := mul_le_mul_of_nonneg_left hDx.le h0
      linear_combination this
    nlinarith
  have huw0 : 0 ≤ u - w := by linarith
  have hfin := mul_le_mul_of_nonneg_right hAx huw0
  have hAy : 0 ≤ (1 + y) * w * (u - w) := by
    have : 0 ≤ 1 + y := by linarith
    positivity
  have h0 : 0 ≤ (1 + 3 * eta / 2) * x ^ 2 * (u - w) := by positivity
  linear_combination 2 * hlow' + hfin + hAy + h0

/-- **The finite compensation (D8.5)** (§8.7). For joins `(x, u)`, `(y, w)` with the same
`G`, `2/3 ≤ x ≤ y`, `0 < w ≤ u`, both satisfying (D8.1), `0 < eta < 1` and `eta y < 1`:
`2(1 + eta)[K(x,u) - K(y,w)] ≥ u^2 - w^2`. -/
lemma join_extension_compensation (eta x u y w : ℝ) (heta0 : 0 < eta) (heta1 : eta < 1)
    (hx : 2 / 3 ≤ x) (hxy : x ≤ y) (hw : 0 < w) (hwu : w ≤ u) (hey : eta * y < 1)
    (hdx : 0 < 1 - u * (1 + x)) (hdy : 0 < 1 - w * (1 + y))
    (hG : joinRunF 1 x u = joinRunF 1 y w)
    (hDx : u * ((2 + x) * (1 + (1 - eta) * x) * (1 - eta * x) + x * (1 + x)) < x)
    (hDy : w * ((2 + y) * (1 + (1 - eta) * y) * (1 - eta * y) + y * (1 + y)) < y) :
    u ^ 2 - w ^ 2 ≤ 2 * (1 + eta) * (joinRunF (-eta) x u - joinRunF (-eta) y w) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hu : 0 < u := lt_of_lt_of_le hw hwu
  have hex : eta * x < 1 := by nlinarith
  have hex' : 0 < 1 - eta * x := by linarith
  have hey' : 0 < 1 - eta * y := by linarith
  have hqx := join_mass_quarter x u eta hx0 hu.le heta0.le heta1.le hex hDx
  have hqy := join_mass_quarter y w eta hy0 hw.le heta0.le heta1.le hey hDy
  have hRx0 : 0 < 1 + eta * u * (1 - eta * x) := by positivity
  have hRy0 : 0 < 1 + eta * w * (1 - eta * y) := by positivity
  have hRx : 1 + eta * u * (1 - eta * x) < 1 + eta / 4 := by nlinarith
  have hRy : 1 + eta * w * (1 - eta * y) < 1 + eta / 4 := by nlinarith
  have hden := join_denominator_bound eta _ _ heta0.le heta1.le hRx0 hRy0 hRx hRy
  have hid := join_difference_identity eta x u y w hRx0.ne' hRy0.ne' hdx.ne' hdy.ne'
  rw [hG, sub_self, mul_zero, add_zero] at hid
  have hcore := join_compensation_core eta x u y w heta0.le heta1 hx hxy hw hwu hex hDx
  obtain ⟨mZ, hmZ⟩ : ∃ m, m = x ^ 2 * u + y ^ 2 * w -
      (x + y) * (1 + (1 - eta) * x) * (1 + (1 - eta) * y) * u * w +
      eta * (1 - eta) * x ^ 2 * y ^ 2 * u * w := ⟨_, rfl⟩
  rw [← hmZ] at hid hcore
  obtain ⟨Rx, hRxd⟩ : ∃ r, r = 1 + eta * u * (1 - eta * x) := ⟨_, rfl⟩
  obtain ⟨Ry, hRyd⟩ : ∃ r, r = 1 + eta * w * (1 - eta * y) := ⟨_, rfl⟩
  rw [← hRxd, ← hRyd] at hid hden
  rw [← hRxd] at hRx0
  rw [← hRyd] at hRy0
  obtain ⟨Br, hBrd⟩ : ∃ b, b = (1 + x) * u + (1 + y) * w - (1 + x) * (1 + y) * u * w :=
    ⟨_, rfl⟩
  rw [← hBrd] at hid
  have hBr0 : 0 < Br := by
    have h1 : 0 < (1 + y) * w * (1 - u * (1 + x)) := by positivity
    have h2 : 0 < (1 + x) * u := by positivity
    rw [hBrd]
    linear_combination h1 + h2
  have hBr1 : Br ≤ (1 + x) * u + (1 + y) * w := by
    have : 0 ≤ (1 + x) * (1 + y) * u * w := by positivity
    rw [hBrd]
    linarith
  have huw : 0 ≤ u - w := by linarith
  have hpos : 0 < (u + w) * ((1 + x) * u + (1 + y) * w) := by positivity
  have hmZ0 : 0 ≤ mZ := by nlinarith
  -- `2(1+eta)(K_x - K_y) R_x R_y Br = 2(1+eta)^2 (-Z) (u - w) ≥ R_x R_y (u+w)(u-w) Br`
  have hR0 : 0 < Rx * Ry := mul_pos hRx0 hRy0
  have h1 : 2 * (1 + 3 * eta / 2) * (Rx * Ry) * mZ * (u - w) ≤
      2 * (1 + eta) ^ 2 * mZ * (u - w) := by
    have := mul_le_mul_of_nonneg_right hden (mul_nonneg hmZ0 huw)
    linear_combination 2 * this
  have h2 : (Rx * Ry) * ((u + w) * ((1 + x) * u + (1 + y) * w)) * (u - w) ≤
      2 * (1 + 3 * eta / 2) * (Rx * Ry) * mZ * (u - w) := by
    have := mul_le_mul_of_nonneg_left hcore (mul_nonneg hR0.le huw)
    linear_combination this
  have h3 : (Rx * Ry) * ((u + w) * Br) * (u - w) ≤
      (Rx * Ry) * ((u + w) * ((1 + x) * u + (1 + y) * w)) * (u - w) := by
    have := mul_le_mul_of_nonneg_left hBr1
      (mul_nonneg (mul_nonneg hR0.le (by linarith : (0 : ℝ) ≤ u + w)) huw)
    linear_combination this
  have hkey : (u ^ 2 - w ^ 2) * (Rx * Ry * Br) ≤
      2 * (1 + eta) * (joinRunF (-eta) x u - joinRunF (-eta) y w) * (Rx * Ry * Br) := by
    have e : 2 * (1 + eta) * (joinRunF (-eta) x u - joinRunF (-eta) y w) * (Rx * Ry * Br) =
        2 * (1 + eta) ^ 2 * mZ * (u - w) := by
      linear_combination 2 * (1 + eta) * hid
    rw [e]
    linear_combination h1 + h2 + h3
  exact le_of_mul_le_mul_right hkey (mul_pos hR0 hBr0)

/-- `G(·, u)` increases in the independent mass on the feasible range. -/
lemma joinRunF_one_mono_left (a a' u : ℝ) (ha : 0 ≤ a) (haa : a ≤ a') (hu : 0 ≤ u)
    (hd : 0 < 1 - u * (1 + a')) : joinRunF 1 a u ≤ joinRunF 1 a' u := by
  have hd0 : 0 < 1 - u * (1 + a) := by nlinarith
  unfold joinRunF
  have e1 : 1 - 1 * u - 1 ^ 2 * u * a = 1 - u * (1 + a) := by ring
  have e2 : 1 - 1 * u - 1 ^ 2 * u * a' = 1 - u * (1 + a') := by ring
  rw [e1, e2, div_le_div_iff₀ hd0 hd]
  have h1 : 0 ≤ a' - a := by linarith
  have h2 : 0 ≤ u * (u + 2 * a + 1 * a * (u + a)) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hu h1) (by linarith : (0 : ℝ) ≤ 2 + u + a + a'),
    mul_nonneg h2 (mul_nonneg hu h1), mul_nonneg (mul_nonneg hu h1) hd0.le,
    mul_nonneg (mul_nonneg (mul_nonneg hu h1) (by linarith : (0 : ℝ) ≤ 2 + u + a + a')) hd0.le]

/-- **The extended join** (§8.5). Let `0 < eta < 1`, `0 < b < 1`, and let the join `(B, v)`
have `G(B, v) = G = b^2/(1-b)` with the clique threshold `b (1 + (1-eta) B) < B`. On any mass
`M ≥ B + v` with `eta M < 1` there is a join `(y, w)` with the same `G`, `y + w = M`,
`B ≤ y`, `0 < w ≤ v`, and (D8.1) at `y`. -/
lemma extended_join (eta b B v M : ℝ) (heta0 : 0 < eta) (heta1 : eta < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hB : 0 < B) (hv : 0 < v) (hBvM : B + v ≤ M) (hetaM : eta * M < 1)
    (hG : joinRunF 1 B v = b ^ 2 / (1 - b)) (hthr : b * (1 + (1 - eta) * B) < B) :
    ∃ y w : ℝ, B ≤ y ∧ 0 < w ∧ w ≤ v ∧ y + w = M ∧ 0 < 1 - w * (1 + y) ∧
      joinRunF 1 y w = b ^ 2 / (1 - b) ∧ eta * y < 1 ∧
      w * ((2 + y) * (1 + (1 - eta) * y) * (1 - eta * y) + y * (1 + y)) < y := by
  set G := b ^ 2 / (1 - b) with hGdef
  have hb1' : 0 < 1 - b := by linarith
  have hG0 : 0 < G := div_pos (pow_pos hb0 2) hb1'
  set φ : ℝ → ℝ := fun x => (M - x) * (M + x + x * M) - G * (1 - (M - x) * (1 + x)) with hφ
  have hcont : ContinuousOn φ (Set.Icc B M) := by
    apply Continuous.continuousOn
    rw [hφ]
    fun_prop
  have hφM : φ M = -G := by rw [hφ]; ring
  have hφB : 0 ≤ φ B := by
    rw [hφ]
    have hMB : v ≤ M - B := by linarith
    have hN0 : 0 ≤ (M - B) * (M + B + B * M) := by
      have : 0 ≤ M := by linarith
      have : 0 ≤ M - B := by linarith
      positivity
    by_cases hdB : 0 < 1 - (M - B) * (1 + B)
    · have hmono : joinRunF 1 B v ≤ joinRunF 1 B (M - B) := by
        rcases eq_or_lt_of_le hMB with h | h
        · rw [← h]
        · exact (joinRunF_one_strict_mono B v (M - B) hB.le hv h hdB).le
      have hval := joinRunF_mul_den 1 B (M - B) (by
        have e : 1 - 1 * (M - B) - 1 ^ 2 * (M - B) * B = 1 - (M - B) * (1 + B) := by ring
        rw [e]; exact hdB.ne')
      rw [hG] at hmono
      have h1 := mul_le_mul_of_nonneg_right hmono hdB.le
      have e2 : joinRunF 1 B (M - B) * (1 - (M - B) * (1 + B)) =
          (M - B) * (M + B + B * M) := by
        have e3 : (M - B) * (M - B + 2 * B + 1 * B * (M - B + B)) =
            (M - B) * (M + B + B * M) := by ring
        rw [← e3, ← hval]
        ring
      rw [e2] at h1
      linarith
    · push Not at hdB
      have : G * (1 - (M - B) * (1 + B)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG0.le hdB
      linarith
  have hBM : B ≤ M := by linarith
  obtain ⟨y, ⟨hBy, hyM⟩, hφy⟩ :=
    intermediate_value_Icc' hBM hcont ⟨by rw [hφM]; linarith, hφB⟩
  have hyM' : y < M := by
    rcases eq_or_lt_of_le hyM with h | h
    · rw [h, hφM] at hφy
      linarith
    · exact h
  set w := M - y with hwdef
  have hw : 0 < w := by rw [hwdef]; linarith
  have hy0 : 0 < y := by linarith
  have hφy' : w * (M + y + y * M) = G * (1 - w * (1 + y)) := by
    have := hφy
    rw [hφ] at this
    simp only at this
    rw [hwdef]
    linarith
  have hdy : 0 < 1 - w * (1 + y) := by
    have hN : 0 < w * (M + y + y * M) := by
      have : 0 ≤ M := by linarith
      positivity
    rw [hφy'] at hN
    exact pos_of_mul_pos_right hN hG0.le
  have hval := joinRunF_mul_den 1 y w (by
    have e : 1 - 1 * w - 1 ^ 2 * w * y = 1 - w * (1 + y) := by ring
    rw [e]; exact hdy.ne')
  have hjoin : joinRunF 1 y w = G := by
    have e : 1 - 1 * w - 1 ^ 2 * w * y = 1 - w * (1 + y) := by ring
    rw [e] at hval
    have e2 : w * (w + 2 * y + 1 * y * (w + y)) = w * (M + y + y * M) := by
      rw [hwdef]; ring
    rw [e2, hφy'] at hval
    exact mul_right_cancel₀ hdy.ne' hval
  have hety : eta * y < 1 := by nlinarith
  -- `w ≤ v`
  have hwv : w ≤ v := by
    by_contra hcon
    push Not at hcon
    have h1 : joinRunF 1 B v ≤ joinRunF 1 y v :=
      joinRunF_one_mono_left B y v hB.le hBy hv.le (by nlinarith)
    have h2 := joinRunF_one_strict_mono y v w hy0.le hv hcon hdy
    rw [hG, hjoin] at *
    linarith
  -- (D8.1) at `y`
  have hk : 0 < 1 - eta := by linarith
  have hCy : 0 < 1 + (1 - eta) * y := by positivity
  have hby : b < y / (1 + (1 - eta) * y) := by
    rw [lt_div_iff₀ hCy]
    have h1 : 0 ≤ (y - B) * (1 - b * (1 - eta)) := by
      apply mul_nonneg (by linarith)
      nlinarith
    linear_combination h1 + hthr
  have hy1 : y / (1 + (1 - eta) * y) < 1 := by
    rw [div_lt_one hCy]
    linarith
  have hmono := clique_pressure_strict_mono b _ hb0.le hby hy1
  have he : (y / (1 + (1 - eta) * y)) ^ 2 / (1 - y / (1 + (1 - eta) * y)) =
      y ^ 2 / ((1 + (1 - eta) * y) * (1 - eta * y)) := by
    have hey' : 1 - eta * y ≠ 0 := by linarith
    have h1 : 1 - y / (1 + (1 - eta) * y) = (1 - eta * y) / (1 + (1 - eta) * y) := by
      field_simp
      ring
    rw [h1]
    field_simp
  rw [he] at hmono
  have hGpoly : G * (1 - w * (1 + y)) = w * (y * (2 + y) + w * (1 + y)) := by
    rw [← hjoin]
    have e : 1 - 1 * w - 1 ^ 2 * w * y = 1 - w * (1 + y) := by ring
    have hv2 := joinRunF_mul_den 1 y w (by rw [e]; exact hdy.ne')
    rw [e] at hv2
    linear_combination hv2
  obtain ⟨hD, -⟩ := join_v_upper y w G eta hy0 hw heta0 heta1 hety hdy hGpoly hmono
  exact ⟨y, w, hBy, hw, hwv, by rw [hwdef]; ring, hdy, hjoin, hety, hD⟩

end NLA.SP08.Proof

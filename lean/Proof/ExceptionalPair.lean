/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LargeFirstComponent

/-! The exceptional pair with a singleton (§§9.7–9.8): the pressure root and the rounding share,
as scalar steps in vertex units. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- §9.7: the pair (loop and pendant) equations `t_l + t_p = r(t_l + 1)`, `t_l = r(t_p + 1)` give
`t_l = r(r+1)/(1+r-r^2)`, `t_p = r^2/(1+r-r^2)`, and weighted integral `(2r+1)/(1+r-r^2)`. -/
lemma exceptional_pair_solution (r tl tp : ℝ) (hA : 0 < 1 + r - r ^ 2) (hr : 0 < r)
    (h1 : tl + tp = r * (tl + 1)) (h2 : tl = r * (tp + 1)) :
    tl = r * (r + 1) / (1 + r - r ^ 2) ∧ tp = r ^ 2 / (1 + r - r ^ 2) ∧
      (tl + tp) / r = (2 * r + 1) / (1 + r - r ^ 2) := by
  have htp : tp * (1 + r - r ^ 2) = r ^ 2 := by
    rw [h2] at h1
    linear_combination h1
  have htp' : tp = r ^ 2 / (1 + r - r ^ 2) := by
    rw [eq_div_iff hA.ne']
    exact htp
  have htl' : tl = r * (r + 1) / (1 + r - r ^ 2) := by
    rw [h2, htp']
    field_simp
    ring
  refine ⟨htl', htp', ?_⟩
  rw [htl', htp']
  field_simp
  ring

/-- §9.7: (D9.6) `n + beta r + 1/(r-1) = (2+3r)/(1+r-r^2)` with `n + beta r < 19/2` and
`1 < r`, `1 + r - r^2 > 0`, forces `r < 11/8`. -/
lemma exceptional_singleton_root_small (n beta r : ℝ) (hr : 1 < r) (hA : 0 < 1 + r - r ^ 2)
    (hD96 : n + beta * r + 1 / (r - 1) = (2 + 3 * r) / (1 + r - r ^ 2))
    (hsmall : n + beta * r < 19 / 2) : r < 11 / 8 := by
  by_contra h
  push Not at h
  have h1 : 392 / 31 ≤ (2 + 3 * r) / (1 + r - r ^ 2) := by
    rw [le_div_iff₀ hA]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * r - 11)
      (by linarith : (0 : ℝ) ≤ 49 * r + 30)]
  have h2 : 1 / (r - 1) ≤ 8 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- §9.7: with `1 < r < 11/8`, `P_*` the smaller root of `x^2(1+r-r^2) = (2+3r)(x-r)`
(at most the vertex `(2+3r)/(2(1+r-r^2))`) satisfies `P_* < 11/7`. -/
lemma exceptional_singleton_pressure_small (r P : ℝ) (hr : 1 < r) (hr' : r < 11 / 8)
    (hA : 0 < 1 + r - r ^ 2) (hroot : P ^ 2 * (1 + r - r ^ 2) = (2 + 3 * r) * (P - r))
    (hvertex : P ≤ (2 + 3 * r) / (2 * (1 + r - r ^ 2))) : P < 11 / 7 := by
  by_contra h
  push Not at h
  have hq : (11 / 7) ^ 2 * (1 + r - r ^ 2) - (2 + 3 * r) * (11 / 7 - r) < 0 := by
    nlinarith
  have hv : 2 * (1 + r - r ^ 2) * P ≤ 2 + 3 * r := by
    rw [le_div_iff₀ (by positivity)] at hvertex
    linarith
  have hdiff : (P - 11 / 7) * ((1 + r - r ^ 2) * (P + 11 / 7) - (2 + 3 * r)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    nlinarith
  nlinarith

/-- §9.8: the contradiction to (D9.7): for `n ≥ 3` and `0 ≤ beta ≤ 1`,
`(n/(n+1))(4-beta)/8 < (1 - 2beta/n)/2 + beta/(2(n-1)^2)`. -/
lemma exceptional_singleton_rounding (n beta : ℝ) (hn : 3 ≤ n) (hb : 0 ≤ beta ∧ beta ≤ 1) :
    n / (n + 1) * (4 - beta) / 8 < (1 - 2 * beta / n) / 2 + beta / (2 * (n - 1) ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hX : 0 < (n - 3) ^ 4 + 6 * (n - 3) ^ 3 + 5 * (n - 3) ^ 2 - 8 * (n - 3) + 4 := by
    have h3 : 0 ≤ n - 3 := by linarith
    nlinarith [sq_nonneg (n - 3 - 4 / 5), pow_nonneg h3 3, pow_nonneg h3 4]
  have h0 : 0 < 4 * n * (n - 1) ^ 2 := by positivity
  rw [← sub_pos]
  have hkey : (1 - 2 * beta / n) / 2 + beta / (2 * (n - 1) ^ 2) - n / (n + 1) * (4 - beta) / 8 =
      ((1 - beta) * (4 * n * (n - 1) ^ 2) +
        beta * ((n - 3) ^ 4 + 6 * (n - 3) ^ 3 + 5 * (n - 3) ^ 2 - 8 * (n - 3) + 4)) /
        (8 * n * (n + 1) * (n - 1) ^ 2) := by
    field_simp
    ring
  rw [hkey]
  apply div_pos _ (by positivity)
  rcases eq_or_lt_of_le hb.1 with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h hX, mul_nonneg (by linarith [hb.2] : (0 : ℝ) ≤ 1 - beta) h0.le]

/-- §9.8: the secular equation `n = P + 1 + (1+a)mu + mu^2/(P-mu) + mu^2/(1-mu)` with
`0 ≤ mu < 1 < P < 2`, `a ≥ 0` gives `1/(1-mu) < n - 1`, `UV/h^2 = (P-mu)(1-mu) > 1/(n-1)^2` and
`1/w = 2 + (P-1)/(1-mu) < n + 1`. -/
lemma exceptional_singleton_weight (n P mu a : ℝ) (ha : 0 ≤ a) (hmu : 0 ≤ mu ∧ mu < 1)
    (hP : 1 < P ∧ P < 2)
    (hsec : n = P + 1 + (1 + a) * mu + mu ^ 2 / (P - mu) + mu ^ 2 / (1 - mu)) :
    1 / (1 - mu) < n - 1 ∧ 1 / (n - 1) ^ 2 < (P - mu) * (1 - mu) ∧
      2 + (P - 1) / (1 - mu) < n + 1 := by
  have h1m : 0 < 1 - mu := by linarith [hmu.2]
  have hPm : 0 < P - mu := by linarith [hmu.2, hP.1]
  have hsplit : n - P - 1 / (1 - mu) = a * mu + mu ^ 2 / (P - mu) := by
    rw [hsec]
    field_simp
    ring
  have hnn : 0 ≤ a * mu + mu ^ 2 / (P - mu) :=
    add_nonneg (mul_nonneg ha hmu.1) (div_nonneg (sq_nonneg _) hPm.le)
  have hinv : 1 / (1 - mu) < n - 1 := by linarith [hP.1]
  have hone : 1 ≤ 1 / (1 - mu) := by
    rw [le_div_iff₀ h1m]
    linarith [hmu.1]
  have hn1 : 0 < n - 1 := by linarith
  have hlow : 1 / (n - 1) < 1 - mu := by
    rw [div_lt_iff₀ hn1]
    rw [div_lt_iff₀ h1m] at hinv
    linarith
  refine ⟨hinv, ?_, ?_⟩
  · have hpos : 0 < 1 / (n - 1) := by positivity
    have hsq : (1 / (n - 1)) * (1 / (n - 1)) < (1 - mu) * (1 - mu) :=
      mul_lt_mul hlow hlow.le hpos h1m.le
    have hP1 : (1 - mu) * (1 - mu) ≤ (P - mu) * (1 - mu) :=
      mul_le_mul_of_nonneg_right (by linarith [hP.1]) h1m.le
    have heq : 1 / (n - 1) ^ 2 = (1 / (n - 1)) * (1 / (n - 1)) := by
      rw [one_div_mul_one_div, sq]
    linarith
  · have hdiv : (P - 1) / (1 - mu) = (P - 1) * (1 / (1 - mu)) := by ring
    have h2 : (P - 1) * (1 / (1 - mu)) < (P - 1) * (n - 1) :=
      mul_lt_mul_of_pos_left hinv (by linarith [hP.1])
    have h3 : (P - 1) * (n - 1) < 1 * (n - 1) :=
      mul_lt_mul_of_pos_right (by linarith [hP.2]) hn1
    linarith

/-- §9.8, the contradiction in vertex units: the saving `K ≥ (1 - 2beta/n)(3 - P^2)` with
`P < 11/7`, the product `UV/h^2 > 1/(n-1)^2`, the weight `1/w < n + 1` and the grid distance
`d_*^2 ≤ 1/4` are incompatible with (D2.1)+(D6.1) keeping only the singleton square:
`2K + beta UV/h^2 ≤ c(1-w) d_*^2`. -/
lemma exceptional_singleton_excluded (n beta P w K UVs ds : ℝ) (hn : 3 ≤ n)
    (hb : 0 < beta ∧ beta < 1) (hP : 0 < P ∧ P < 11 / 7) (hK : (1 - 2 * beta / n) * (3 - P ^ 2) ≤ K)
    (hUV : 1 / (n - 1) ^ 2 < UVs) (hw0 : 0 < w) (hw1 : w ≤ 1) (hw : 1 / w < n + 1)
    (hds : ds ^ 2 ≤ 1 / 4)
    (hD : 2 * K + beta * UVs ≤ (4 - beta) * (1 - w) * ds ^ 2) : False := by
  have hn0 : 0 < n := by linarith
  have hfac : 0 < 1 - 2 * beta / n := by
    have : 2 * beta / n < 1 := by rw [div_lt_one hn0]; linarith [hb.2]
    linarith
  have hP2 : 1 / 2 < 3 - P ^ 2 := by nlinarith [hP.1, hP.2]
  have hK' : (1 - 2 * beta / n) / 2 < K := by
    have := mul_lt_mul_of_pos_left hP2 hfac
    linarith
  have hwlow : 1 / (n + 1) < w := by
    rw [div_lt_iff₀ hw0] at hw
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hw' : 1 - w < n / (n + 1) := by
    have : n / (n + 1) = 1 - 1 / (n + 1) := by field_simp; ring
    linarith
  have hc : 0 < 4 - beta := by linarith [hb.2]
  have hds' : (4 - beta) * (1 - w) * ds ^ 2 ≤ (4 - beta) * (1 - w) / 4 := by
    have := mul_le_mul_of_nonneg_left hds (mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ 1 - w))
    linarith
  have hlast : (4 - beta) * (1 - w) / 4 < (4 - beta) * (n / (n + 1)) / 4 := by
    have := mul_lt_mul_of_pos_left hw' hc
    linarith
  have hround := exceptional_singleton_rounding n beta hn ⟨hb.1.le, hb.2.le⟩
  have hUVb : beta * (1 / (n - 1) ^ 2) < beta * UVs := mul_lt_mul_of_pos_left hUV hb.1
  have heq1 : beta / (2 * (n - 1) ^ 2) = beta * (1 / (n - 1) ^ 2) / 2 := by
    have : (n - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    field_simp
  have heq2 : n / (n + 1) * (4 - beta) / 8 = (4 - beta) * (n / (n + 1)) / 4 / 2 := by ring
  linarith

/-- The golden ratio `phi = (1 + sqrt 5)/2` (§§9.6–10.10): `phi^2 = phi + 1` and
`8/5 < phi < 13/8`, so `R_* = 3 - phi^2 = 2 - phi > 3/8`. -/
lemma golden_ratio_bounds :
    ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 ∧
      8 / 5 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 < 13 / 8 ∧
      3 / 8 < 3 - ((1 + Real.sqrt 5) / 2) ^ 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlow : 11 / 5 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhigh : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by nlinarith
  refine ⟨hsq, by linarith, by linarith, ?_⟩
  rw [hsq]
  linarith

/-- §9.7: with `P_* ≤ phi < 13/8`, `r < phi`, (D9.1) `(P_* - n/c)^2 ≤ 1/2`, `c = 4 - beta` and
`0 < beta < 1`, the order satisfies `n + beta r < 19/2`. -/
lemma exceptional_singleton_size (n beta r P phi : ℝ) (hb : 0 < beta ∧ beta < 1)
    (hP : P ≤ phi) (hphi : phi < 13 / 8) (hr : r < phi) (hD91 : (P - n / (4 - beta)) ^ 2 ≤ 1 / 2) :
    n + beta * r < 19 / 2 := by
  have hc : 0 < 4 - beta := by linarith [hb.2]
  have hgap : n / (4 - beta) - P < 3 / 4 := by
    by_contra h
    push Not at h
    nlinarith
  have hn : n / (4 - beta) < 19 / 8 := by linarith
  rw [div_lt_iff₀ hc] at hn
  have hbr : beta * r < beta * (19 / 8) := mul_lt_mul_of_pos_left (by linarith) hb.1
  linarith

/-- §§9.7–9.8 composed: the exceptional pair with a singleton is impossible. The hypotheses are
`P_* ≤ phi`, `1 < r < phi`, (D9.1), (D9.6), `P_*` the smaller pressure root, the secular equation
for the middle magnitude `mu`, the weight `1/w = 2 + (P_*-1)/(1-mu)`, `UV/h^2 = (P_*-mu)(1-mu)`,
the saving `K ≥ (1 - 2beta/n)(3 - P_*^2)`, `d_*^2 ≤ 1/4` and (D2.1)+(D6.1) with the singleton
square. -/
lemma exceptional_singleton_case_excluded (n beta r P mu a w K ds : ℝ) (hn : 3 ≤ n)
    (hb : 0 < beta ∧ beta < 1) (hP : P ≤ (1 + Real.sqrt 5) / 2) (hr1 : 1 < r)
    (hr : r < (1 + Real.sqrt 5) / 2) (hA : 0 < 1 + r - r ^ 2) (hrP : r < P)
    (hD91 : (P - n / (4 - beta)) ^ 2 ≤ 1 / 2)
    (hD96 : n + beta * r + 1 / (r - 1) = (2 + 3 * r) / (1 + r - r ^ 2))
    (hroot : P ^ 2 * (1 + r - r ^ 2) = (2 + 3 * r) * (P - r))
    (hvertex : P ≤ (2 + 3 * r) / (2 * (1 + r - r ^ 2)))
    (ha : 0 ≤ a) (hmu : 0 ≤ mu ∧ mu < 1)
    (hsec : n = P + 1 + (1 + a) * mu + mu ^ 2 / (P - mu) + mu ^ 2 / (1 - mu))
    (hw0 : 0 < w) (hw1 : w ≤ 1) (hw : 1 / w = 2 + (P - 1) / (1 - mu))
    (hK : (1 - 2 * beta / n) * (3 - P ^ 2) ≤ K) (hds : ds ^ 2 ≤ 1 / 4)
    (hD : 2 * K + beta * ((P - mu) * (1 - mu)) ≤ (4 - beta) * (1 - w) * ds ^ 2) : False := by
  obtain ⟨-, -, hphi13, -⟩ := golden_ratio_bounds
  have hsize := exceptional_singleton_size n beta r P ((1 + Real.sqrt 5) / 2) hb hP hphi13 hr
    hD91
  have hr118 := exceptional_singleton_root_small n beta r hr1 hA hD96 hsize
  have hP117 := exceptional_singleton_pressure_small r P hr1 hr118 hA hroot hvertex
  obtain ⟨-, hUV, hwn⟩ := exceptional_singleton_weight n P mu a ha hmu
    ⟨by linarith, by linarith⟩ hsec
  exact exceptional_singleton_excluded n beta P w K ((P - mu) * (1 - mu)) ds hn hb
    ⟨by linarith, hP117⟩ hK hUV hw0 hw1 (by rw [hw]; exact hwn) hds hD

/-- §9.6, zero sum: both exceptional pairs save `(1 + eta) kappa/h^2 ≥ 2(1 - 2beta/n)(3/8)`;
with `n ≥ 4` this exceeds the (D9.1) allowance `c/8`. -/
lemma zero_sum_exceptional_excluded (n beta K : ℝ) (hn : 4 ≤ n) (hb : 0 < beta ∧ beta < 1)
    (hK : 2 * (1 - 2 * beta / n) * (3 / 8) ≤ K) (hD91 : K ≤ (4 - beta) / 8) : False := by
  have hn0 : 0 < n := by linarith
  have h1 : 2 * beta / n ≤ beta / 2 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    nlinarith [hb.1]
  have h2 := (exceptional_pair_comparisons beta hb).1
  nlinarith

/-- §9.6, positive sum with empty second side: the deficit `Delta ≥ 2(2 - beta) t` with
`t ≥ 3 - phi^2 > 3/8` exceeds the allowance `(4 - beta)/4`. -/
lemma empty_second_side_excluded (beta t Delta : ℝ) (hb : 0 < beta ∧ beta < 1)
    (ht : 3 / 8 < t) (hDelta : 2 * (2 - beta) * t ≤ Delta) (hallow : Delta ≤ (4 - beta) / 4) :
    False := by
  have h2 := (exceptional_pair_comparisons beta hb).2
  have h3 : 2 * (2 - beta) * (3 / 8) < 2 * (2 - beta) * t :=
    mul_lt_mul_of_pos_left ht (by linarith [hb.2])
  linarith

end NLA.SP08.Proof

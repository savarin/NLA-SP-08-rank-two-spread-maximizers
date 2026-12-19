/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ReplacementDeficit

/-! Moving the square from the replacement clique to the Perron root (§9.3), in vertex units:
`C(x) = x^2/(1+ex)`, `eta = e r`, `c = 4 - beta`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- The exact difference quotient of `C(x) = x^2/(1+ex)` (§9.3):
`(1+er)(C(y)-C(x)) = (y^2-x^2) (1+er)/(1+ey) (1+exy/(x+y))/(1+ex)`. -/
lemma clique_cost_difference (e r x y : ℝ) (hx : 0 < x) (hy : 0 < y) (he : 0 ≤ e) :
    (1 + e * r) * (y ^ 2 / (1 + e * y) - x ^ 2 / (1 + e * x)) =
      (y ^ 2 - x ^ 2) * ((1 + e * r) / (1 + e * y) *
        ((1 + e * x * y / (x + y)) / (1 + e * x))) := by
  have h1 : 0 < 1 + e * y := by positivity
  have h2 : 0 < 1 + e * x := by positivity
  have h3 : 0 < x + y := by positivity
  field_simp
  ring

/-- §9.3: for `r ≤ x ≤ y ≤ 2n/3`, with `e/(1+er) ≤ beta/n` and `e < 2/n`,
`(1+er)(C(y)-C(x)) ≥ (c/4)((y-n/c)^2 - (x-n/c)^2)`, `c = 4 - beta`. -/
lemma clique_cost_square_transfer (n beta e r x y : ℝ) (hn : 0 < n) (hb : 0 < beta ∧ beta < 1)
    (he : 0 < e) (hr : 0 < r) (her : e / (1 + e * r) ≤ beta / n) (he2 : e < 2 / n)
    (hrx : r ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * n / 3) :
    (4 - beta) / 4 * ((y - n / (4 - beta)) ^ 2 - (x - n / (4 - beta)) ^ 2) ≤
      (1 + e * r) * (y ^ 2 / (1 + e * y) - x ^ 2 / (1 + e * x)) := by
  have hx : 0 < x := lt_of_lt_of_le hr hrx
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hxy0 : 0 < x + y := by linarith
  have hc : 0 < 4 - beta := by linarith [hb.2]
  have h1r : 0 < 1 + e * r := by positivity
  have h1y : 0 < 1 + e * y := by positivity
  have h1x : 0 < 1 + e * x := by positivity
  rw [clique_cost_difference e r x y hx hy0 he.le]
  -- the target as (y^2 - x^2) times a factor
  have htarget : (4 - beta) / 4 * ((y - n / (4 - beta)) ^ 2 - (x - n / (4 - beta)) ^ 2) =
      (y ^ 2 - x ^ 2) * ((4 - beta) / 4 - n / (2 * (x + y))) := by
    field_simp
    ring
  rw [htarget]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith)
  -- first factor: (1+er)/(1+ey) ≥ 1/(1+2beta/3)
  have hF1 : 3 / (3 + 2 * beta) ≤ (1 + e * r) / (1 + e * y) := by
    have hstep : e * (y - r) ≤ (1 + e * r) * (beta / n) * (y - r) := by
      have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h1r).mp her) (by linarith : 0 ≤ y - r)
      linarith [this]
    have hyn : (beta / n) * (y - r) ≤ 2 * beta / 3 := by
      have : (beta / n) * (y - r) ≤ (beta / n) * y :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hb.1.le hn.le)
      have h2 : (beta / n) * y ≤ (beta / n) * (2 * n / 3) :=
        mul_le_mul_of_nonneg_left hy (div_nonneg hb.1.le hn.le)
      have h3 : (beta / n) * (2 * n / 3) = 2 * beta / 3 := by field_simp
      linarith
    rw [div_le_div_iff₀ (by linarith) h1y]
    have : 1 + e * y ≤ (1 + e * r) * (1 + 2 * beta / 3) := by
      have := mul_le_mul_of_nonneg_left hyn h1r.le
      nlinarith
    nlinarith
  -- second factor: > 2/3
  have hF2 : 2 / 3 ≤ (1 + e * x * y / (x + y)) / (1 + e * x) := by
    have hhalf : x / 2 ≤ x * y / (x + y) := by
      rw [le_div_iff₀ hxy0]
      nlinarith
    have hex : e * x < 4 / 3 := by
      have : e * x < (2 / n) * (2 * n / 3) := by
        calc e * x ≤ e * (2 * n / 3) := mul_le_mul_of_nonneg_left (by linarith) he.le
          _ < (2 / n) * (2 * n / 3) := mul_lt_mul_of_pos_right he2 (by positivity)
      have h4 : (2 / n) * (2 * n / 3) = 4 / 3 := by field_simp; ring
      linarith
    rw [le_div_iff₀ h1x]
    have : e * x * y / (x + y) = e * (x * y / (x + y)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hhalf he.le
    nlinarith
  -- combine: F ≥ 2/(3+2beta) ≥ 5/8 - beta/4 ≥ c/4 - n/(2(x+y))
  have hprod : 2 / (3 + 2 * beta) ≤ (1 + e * r) / (1 + e * y) *
      ((1 + e * x * y / (x + y)) / (1 + e * x)) := by
    have := mul_le_mul hF1 hF2 (by norm_num) (by positivity)
    have h5 : 3 / (3 + 2 * beta) * (2 / 3) = 2 / (3 + 2 * beta) := by
      field_simp
    linarith
  have hmid : 5 / 8 - beta / 4 ≤ 2 / (3 + 2 * beta) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * beta - 1)]
  have hlast : (4 - beta) / 4 - n / (2 * (x + y)) ≤ 5 / 8 - beta / 4 := by
    have : 3 / 8 ≤ n / (2 * (x + y)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  linarith

/-- (D9.4) from (D9.3) (§9.3): if `T R_* + (1+er)(C(Q_*) - C(P_*)) + (c/4)(P_* - n/c)^2 ≤ c/8`
with `(P_* - n/c)^2 ≤ 1/2` from (D9.1), `r ≤ P_* ≤ Q_*`, `T, R_* ≥ 0` and `n ≥ 3`, then
`T R_* + (c/4)(Q_* - n/c)_+^2 ≤ c/8`. In particular `Q_* < 2n/3`. -/
lemma perron_square_bound (n beta e r P Q T Rs : ℝ) (hn : 3 ≤ n) (hb : 0 < beta ∧ beta < 1)
    (he : 0 < e) (hr : 0 < r) (her : e / (1 + e * r) ≤ beta / n) (he2 : e < 2 / n)
    (hrP : r ≤ P) (hPQ : P ≤ Q) (hT : 0 ≤ T) (hRs : 0 ≤ Rs)
    (hD91 : (P - n / (4 - beta)) ^ 2 ≤ 1 / 2)
    (hD93 : T * Rs + (1 + e * r) * (Q ^ 2 / (1 + e * Q) - P ^ 2 / (1 + e * P)) +
      (4 - beta) / 4 * (P - n / (4 - beta)) ^ 2 ≤ (4 - beta) / 8) :
    T * Rs + (4 - beta) / 4 * (max (Q - n / (4 - beta)) 0) ^ 2 ≤ (4 - beta) / 8 := by
  have hn0 : 0 < n := by linarith
  have hc : 0 < 4 - beta := by linarith [hb.2]
  have hc3 : n / (4 - beta) ≤ n / 3 := div_le_div_of_nonneg_left hn0.le (by norm_num)
    (by linarith [hb.2])
  have hP0 : 0 < P := lt_of_lt_of_le hr hrP
  have hTR : 0 ≤ T * Rs := mul_nonneg hT hRs
  have h1r : 0 < 1 + e * r := by positivity
  have hP1 : P - n / (4 - beta) < 1 := by
    by_contra h
    have := mul_le_mul (not_lt.mp h) (not_lt.mp h) zero_le_one (by linarith)
    nlinarith
  have hP23 : P < 2 * n / 3 := by linarith
  have hCmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 2 / (1 + e * x) ≤ y ^ 2 / (1 + e * y) :=
    fun x y hx hxy => clique_cost_mono e x y he.le hx hxy
  have hsqP := sq_nonneg (P - n / (4 - beta))
  -- Q < 2n/3
  have hQ23 : Q < 2 * n / 3 := by
    by_contra hQ
    push Not at hQ
    have htr := clique_cost_square_transfer n beta e r P (2 * n / 3) hn0 hb he hr her he2 hrP
      hP23.le le_rfl
    have hmono := hCmono (2 * n / 3) Q (by positivity) hQ
    have hmono' := mul_le_mul_of_nonneg_left (sub_le_sub_right hmono (P ^ 2 / (1 + e * P))) h1r.le
    have hgap : 1 ≤ 2 * n / 3 - n / (4 - beta) := by linarith
    have hgap2 : 1 ≤ (2 * n / 3 - n / (4 - beta)) ^ 2 := by nlinarith
    nlinarith
  rcases le_or_gt (n / (4 - beta)) Q with hQc | hQc
  · have hmax : max (Q - n / (4 - beta)) 0 = Q - n / (4 - beta) := max_eq_left (by linarith)
    rw [hmax]
    have htr := clique_cost_square_transfer n beta e r P Q hn0 hb he hr her he2 hrP hPQ hQ23.le
    linarith
  · have hmax : max (Q - n / (4 - beta)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    have hmono := hCmono P Q hP0.le hPQ
    have hcost : 0 ≤ (1 + e * r) * (Q ^ 2 / (1 + e * Q) - P ^ 2 / (1 + e * P)) :=
      mul_nonneg h1r.le (by linarith)
    have := mul_nonneg hc.le hsqP
    nlinarith

/-- (D9.5) from (D9.4) (§9.3): with `T = 1 - beta + beta d/n`, `d ≥ 0` outside vertices and
`R_* ≥ 1/2`, `(d/n) R_* + (3/4)(Q_* - n/3)_+^2 ≤ 3/8`. -/
lemma perron_square_bound_half (n beta Q d Rs : ℝ) (hn : 0 < n) (hb : 0 < beta ∧ beta < 1)
    (hd : 0 ≤ d) (hRs : 1 / 2 ≤ Rs)
    (hD94 : (1 - beta + beta * (d / n)) * Rs + (4 - beta) / 4 * (max (Q - n / (4 - beta)) 0) ^ 2 ≤
      (4 - beta) / 8) :
    (d / n) * Rs + 3 / 4 * (max (Q - n / 3) 0) ^ 2 ≤ 3 / 8 := by
  have hc : 0 < 4 - beta := by linarith [hb.2]
  have hc3 : n / (4 - beta) ≤ n / 3 := div_le_div_of_nonneg_left hn.le (by norm_num)
    (by linarith [hb.2])
  have hmax : max (Q - n / 3) 0 ≤ max (Q - n / (4 - beta)) 0 :=
    max_le_max (by linarith) le_rfl
  have hmax0 : 0 ≤ max (Q - n / 3) 0 := le_max_right _ _
  have hsq : (max (Q - n / 3) 0) ^ 2 ≤ (max (Q - n / (4 - beta)) 0) ^ 2 :=
    pow_le_pow_left₀ hmax0 hmax 2
  have hdn : 0 ≤ d / n := div_nonneg hd hn.le
  have h1 : (1 - beta) / 2 + beta * (d / n) * Rs ≤ (1 - beta + beta * (d / n)) * Rs := by
    nlinarith [hb.2]
  have h2 : 3 * beta / 4 * (max (Q - n / 3) 0) ^ 2 ≤
      (4 - beta) / 4 * (max (Q - n / (4 - beta)) 0) ^ 2 := by
    have := sq_nonneg (max (Q - n / 3) 0)
    have h3 : 3 * beta / 4 ≤ (4 - beta) / 4 := by linarith [hb.2]
    nlinarith
  have hsum : beta * ((d / n) * Rs + 3 / 4 * (max (Q - n / 3) 0) ^ 2) ≤ beta * (3 / 8) := by
    nlinarith
  exact le_of_mul_le_mul_left hsum hb.1

/-- §9.4, the scalar contradiction: with `d = n - m ≥ 1` outside vertices (`n ≥ 4` when
`d = 1`), `R_* ≥ 15/16` and `R_* ≥ m - Q_*`, the inequality (D9.5) fails. -/
lemma large_error_excluded (n m Q Rs : ℝ) (hn : 0 < n) (hd : 1 ≤ n - m)
    (hd' : 2 ≤ n - m ∨ (n - m = 1 ∧ 4 ≤ n)) (hRs : 15 / 16 ≤ Rs) (hRm : m - Q ≤ Rs)
    (hD95 : ((n - m) / n) * Rs + 3 / 4 * (max (Q - n / 3) 0) ^ 2 ≤ 3 / 8) : False := by
  set d := n - m with hdd
  set al := d / n with hal
  have hal0 : 0 < al := div_pos (by linarith) hn
  have hmax0 : 0 ≤ max (Q - n / 3) 0 := le_max_right _ _
  have hsq0 : 0 ≤ 3 / 4 * (max (Q - n / 3) 0) ^ 2 := by positivity
  -- alpha ≤ 2/5
  have hal25 : al ≤ 2 / 5 := by
    have := mul_le_mul_of_nonneg_left hRs hal0.le
    linarith
  have hdal : al * n = d := by
    rw [hal]
    field_simp
  -- the lower bound d(2/3 - alpha) - alpha^2/3
  have hlow : d * (2 / 3 - al) - al ^ 2 / 3 ≤ al * Rs + 3 / 4 * (max (Q - n / 3) 0) ^ 2 := by
    have h1 : al * (m - Q) ≤ al * Rs := mul_le_mul_of_nonneg_left hRm hal0.le
    have h2 : al * (m - Q) = d * (2 / 3 - al) - al * (Q - n / 3) := by
      have hm : m = n - d := by rw [hdd]; ring
      rw [hm]
      linear_combination (2 / 3 : ℝ) * hdal
    have h3 : -(al ^ 2 / 3) ≤ -al * (Q - n / 3) + 3 / 4 * (max (Q - n / 3) 0) ^ 2 := by
      rcases le_or_gt 0 (Q - n / 3) with hz | hz
      · rw [max_eq_left hz]
        nlinarith [sq_nonneg (Q - n / 3 - 2 * al / 3)]
      · rw [max_eq_right hz.le]
        nlinarith
    linarith
  rcases hd' with h2 | ⟨h1, h4⟩
  · have : 12 / 25 ≤ d * (2 / 3 - al) - al ^ 2 / 3 := by
      nlinarith
    linarith
  · have hal14 : al ≤ 1 / 4 := by
      rw [hal, h1, div_le_iff₀ hn]
      linarith
    have : 19 / 48 ≤ d * (2 / 3 - al) - al ^ 2 / 3 := by
      rw [h1]
      nlinarith
    linarith

/-- §9.5, the final comparison: `(8/15)/(1 + 2 beta/5) > c/8` for `0 < beta < 1`. -/
lemma missing_loop_comparison (beta : ℝ) (hb : 0 < beta ∧ beta < 1) :
    (4 - beta) / 8 < (8 / 15) / (1 + 2 * beta / 5) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (beta - 3 / 4)]

/-- §9.6, the two final comparisons: `2(1 - beta/2)(3/8) > c/8` and `(3/4)(2 - beta) > c/4`. -/
lemma exceptional_pair_comparisons (beta : ℝ) (hb : 0 < beta ∧ beta < 1) :
    (4 - beta) / 8 < 2 * (1 - beta / 2) * (3 / 8) ∧ (4 - beta) / 4 < 3 / 4 * (2 - beta) := by
  constructor <;> linarith [hb.2]

/-- (D9.2), the scalar step (§9.2): from `g ≥ 1 - beta + eta X` (positivity of the resolvent on the
first component), the exterior bound `X ≥ d h/(1 + eta)` and `eta h ≥ beta/n`,
`(1 + eta) g ≥ 1 - beta (n - d)/n`. -/
lemma exterior_saving_lower (n beta eta h d g X : ℝ) (hn : 0 < n) (hb : 0 ≤ beta ∧ beta ≤ 1)
    (heta : 0 ≤ eta) (hd : 0 ≤ d) (hg : 1 - beta + eta * X ≤ g)
    (hX : d * h / (1 + eta) ≤ X) (he : beta / n ≤ eta * h) :
    1 - beta * (n - d) / n ≤ (1 + eta) * g := by
  have h1 : 0 < 1 + eta := by linarith
  have hX' : d * h ≤ (1 + eta) * X := by
    rw [div_le_iff₀ h1] at hX
    linarith
  have hstep : (1 + eta) * (1 - beta + eta * X) ≤ (1 + eta) * g :=
    mul_le_mul_of_nonneg_left hg h1.le
  have hext : eta * (d * h) ≤ eta * ((1 + eta) * X) := mul_le_mul_of_nonneg_left hX' heta
  have hdn : beta * d / n ≤ d * (eta * h) := by
    have := mul_le_mul_of_nonneg_left he hd
    have heq : d * (beta / n) = beta * d / n := by ring
    linarith
  have hfirst : 1 - beta ≤ (1 + eta) * (1 - beta) := by nlinarith [hb.2]
  have heq : 1 - beta * (n - d) / n = 1 - beta + beta * d / n := by
    field_simp
    ring
  nlinarith

/-- (D9.3), the scalar combination (§9.2): the saving `kappa ≥ C_diff + g R_*`, the bound
`(1 + eta) g ≥ T` of (D9.2), `R_* ≥ 0`, and (D6.1) with the first square of (D2.1) at weight
`≥ 1/2`, `2(1 + eta) kappa + (c/2) S ≤ c/4`, give `T R_* + (1 + eta) C_diff + (c/4) S ≤ c/8`. -/
lemma D93_of_parts (eta kappa Cdiff g Rs T S c : ℝ) (heta : 0 ≤ eta)
    (hK : Cdiff + g * Rs ≤ kappa) (hg : T ≤ (1 + eta) * g) (hRs : 0 ≤ Rs)
    (hD : 2 * (1 + eta) * kappa + c / 2 * S ≤ c / 4) :
    T * Rs + (1 + eta) * Cdiff + c / 4 * S ≤ c / 8 := by
  have h1 : 0 < 1 + eta := by linarith
  have hK' : (1 + eta) * (Cdiff + g * Rs) ≤ (1 + eta) * kappa := mul_le_mul_of_nonneg_left hK h1.le
  have hT : T * Rs ≤ (1 + eta) * g * Rs := mul_le_mul_of_nonneg_right hg hRs
  nlinarith

end NLA.SP08.Proof

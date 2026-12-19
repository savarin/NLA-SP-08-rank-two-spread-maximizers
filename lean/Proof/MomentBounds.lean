/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SecondComponentPressure

/-! The case `k ≥ 4` (§§10.6–10.8), as scalar steps: with `p = 1 + s`, `b = 1 - t`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- §10.6: from `3s + 4t < 1` (that is `b/p > 3/4`) and the first bound of (D10.3),
`1 - s/t < s(3s + t)`, the second clique satisfies `b = 1 - t > 17/20`. -/
lemma large_k_second_size (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 3 * s + 4 * t < 1)
    (hD103 : 1 - s / t < s * (3 * s + t)) : t < 3 / 20 := by
  by_contra h
  push Not at h
  have hs2 : s < 2 / 15 := by linarith
  have hratio : s / t < 8 / 9 := by
    rw [div_lt_iff₀ ht]
    linarith
  have hsum : 3 * s + t < 11 / 20 := by linarith
  have hprod : s * (3 * s + t) < 2 / 15 * (11 / 20) := by
    apply mul_lt_mul' hs2.le hsum (by positivity) (by norm_num)
  linarith

/-- §10.6: for `k ≥ 4` the second bound of (D10.3),
`s/t < 1 + s((2 sqrt 2/k)(1 + s) - 2s)`, gives `s/t < 10/9`. -/
lemma large_k_ratio (k s t : ℝ) (hk : 4 ≤ k) (hs : 0 < s)
    (hD103 : s / t < 1 + s * ((2 * Real.sqrt 2 / k) * (1 + s) - 2 * s)) : s / t < 10 / 9 := by
  have hsqrt : Real.sqrt 2 < 10 / 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hk0 : 0 < k := by linarith
  have hcoef : 2 * Real.sqrt 2 / k < 5 / 7 := by
    rw [div_lt_iff₀ hk0]
    nlinarith [Real.sqrt_nonneg 2]
  have h1 : s * ((2 * Real.sqrt 2 / k) * (1 + s) - 2 * s) < s * (5 / 7 - 9 * s / 7) := by
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith
  nlinarith [sq_nonneg (s - 5 / 18)]

/-- §10.6: (D10.4) with `k ≥ 4`, `t/s > 9/10` and `b/p > 3/4` gives `A_* > 6`. -/
lemma large_k_A_lower (k ts bp A : ℝ) (hk : 4 ≤ k) (hts : 9 / 10 < ts) (hbp : 3 / 4 < bp)
    (hA : 1 / 4 + k ^ 2 / 16 * ((1 + ts) ^ 2 + 4 * bp ^ 2) < A) : 6 < A := by
  have hk2 : 1 ≤ k ^ 2 / 16 := by nlinarith
  have hin : 6 - 1 / 4 < (1 + ts) ^ 2 + 4 * bp ^ 2 := by nlinarith
  have : (1 + ts) ^ 2 + 4 * bp ^ 2 ≤ k ^ 2 / 16 * ((1 + ts) ^ 2 + 4 * bp ^ 2) := by
    have h0 : 0 ≤ (1 + ts) ^ 2 + 4 * bp ^ 2 := by positivity
    nlinarith
  linarith

/-- §10.6: from (D10.6) in mass units, `(1 - beta) M ≤ b^2 + (h^2/4)(1 - beta A_*)`, with
`A_* > 6`, `beta A_* ≤ 1`, `beta > 0` and `h^2 < b^2/9`, the moment satisfies `M < (6/5) b^2`. -/
lemma large_k_moment (beta A M b h : ℝ) (hb : 0 < beta) (hA : 6 < A) (hbA : beta * A ≤ 1)
    (hh : h ^ 2 < b ^ 2 / 9) (hM : (1 - beta) * M ≤ b ^ 2 + h ^ 2 / 4 * (1 - beta * A)) :
    M < 6 / 5 * b ^ 2 := by
  have h6 : 6 * beta < 1 := by nlinarith
  have hb1 : 0 < 1 - beta := by linarith
  have hh0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hb2 : 0 < b ^ 2 := by linarith
  have hfirst : h ^ 2 / 4 * (1 - beta * A) ≤ b ^ 2 / 36 * (1 - beta * A) := by
    have := mul_le_mul_of_nonneg_right hh.le (by linarith : (0 : ℝ) ≤ 1 - beta * A)
    linarith
  have hsecond : b ^ 2 / 36 * (1 - beta * A) < b ^ 2 / 36 * (1 - 6 * beta) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    nlinarith
  have hthird : b ^ 2 + b ^ 2 / 36 * (1 - 6 * beta) < 6 / 5 * (1 - beta) * b ^ 2 := by
    nlinarith
  have : (1 - beta) * M < (1 - beta) * (6 / 5 * b ^ 2) := by nlinarith
  exact lt_of_mul_lt_mul_left this hb1.le

/-- §10.7, the endpoint comparison: for `17/20 ≤ b < 1`,
`6/5 + 2((43/20) b + (6/5) b^2) < 1/(1 - b)`. -/
lemma large_k_resolvent_gap (b : ℝ) (hb : 17 / 20 ≤ b) (hb1 : b < 1) :
    6 / 5 + 2 * (43 / 20 * b + 6 / 5 * b ^ 2) < 1 / (1 - b) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b - 17 / 20) (by linarith : (0 : ℝ) ≤ 1 - b),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ b - 17 / 20) (by linarith : (0 : ℝ) ≤ 1 - b))
      (by linarith : (0 : ℝ) ≤ b)]

/-- §10.8: for `17/20 < b < 1` and `T < 4b`, the factor of (D10.7) satisfies
`1 + (1 - b)(T - b) < 25/18`. -/
lemma large_k_frobenius_factor (b T : ℝ) (hb : 17 / 20 < b) (hb1 : b < 1)
    (hT : T < 4 * b) : 1 + (1 - b) * (T - b) < 25 / 18 := by
  have h1 : (1 - b) * (T - b) < (1 - b) * (3 * b) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h2 : (1 - b) * (3 * b) < 3 * (17 / 20) * (3 / 20) := by
    nlinarith
  linarith

/-- §10.8: both Frobenius-error ranges give (D10.8) for `k ≥ 4`. With `17/20 < b < 1`,
`h^2 < b^2/9`, `q^2 = b^2 - lam h^2 R_*`, `0 ≤ lam`, (D10.7) as `lam ≤ X(1 - q^2)` with
`0 ≤ X < 25/18`, `q^2 > 2/5`, `R_* ≥ 5/8` and `A_* > 6`:
`(1 - lam) R_* > 1/4` and `1 - lam > 1/A_*`. -/
lemma large_k_D108 (b h q2 lam Rs A X : ℝ) (hb : 17 / 20 < b) (hh : h ^ 2 < b ^ 2 / 9)
    (hq : q2 = b ^ 2 - lam * h ^ 2 * Rs) (hlam0 : 0 ≤ lam) (hX0 : 0 ≤ X) (hX : X < 25 / 18)
    (hD107 : lam ≤ X * (1 - q2)) (hq25 : 2 / 5 < q2) (hRs : 5 / 8 ≤ Rs) (hA : 6 < A) :
    1 / 4 < (1 - lam) * Rs ∧ 1 / A < 1 - lam := by
  have hA6 : 1 / A < 1 / 6 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hlam56 : lam < 5 / 6 := by
    have : X * (1 - q2) < 25 / 18 * (3 / 5) := by
      rcases le_or_gt (1 - q2) 0 with hneg | hpos
      · nlinarith
      · have h1 : X * (1 - q2) ≤ X * (3 / 5) := mul_le_mul_of_nonneg_left (by linarith) hX0
        nlinarith
    linarith
  rcases le_or_gt (3 / 2) Rs with hbig | hsmall
  · constructor
    · nlinarith
    · linarith
  · have hh0 : 0 ≤ h ^ 2 := sq_nonneg h
    have hlam1 : lam < 1 := by linarith
    have hRs0 : 0 ≤ Rs := by linarith
    have hlR : lam * Rs ≤ 3 / 2 := by nlinarith
    have hq35 : 3 / 5 < q2 := by
      have : lam * h ^ 2 * Rs ≤ 3 / 2 * h ^ 2 := by nlinarith
      nlinarith
    have hlam59 : lam < 3 / 5 := by
      have : X * (1 - q2) < 25 / 18 * (2 / 5) := by
        rcases le_or_gt (1 - q2) 0 with hneg | hpos
        · nlinarith
        · have h1 : X * (1 - q2) ≤ X * (2 / 5) := mul_le_mul_of_nonneg_left (by linarith) hX0
          nlinarith
      linarith
    constructor
    · nlinarith
    · linarith

/-- §10.9: when `T ≤ 3q/2` (with `0 < q ≤ b < 1`), the first bound of (D10.7),
`lam ≤ (1 + (1-b)(T-b))(1-q)(b+q)/(b+q-bq)`, sharpens to `lam ≤ 1 - q^2`. -/
lemma small_component_lambda (q b T lam : ℝ) (hq : 0 < q) (hqb : q ≤ b) (hb1 : b < 1)
    (hT : T ≤ 3 * q / 2)
    (hD107 : lam ≤ (1 + (1 - b) * (T - b)) * (1 - q) * (b + q) / (b + q - b * q)) :
    lam ≤ 1 - q ^ 2 := by
  have hden : 0 < b + q - b * q := by nlinarith
  have hkey : (T - b) * (b + q) ≤ q ^ 2 := by
    have h1 : (T - q) * (2 * q) - (T - b) * (b + q) = (b - q) * (b + 2 * q - T) := by ring
    have h2 : 0 ≤ (b - q) * (b + 2 * q - T) := mul_nonneg (by linarith) (by linarith)
    have h3 : (T - q) * (2 * q) ≤ q ^ 2 := by nlinarith
    linarith
  have hfrac : (1 + (1 - b) * (T - b)) * (1 - q) * (b + q) / (b + q - b * q) ≤ 1 - q ^ 2 := by
    rw [div_le_iff₀ hden]
    have h1q : 0 ≤ 1 - q := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    have : (1 - q ^ 2) * (b + q - b * q) - (1 + (1 - b) * (T - b)) * (1 - q) * (b + q) =
        (1 - q) * (1 - b) * (q ^ 2 - (T - b) * (b + q)) := by ring
    nlinarith [mul_nonneg (mul_nonneg h1q h1b) (by linarith : 0 ≤ q ^ 2 - (T - b) * (b + q))]
  linarith

/-- §10.7: for `0 < T`, `M ≤ T^2`, `T < 4b` and `M < (6/5) b^2`,
`(T + M/T)/2 < (43/20) b`. -/
lemma large_k_mean_bound (T M b : ℝ) (hT : 0 < T) (hMT : M ≤ T ^ 2) (hTb : T < 4 * b)
    (hM : M < 6 / 5 * b ^ 2) : (T + M / T) / 2 < 43 / 20 * b := by
  have hb : 0 < b := by linarith
  have hmono : T + M / T ≤ 4 * b + M / (4 * b) := by
    have hkey : 4 * b + M / (4 * b) - (T + M / T) = (4 * b - T) * (1 - M / (4 * b * T)) := by
      field_simp
      ring
    have h1 : 0 ≤ 1 - M / (4 * b * T) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * b - T) h1]
  have h2 : M / (4 * b) < 6 / 5 * b ^ 2 / (4 * b) := div_lt_div_of_pos_right hM (by positivity)
  have h3 : 6 / 5 * b ^ 2 / (4 * b) = 3 / 10 * b := by
    field_simp
    ring
  linarith

/-- §10.7: `q^2 > 2/5` for `k ≥ 4`. From (D10.9) `(1 - q^2)(G - M) ≤ T_2 + T_3`, the moment bounds
`T_2 ≤ M(T + M/T)/2`, `T_3 ≤ M^2`, `M ≤ T^2`, `T < 4b`, `0 ≤ M < (6/5) b^2`, `G = b^2/(1-b)`
and `17/20 < b < 1`. -/
lemma large_k_q_lower (q2 G M T T2 T3 b : ℝ) (hb : 17 / 20 < b) (hb1 : b < 1) (hT : 0 < T)
    (hMT : M ≤ T ^ 2) (hTb : T < 4 * b) (hM0 : 0 ≤ M) (hM : M < 6 / 5 * b ^ 2)
    (hG : G = b ^ 2 / (1 - b)) (hT2 : T2 ≤ M * ((T + M / T) / 2)) (hT3 : T3 ≤ M ^ 2)
    (hD109 : (1 - q2) * (G - M) ≤ T2 + T3) : 2 / 5 < q2 := by
  by_contra hq
  push Not at hq
  have hb0 : 0 < b := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hGb : G * (1 - b) = b ^ 2 := by
    rw [hG]
    field_simp
  have hGM : 0 ≤ G - M := by
    have : 6 / 5 * b ^ 2 ≤ G := by
      rw [hG, le_div_iff₀ h1b]
      nlinarith
    linarith
  have hlow : 3 / 5 * (G - M) ≤ T2 + T3 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 3 / 5 ≤ 1 - q2) hGM
    linarith
  have hmean := large_k_mean_bound T M b hT hMT hTb hM
  have hT2' : T2 ≤ M * (43 / 20 * b) := by
    have := mul_le_mul_of_nonneg_left hmean.le hM0
    linarith
  have hT3' : M ^ 2 ≤ (6 / 5 * b ^ 2) ^ 2 := pow_le_pow_left₀ hM0 hM.le 2
  have hT2'' : M * (43 / 20 * b) < 6 / 5 * b ^ 2 * (43 / 20 * b) :=
    mul_lt_mul_of_pos_right hM (by positivity)
  -- G < b^2 (6/5 + 2((43/20) b + (6/5) b^2))
  have hGup : G < b ^ 2 * (6 / 5 + 2 * (43 / 20 * b + 6 / 5 * b ^ 2)) := by
    have : G ≤ M + 5 / 3 * (T2 + T3) := by linarith
    nlinarith
  have hgap := large_k_resolvent_gap b hb.le hb1
  have hGdiv : G = b ^ 2 * (1 / (1 - b)) := by
    rw [hG]
    ring
  rw [hGdiv] at hGup
  have := lt_of_mul_lt_mul_left hGup (sq_nonneg b)
  linarith

/-- §10.7, the third moment: for a matrix with entries in `[0, 1]` and row sums `r_i`,
`T_3 = ∑_{i,j} r_i D_ij r_j ≤ (∑_{i,j} D_ij)^2`, since `D ≤ J` entrywise and `D 1 ≥ 0`. -/
lemma moment_three_le {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (h01 : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    ∑ i, ∑ j, (∑ k, D i k) * D i j * (∑ l, D j l) ≤ (∑ i, ∑ j, D i j) ^ 2 := by
  have hr : ∀ i, 0 ≤ ∑ k, D i k := fun i => Finset.sum_nonneg fun k _ => (h01 i k).1
  have hterm : ∀ i j, (∑ k, D i k) * D i j * (∑ l, D j l) ≤ (∑ k, D i k) * (∑ l, D j l) := by
    intro i j
    have h1 : (∑ k, D i k) * D i j ≤ (∑ k, D i k) * 1 :=
      mul_le_mul_of_nonneg_left (h01 i j).2 (hr i)
    have := mul_le_mul_of_nonneg_right h1 (hr j)
    linarith
  calc ∑ i, ∑ j, (∑ k, D i k) * D i j * (∑ l, D j l)
      ≤ ∑ i, ∑ j, (∑ k, D i k) * (∑ l, D j l) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i, ∑ j, D i j) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- §10.7, the second moment: for a symmetric matrix on `m > 0` vertices with row sums `r_i` and
entry sum `S`, `∑ D_ij^2 ≥ 2 (∑ r_i^2)/m - S^2/m^2`, from
`∑_{i,j} (D_ij - r_i/m - r_j/m + S/m^2)^2 ≥ 0`. -/
lemma moment_two_le {m : ℕ} (hm : 0 < m) (D : Matrix (Fin m) (Fin m) ℝ)
    (hsymm : ∀ i j, D i j = D j i) :
    2 * (∑ i, (∑ j, D i j) ^ 2) / m - (∑ i, ∑ j, D i j) ^ 2 / (m : ℝ) ^ 2 ≤
      ∑ i, ∑ j, D i j ^ 2 := by
  set T : ℝ := (m : ℝ) with hTdef
  have hT : 0 < T := by rw [hTdef]; exact_mod_cast hm
  set r : Fin m → ℝ := fun i => ∑ j, D i j with hr
  set S : ℝ := ∑ i, r i with hS
  have hSD : (∑ i, ∑ j, D i j) = S := rfl
  have hcol : ∀ j, ∑ i, D i j = r j := by
    intro j
    simp only [hr]
    exact Finset.sum_congr rfl fun i _ => hsymm i j
  have hcard : ∀ c : ℝ, ∑ _j : Fin m, c = T * c := by
    intro c
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hTdef]
  have hexp : ∀ i j, (D i j - r i / T - r j / T + S / T ^ 2) ^ 2 =
      D i j ^ 2 + (r i / T) ^ 2 + (r j / T) ^ 2 + (S / T ^ 2) ^ 2 - 2 * (D i j * (r i / T)) -
        2 * (D i j * (r j / T)) + 2 * (D i j * (S / T ^ 2)) + 2 * (r i / T * (r j / T)) -
        2 * (r i / T * (S / T ^ 2)) - 2 * (r j / T * (S / T ^ 2)) := by
    intro i j
    ring
  have P1 : ∑ i : Fin m, ∑ _j : Fin m, (r i / T) ^ 2 = (∑ i, r i ^ 2) / T := by
    simp only [hcard, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have P2 : ∑ _i : Fin m, ∑ j : Fin m, (r j / T) ^ 2 = (∑ i, r i ^ 2) / T := by
    rw [hcard, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have P3 : ∑ _i : Fin m, ∑ _j : Fin m, (S / T ^ 2) ^ 2 = S ^ 2 / T ^ 2 := by
    rw [hcard, hcard]
    field_simp
  have P4 : ∑ i, ∑ j, D i j * (r i / T) = (∑ i, r i ^ 2) / T := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    simp only [hr]
    ring
  have P5 : ∑ i, ∑ j, D i j * (r j / T) = (∑ i, r i ^ 2) / T := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j]
    ring
  have P6 : ∑ i, ∑ j, D i j * (S / T ^ 2) = S ^ 2 / T ^ 2 := by
    simp only [← Finset.sum_mul]
    rw [hSD]
    ring
  have P7 : ∑ i, r i / T * ∑ j, r j / T = S ^ 2 / T ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← hS]
    ring
  have P8 : ∑ i : Fin m, r i / T * ∑ _j : Fin m, S / T ^ 2 = S ^ 2 / T ^ 2 := by
    rw [hcard, ← Finset.sum_mul, ← Finset.sum_div, ← hS]
    field_simp
  have P9 : ∑ _i : Fin m, ∑ j : Fin m, r j / T * (S / T ^ 2) = S ^ 2 / T ^ 2 := by
    rw [hcard, ← Finset.sum_mul, ← Finset.sum_div, ← hS]
    field_simp
  have htot : ∑ i, ∑ j, (D i j - r i / T - r j / T + S / T ^ 2) ^ 2 =
      ∑ i, ∑ j, D i j ^ 2 - 2 * (∑ i, r i ^ 2) / T + S ^ 2 / T ^ 2 := by
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [P1, P2, P3, P4, P5, P6, P7, P8, P9]
    ring
  have hnn : 0 ≤ ∑ i, ∑ j, (D i j - r i / T - r j / T + S / T ^ 2) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [htot] at hnn
  have hr2 : (∑ i, (∑ j, D i j) ^ 2) = ∑ i, r i ^ 2 := rfl
  rw [hr2]
  linarith

/-- §10.7: for a symmetric `0/1` matrix on `T = m > 0` vertices, `M = ∑ D_ij^2` equals the entry
sum, and the second moment `T_2 = ∑ r_i^2` satisfies `T_2 ≤ M (T + M/T)/2`. -/
lemma moment_two_bound {m : ℕ} (hm : 0 < m) (D : Matrix (Fin m) (Fin m) ℝ)
    (hsymm : ∀ i j, D i j = D j i) (hbin : ∀ i j, D i j = 0 ∨ D i j = 1) :
    ∑ i, (∑ j, D i j) ^ 2 ≤
      (∑ i, ∑ j, D i j ^ 2) * ((m + (∑ i, ∑ j, D i j ^ 2) / m) / 2) := by
  have hT : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : ∀ i j, D i j ^ 2 = D i j := by
    intro i j
    rcases hbin i j with h | h <;> simp [h]
  have hSM : (∑ i, ∑ j, D i j) = ∑ i, ∑ j, D i j ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hsq i j).symm
  have h := moment_two_le hm D hsymm
  rw [hSM] at h
  set M := ∑ i, ∑ j, D i j ^ 2
  set T2 := ∑ i, (∑ j, D i j) ^ 2
  have hgoal : M * ((m + M / m) / 2) = (m : ℝ) / 2 * (M + M ^ 2 / (m : ℝ) ^ 2) := by
    field_simp
  rw [hgoal]
  have h2 : 2 * T2 / m ≤ M + M ^ 2 / (m : ℝ) ^ 2 := by linarith
  rw [div_le_iff₀ hT] at h2
  nlinarith

end NLA.SP08.Proof

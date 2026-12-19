/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MomentBounds

/-! The integer cases `k = 2` and `k = 3` (§§10.10–10.12), as scalar steps. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- §10.10: for `k = 2`, with `0 < s < 1/4`, `b/p > 4/5` and (D10.3)
`s/t < 1 + s(sqrt 2 (1 + s) - 2s)`, (D10.4) gives `A_* > 31/20`. -/
lemma k2_A_lower (s t bp A : ℝ) (hs : 0 < s) (hs4 : s < 1 / 4) (ht : 0 < t) (hbp : 4 / 5 < bp)
    (hD103 : s / t < 1 + s * (Real.sqrt 2 * (1 + s) - 2 * s))
    (hA : 1 / 4 + 2 ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * bp ^ 2) < A) : 31 / 20 < A := by
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq0 := Real.sqrt_nonneg 2
  have h0 : s * (Real.sqrt 2 * (1 + s) - 2 * s) ≤ Real.sqrt 2 * s := by
    nlinarith [mul_nonneg hs.le hs.le]
  have h1 : Real.sqrt 2 * s < 1 / 2 := by nlinarith
  have hst : s / t < 3 / 2 := by linarith
  have hst0 : 0 < s / t := div_pos hs ht
  have hinv : t / s * (s / t) = 1 := by field_simp
  have hts : 2 / 3 < t / s := by nlinarith
  have h1 : 25 / 9 < (1 + t / s) ^ 2 := by nlinarith
  have h2 : 64 / 25 < 4 * bp ^ 2 := by nlinarith
  nlinarith

/-- §10.10: for `k = 2` (the exceptional pair, `R_* = 2 - phi`), with `phi^2 = phi + 1`,
`8/5 < phi < 2`, `0 < r < 2`, `1 - lam ≥ (phi/r)^2` (§10.9) and `A_* > 31/20`, (D10.8) holds. -/
lemma k2_D108 (phi r lam Rs A : ℝ) (hphi : phi ^ 2 = phi + 1) (hphi8 : 8 / 5 < phi)
    (hphi2 : phi < 2) (hr0 : 0 < r) (hr : r < 2) (hlam : (phi / r) ^ 2 ≤ 1 - lam)
    (hRs : Rs = 2 - phi) (hA : 31 / 20 < A) :
    1 / 4 < (1 - lam) * Rs ∧ 1 / A < 1 - lam := by
  have hq : phi / 2 < phi / r := div_lt_div_of_pos_left (by linarith) hr0 hr
  have hq2 : (phi / 2) ^ 2 < (phi / r) ^ 2 := pow_lt_pow_left₀ hq (by linarith) (by norm_num)
  have hident : (phi / 2) ^ 2 * (2 - phi) = 1 / 4 := by
    linear_combination (-(phi - 1) / 4) * hphi
  rw [hRs]
  constructor
  · have h2 : 0 < 2 - phi := by linarith
    have := mul_lt_mul_of_pos_right (lt_of_lt_of_le hq2 hlam) h2
    linarith
  · have hA' : 1 / A < 20 / 31 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have : 13 / 20 < (phi / 2) ^ 2 := by nlinarith
    linarith

/-- §10.11: for `k = 3`, with `b/p > 2/3` and (D10.3)
`s/t < 1 + s((2 sqrt 2/3)(1 + s) - 2s)`, (D10.4) gives `A_* > 3`. -/
lemma k3_A_lower (s t bp A : ℝ) (hs : 0 < s) (ht : 0 < t) (hbp : 2 / 3 < bp)
    (hD103 : s / t < 1 + s * ((2 * Real.sqrt 2 / 3) * (1 + s) - 2 * s))
    (hA : 1 / 4 + 3 ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * bp ^ 2) < A) : 3 < A := by
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq0 := Real.sqrt_nonneg 2
  have hcoef : s * ((2 * Real.sqrt 2 / 3) * (1 + s) - 2 * s) < s * (1 - s) := by
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith
  have hst : s / t < 5 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hst0 : 0 < s / t := div_pos hs ht
  have hinv : t / s * (s / t) = 1 := by field_simp
  have hts : 4 / 5 < t / s := by nlinarith
  have h1 : 81 / 25 < (1 + t / s) ^ 2 := by nlinarith
  have h2 : 16 / 9 < 4 * bp ^ 2 := by nlinarith
  nlinarith

/-- §10.11: for `k = 3` with exactly three active vertices, `1 - lam ≥ q^2 > 4/9` and either
`R_* ≥ 15/16` or the missing-loop product `q^2 R_* = 4/r^2` with `0 < r < 3`; with `A_* > 3`,
(D10.8) holds. -/
lemma k3_three_vertices_D108 (q2 lam Rs A r : ℝ) (hq : 4 / 9 < q2) (hlam : q2 ≤ 1 - lam)
    (hRs0 : 0 ≤ Rs) (hA : 3 < A)
    (hcase : 15 / 16 ≤ Rs ∨ (q2 * Rs = 4 / r ^ 2 ∧ 0 < r ∧ r < 3)) :
    1 / 4 < (1 - lam) * Rs ∧ 1 / A < 1 - lam := by
  have hA' : 1 / A < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨?_, by linarith⟩
  have hprod : q2 * Rs ≤ (1 - lam) * Rs := mul_le_mul_of_nonneg_right hlam hRs0
  rcases hcase with hR | ⟨heq, hr0, hr3⟩
  · nlinarith
  · have : 4 / 9 < 4 / r ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith

/-- §10.12: the looped universal vertex with `m - 1` unlooped neighbours has root
`(1 + sqrt(4m - 3))/2`; for `m ≥ 4` it exceeds `23/10`, and a root below `3` forces `m < 7`. -/
lemma universal_vertex_root_bounds (m : ℝ) (hm : 4 ≤ m) :
    23 / 10 < (1 + Real.sqrt (4 * m - 3)) / 2 ∧
      ((1 + Real.sqrt (4 * m - 3)) / 2 < 3 → m < 7) := by
  constructor
  · have : 18 / 5 < Real.sqrt (4 * m - 3) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  · intro h
    have h5 : Real.sqrt (4 * m - 3) < 5 := by linarith
    rw [Real.sqrt_lt' (by norm_num)] at h5
    linarith

/-- §10.12: for `k = 3` with `4 ≤ m ≤ 6` active vertices, `23/10 < Q_* < r < 3`,
`q = Q_*/r ≤ b < 1`, `T = m/r`, the second bound of (D10.7), `R_* ≥ 5/8` and `A_* > 3`,
(D10.8) holds. -/
lemma k3_large_D108 (m Qs r b lam Rs A : ℝ) (hm6 : m ≤ 6) (hQ : 23 / 10 < Qs)
    (hQr : Qs < r) (hr3 : r < 3) (hqb : Qs / r ≤ b) (hb1 : b < 1)
    (hD107 : lam ≤ (1 + (1 - b) * (m / r - b)) * (1 - (Qs / r) ^ 2))
    (hRs : 5 / 8 ≤ Rs) (hA : 3 < A) :
    1 / 4 < (1 - lam) * Rs ∧ 1 / A < 1 - lam := by
  have hr0 : 0 < r := by linarith
  have hq : 23 / 30 < Qs / r := by
    rw [lt_div_iff₀ hr0]
    linarith
  have hq1 : Qs / r < 1 := by rw [div_lt_one hr0]; exact hQr
  have hTq : m / r - Qs / r < 5 / 3 := by
    rw [← sub_div, div_lt_iff₀ hr0]
    nlinarith
  have hfac : (1 - b) * (m / r - b) < 7 / 30 * (5 / 3) := by
    have h1b : 0 < 1 - b := by linarith
    have h1b' : 1 - b < 7 / 30 := by linarith
    rcases le_or_gt (m / r - b) 0 with hneg | hpos
    · nlinarith
    · have : m / r - b < 5 / 3 := by linarith
      nlinarith
  have hq2 : 0 < 1 - (Qs / r) ^ 2 := by nlinarith
  have hq2' : 1 - (Qs / r) ^ 2 < 1 - (23 / 30) ^ 2 := by nlinarith
  have hlam : lam < 3 / 5 := by
    have hX0 : 0 < 1 + (1 - b) * (m / r - b) ∨ 1 + (1 - b) * (m / r - b) ≤ 0 := by
      rcases le_or_gt (1 + (1 - b) * (m / r - b)) 0 with h | h
      · exact Or.inr h
      · exact Or.inl h
    rcases hX0 with hX | hX
    · have : (1 + (1 - b) * (m / r - b)) * (1 - (Qs / r) ^ 2) <
          (1 + 7 / 30 * (5 / 3)) * (1 - (23 / 30) ^ 2) := by
        apply mul_lt_mul'' (by linarith) hq2' hX.le hq2.le
      norm_num at this
      linarith
    · nlinarith
  have hA' : 1 / A < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  constructor
  · nlinarith
  · linarith

/-- §10.11: on the three-vertex missing-loop graph the two nonzero eigenvalues have sum `2`
(the trace) and squares summing to `8` (the squared Frobenius norm), so their magnitudes have
product `2` and `Q_*^2 R_* = 4`; in mass units `q^2 R_* = 4/r^2` for `q = Q_*/r`. -/
lemma missing_loop_three_product (l1 l2 r : ℝ) (htr : l1 + l2 = 2)
    (hfro : l1 ^ 2 + l2 ^ 2 = 8) : l1 ^ 2 * l2 ^ 2 = 4 ∧ (l1 / r) ^ 2 * l2 ^ 2 = 4 / r ^ 2 := by
  have hprod : l1 * l2 = -2 := by nlinarith
  have h4 : l1 ^ 2 * l2 ^ 2 = 4 := by
    have : l1 ^ 2 * l2 ^ 2 = (l1 * l2) ^ 2 := by ring
    rw [this, hprod]
    norm_num
  refine ⟨h4, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, h4]

end NLA.SP08.Proof

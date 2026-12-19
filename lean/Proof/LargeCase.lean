/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ResolventMoments

/-! The integer cases closed from their scalar inputs (§§10.5–10.12): `p = 1 + s`, `b = 1 - t`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- §§10.6–10.8 with §10.5: the case `k ≥ 4` is impossible. The hypotheses are `b/p > 3/4`,
(D10.3), (D10.4), `beta A_* ≤ 1`, the grid bound `(k-1)h < b`, (D10.6) in mass units, the
moment bounds and (D10.9), the second bound of (D10.7), `q^2 = b^2 - lam h^2 R_*`, `R_* ≥ 5/8`
(§9.1) and (D10.6) in vertex units. -/
lemma large_k_case_excluded (k s t beta lam Rs A M q2 T T2 T3 h : ℝ) (hk : 4 ≤ k)
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < beta ∧ beta < 1)
    (hratio : 3 / 4 < (1 - t) / (1 + s))
    (hD103a : 1 - s / t < s * (3 * s + t))
    (hD103b : s / t < 1 + s * ((2 * Real.sqrt 2 / k) * (1 + s) - 2 * s))
    (hD104 : 1 / 4 + k ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * ((1 - t) / (1 + s)) ^ 2) < A)
    (hbA : beta * A ≤ 1) (hh : 0 < h) (hgrid : (k - 1) * h < 1 - t)
    (hD106m : (1 - beta) * M ≤ (1 - t) ^ 2 + h ^ 2 / 4 * (1 - beta * A))
    (hT : 0 < T) (hMT : M ≤ T ^ 2) (hTb : T < 4 * (1 - t)) (hM0 : 0 ≤ M)
    (hT2 : T2 ≤ M * ((T + M / T) / 2)) (hT3 : T3 ≤ M ^ 2)
    (hD109 : (1 - q2) * ((1 - t) ^ 2 / (1 - (1 - t)) - M) ≤ T2 + T3)
    (hD107 : lam ≤ (1 + (1 - (1 - t)) * (T - (1 - t))) * (1 - q2))
    (hq : q2 = (1 - t) ^ 2 - lam * h ^ 2 * Rs) (hlam0 : 0 ≤ lam) (hRs : 5 / 8 ≤ Rs)
    (hD106 : (1 - lam - beta) * Rs ≤ (1 - beta * A) / 4) : False := by
  have hst := ratio_three_quarters s t hs hratio
  have ht20 := large_k_second_size s t hs ht hst hD103a
  have hb1720 : 17 / 20 < 1 - t := by linarith
  have hb1 : 1 - t < 1 := by linarith
  have hratio' := large_k_ratio k s t hk hs hD103b
  have hts : 9 / 10 < t / s := by
    have hst0 : 0 < s / t := div_pos hs ht
    have hinv : t / s * (s / t) = 1 := by field_simp
    nlinarith
  have hA6 := large_k_A_lower k (t / s) ((1 - t) / (1 + s)) A hk hts hratio hD104
  have hk1 : 1 ≤ k := by linarith
  have hh9 := (second_component_ratio k h (1 - t) hk1 hh hgrid).2 hk
  have hM := large_k_moment beta A M (1 - t) h hb.1 hA6 hbA hh9 hD106m
  have hq25 := large_k_q_lower q2 ((1 - t) ^ 2 / (1 - (1 - t))) M T T2 T3 (1 - t) hb1720 hb1 hT
    hMT hTb hM0 hM rfl hT2 hT3 hD109
  have hX := large_k_frobenius_factor (1 - t) T hb1720 hb1 hTb
  have hX0 : 0 ≤ 1 + (1 - (1 - t)) * (T - (1 - t)) := by nlinarith
  obtain ⟨h1, h2⟩ := large_k_D108 (1 - t) h q2 lam Rs A (1 + (1 - (1 - t)) * (T - (1 - t)))
    hb1720 hh9 hq hlam0 hX0 hX hD107 hq25 hRs hA6
  exact final_interpolation beta lam Rs A hb.1 (by linarith) hbA (by linarith) h1 h2 hD106

/-- §10.10 with §10.5: the case `k = 2` is impossible. The hypotheses are `0 < s < 1/4`,
`b/p > 4/5`, (D10.3) and (D10.4) at `k = 2`, `beta A_* ≤ 1`, `0 < r < 2`, the §10.9 bound
`1 - lam ≥ (phi/r)^2` and (D10.6) for the exceptional pair, `R_* = 2 - phi`. -/
lemma k2_case_excluded (s t beta lam A r : ℝ) (hs : 0 < s) (hs4 : s < 1 / 4) (ht : 0 < t)
    (hb : 0 < beta ∧ beta < 1) (hbp : 4 / 5 < (1 - t) / (1 + s))
    (hD103b : s / t < 1 + s * ((2 * Real.sqrt 2 / 2) * (1 + s) - 2 * s))
    (hD104 : 1 / 4 + 2 ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * ((1 - t) / (1 + s)) ^ 2) < A)
    (hbA : beta * A ≤ 1) (hr0 : 0 < r) (hr : r < 2)
    (hlam : ((1 + Real.sqrt 5) / 2 / r) ^ 2 ≤ 1 - lam)
    (hD106 : (1 - lam - beta) * (2 - (1 + Real.sqrt 5) / 2) ≤ (1 - beta * A) / 4) : False := by
  have hsq : 2 * Real.sqrt 2 / 2 = Real.sqrt 2 := by ring
  rw [hsq] at hD103b
  have hA := k2_A_lower s t ((1 - t) / (1 + s)) A hs hs4 ht hbp hD103b hD104
  obtain ⟨hphi, hphi8, hphi13, -⟩ := golden_ratio_bounds
  obtain ⟨h1, h2⟩ := k2_D108 ((1 + Real.sqrt 5) / 2) r lam (2 - (1 + Real.sqrt 5) / 2) A hphi
    hphi8 (by linarith) hr0 hr hlam rfl hA
  exact final_interpolation beta lam (2 - (1 + Real.sqrt 5) / 2) A hb.1 (by linarith) hbA
    (by linarith) h1 h2 hD106

/-- §10.11 with §10.5: the case `k = 3` with exactly three active vertices is impossible, from
`b/p > 2/3`, (D10.3) and (D10.4) at `k = 3`, `beta A_* ≤ 1`, `1 - lam ≥ q^2 > 4/9`, the pattern
split (`R_* ≥ 15/16` or the missing-loop product) and (D10.6). -/
lemma k3_three_case_excluded (s t beta lam Rs A q2 r : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hb : 0 < beta ∧ beta < 1) (hbp : 2 / 3 < (1 - t) / (1 + s))
    (hD103b : s / t < 1 + s * ((2 * Real.sqrt 2 / 3) * (1 + s) - 2 * s))
    (hD104 : 1 / 4 + 3 ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * ((1 - t) / (1 + s)) ^ 2) < A)
    (hbA : beta * A ≤ 1) (hq : 4 / 9 < q2) (hlam : q2 ≤ 1 - lam) (hRs0 : 0 ≤ Rs)
    (hcase : 15 / 16 ≤ Rs ∨ (q2 * Rs = 4 / r ^ 2 ∧ 0 < r ∧ r < 3))
    (hD106 : (1 - lam - beta) * Rs ≤ (1 - beta * A) / 4) : False := by
  have hA := k3_A_lower s t ((1 - t) / (1 + s)) A hs ht hbp hD103b hD104
  obtain ⟨h1, h2⟩ := k3_three_vertices_D108 q2 lam Rs A r hq hlam hRs0 hA hcase
  exact final_interpolation beta lam Rs A hb.1 (by linarith) hbA hRs0 h1 h2 hD106

/-- §10.12 with §10.5: the case `k = 3` with `m ≥ 4` active vertices is impossible, from
(D10.3) and (D10.4) at `k = 3`, `beta A_* ≤ 1`, the universal-vertex root
`(1 + sqrt(4m - 3))/2 ≤ Q_* < r < 3`, `Q_*/r ≤ b = 1 - t`, the second bound of (D10.7),
`R_* ≥ 5/8` and (D10.6). -/
lemma k3_large_case_excluded (m : ℕ) (s t beta lam Rs A Qs r : ℝ) (hm4 : 4 ≤ m)
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < beta ∧ beta < 1) (hbp : 2 / 3 < (1 - t) / (1 + s))
    (hD103b : s / t < 1 + s * ((2 * Real.sqrt 2 / 3) * (1 + s) - 2 * s))
    (hD104 : 1 / 4 + 3 ^ 2 / 16 * ((1 + t / s) ^ 2 + 4 * ((1 - t) / (1 + s)) ^ 2) < A)
    (hbA : beta * A ≤ 1) (hroot : (1 + Real.sqrt (4 * m - 3)) / 2 ≤ Qs) (hQr : Qs < r)
    (hr3 : r < 3) (hqb : Qs / r ≤ 1 - t)
    (hD107 : lam ≤ (1 + (1 - (1 - t)) * (m / r - (1 - t))) * (1 - (Qs / r) ^ 2))
    (hRs : 5 / 8 ≤ Rs) (hD106 : (1 - lam - beta) * Rs ≤ (1 - beta * A) / 4) : False := by
  have hA := k3_A_lower s t ((1 - t) / (1 + s)) A hs ht hbp hD103b hD104
  have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  obtain ⟨hQ, hm7⟩ := universal_vertex_root_bounds m hm4'
  have hm6 : (m : ℝ) ≤ 6 := by
    have h7 : (m : ℝ) < 7 := hm7 (by linarith)
    have : m < 7 := by exact_mod_cast h7
    have : m ≤ 6 := by omega
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := k3_large_D108 m Qs r (1 - t) lam Rs A hm6 (by linarith) hQr hr3 hqb
    (by linarith) hD107 hRs hA
  exact final_interpolation beta lam Rs A hb.1 (by linarith) hbA (by linarith) h1 h2 hD106

/-- §10.10, the inputs at `k = 2`: with `phi < r` (§10.2) and `p = 2/r`, `s = p - 1 < 1/4`; with
`b ≥ q = Q_*/r`, `Q_* ≥ phi`, `b/p > 4/5`. -/
lemma k2_inputs (r Qs b : ℝ) (hr : (1 + Real.sqrt 5) / 2 < r) (hQ : (1 + Real.sqrt 5) / 2 ≤ Qs)
    (hb : Qs / r ≤ b) : 2 / r - 1 < 1 / 4 ∧ 4 / 5 < b / (2 / r) := by
  obtain ⟨-, hphi8, hphi13, -⟩ := golden_ratio_bounds
  have hr0 : 0 < r := by linarith
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hr0]
    linarith
  · rw [div_div_eq_mul_div, lt_div_iff₀ (by norm_num)]
    have h1 : Qs ≤ b * r := by rwa [div_le_iff₀ hr0] at hb
    linarith

end NLA.SP08.Proof

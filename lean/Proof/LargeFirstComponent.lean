/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SquareTransfer

/-! First components with at least three vertices (§§9.4–9.5): the degree bound for an active
unweighted graph. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- §9.4: for an active unweighted graph `C` on `m` vertices (symmetric, `0/1` entries, every degree
at least one) with a nonnegative eigenvector `w`, `C w = Q w`, `∑ w > 0`, the root satisfies
`Q^2 - Q ≤ tr C^2 - m`. Equivalently `R_* = tr C^2 - Q^2 ≥ m - Q`. -/
lemma active_graph_perron_trace {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (hsymm : ∀ i j, C i j = C j i) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hdeg : ∀ i, 1 ≤ ∑ j, C i j) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) (Q : ℝ) (heig : C *ᵥ w = Q • w) :
    Q ^ 2 - Q ≤ (C * C).trace - m := by
  set deg : Fin m → ℝ := fun i => ∑ j, C i j with hdegdef
  have hsq : ∀ i j, C i j * C i j = C i j := by
    intro i j
    rcases hbin i j with h | h <;> simp [h]
  have hC01 : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1 := by
    intro i j
    rcases hbin i j with h | h <;> simp [h]
  have htr : (C * C).trace = ∑ i, deg i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hdegdef]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hsymm i j, hsq]
  have he : ∀ i, ∑ j, C i j * w j = Q * w i := by
    intro i
    have := congrFun heig i
    simpa [Matrix.mulVec, dotProduct] using this
  have hcol : ∀ v : Fin m → ℝ, ∑ k, ∑ j, C j k * v j = ∑ k, ∑ j, C k j * v j := by
    intro v
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j k]
  have hwd : ∑ j, w j * deg j = Q * ∑ i, w i := by
    calc ∑ j, w j * deg j = ∑ j, ∑ k, C j k * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hdegdef, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ j, C j k * w j := Finset.sum_comm
      _ = ∑ k, ∑ j, C k j * w j := hcol w
      _ = ∑ k, Q * w k := Finset.sum_congr rfl fun k _ => he k
      _ = Q * ∑ k, w k := (Finset.mul_sum _ _ _).symm
  have hdd : ∑ k, w k * ∑ j, C k j * deg j = Q * ∑ j, w j * deg j := by
    calc ∑ k, w k * ∑ j, C k j * deg j = ∑ j, ∑ k, C j k * w k * deg j := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hsymm j k]
          ring
      _ = ∑ j, (∑ k, C j k * w k) * deg j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ j, Q * w j * deg j := Finset.sum_congr rfl fun j _ => by rw [he j]
      _ = Q * ∑ j, w j * deg j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- the weighted row sums of C^2 - C
  have hA : ∑ k, w k * ∑ j, C k j * (deg j - 1) = (Q ^ 2 - Q) * ∑ i, w i := by
    have hsplit : ∀ k, w k * ∑ j, C k j * (deg j - 1) =
        w k * ∑ j, C k j * deg j - w k * deg k := by
      intro k
      rw [hdegdef]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_sub_distrib, hdd, hwd]
    ring
  have hrow : ∀ k, ∑ j, C k j * (deg j - 1) ≤ ∑ j, (deg j - 1) := by
    intro k
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : 0 ≤ deg j - 1 := by
      have := hdeg j
      simp only [hdegdef]
      linarith
    nlinarith [hC01 k j]
  have hB : ∑ k, w k * ∑ j, C k j * (deg j - 1) ≤ (∑ i, w i) * ∑ j, (deg j - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (w k) (∑ j, (deg j - 1))]
    rw [mul_comm (w k)]
    exact mul_le_mul_of_nonneg_right (hrow k) (hw k)
  have hsum1 : ∑ j, (deg j - 1) = (C * C).trace - m := by
    rw [Finset.sum_sub_distrib, htr]
    simp
  rw [hA, hsum1] at hB
  have : (Q ^ 2 - Q) * ∑ i, w i ≤ ((C * C).trace - m) * ∑ i, w i := by linarith
  exact le_of_mul_le_mul_right this hpos

/-- §9.5: on the missing-loop graph (a clique on `m` vertices with one loop missing), the masked
equations `g + e((m-1)g + v) = 1` and `v + e(m-1)g = 1` force
`g = (1-e)/(1 + e(m-1)(1-e))`. -/
lemma missing_loop_solution (e m g v : ℝ) (he : 0 < e ∧ e < 1) (hm : 1 ≤ m)
    (hg : g + e * ((m - 1) * g + v) = 1) (hv : v + e * (m - 1) * g = 1) :
    g = (1 - e) / (1 + e * (m - 1) * (1 - e)) := by
  have hden : 0 < 1 + e * (m - 1) * (1 - e) := by
    have : 0 ≤ e * (m - 1) * (1 - e) :=
      mul_nonneg (mul_nonneg he.1.le (by linarith)) (by linarith [he.2])
    linarith
  rw [eq_div_iff hden.ne']
  linear_combination hg - e * hv

/-- §9.5: the missing-loop cost bound. With `3 ≤ m`, `3m - 2 ≤ n`, `1/2 ≤ r < m`,
`e ≤ 1/(n - r)`, `e/(1 + er) ≤ beta/n` and `g = (1-e)/(1 + e(m-1)(1-e))`,
`(1 + er) g ≥ 1/(1 + 2 beta/5)`. -/
lemma missing_loop_cost_lower (n m r e beta g : ℝ) (hm : 3 ≤ m) (hn : 3 * m - 2 ≤ n)
    (hr : 1 / 2 ≤ r) (hrm : r < m) (he : 0 < e) (hen : e ≤ 1 / (n - r))
    (her : e / (1 + e * r) ≤ beta / n) (hb : 0 < beta)
    (hg : g = (1 - e) / (1 + e * (m - 1) * (1 - e))) :
    1 / (1 + 2 * beta / 5) ≤ (1 + e * r) * g := by
  have hn0 : 0 < n := by linarith
  have hnr : 3 ≤ n - r - 1 := by linarith
  have hnr0 : 0 < n - r := by linarith
  have he1 : e < 1 := by
    have : 1 / (n - r) < 1 := by rw [div_lt_one hnr0]; linarith
    linarith
  have h1e : 0 < 1 - e := by linarith
  have h1r : 0 < 1 + e * r := by nlinarith
  -- e/(1-e) ≤ 1/(n-r-1)
  have hee : e / (1 - e) ≤ 1 / (n - r - 1) := by
    rw [div_le_div_iff₀ h1e (by linarith)]
    have := (le_div_iff₀ hnr0).mp hen
    linarith
  -- m - r + 1/(n-r-1) ≤ m - 3/10 ≤ 2n/5
  have hF : m - r + 1 / (n - r - 1) ≤ 2 * n / 5 := by
    have hinv : 1 / (n - r - 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hstep : 1 / (n - r - 1) - 1 / (n - 3 / 2) ≤ r - 1 / 2 := by
      have hn32 : 0 < n - 3 / 2 := by linarith
      rw [div_sub_div _ _ (by linarith) hn32.ne', div_le_iff₀ (by positivity)]
      have : 3 * (11 / 2) ≤ (n - r - 1) * (n - 3 / 2) := by
        apply mul_le_mul hnr (by linarith) (by norm_num) (by linarith)
      nlinarith
    have hfive : 1 / (n - 3 / 2) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hF' : 0 ≤ m - r + e / (1 - e) := by
    have : 0 ≤ e / (1 - e) := div_nonneg he.le h1e.le
    linarith
  -- 1/((1+er) g) = 1 + e/(1+er) (m - r + e/(1-e))
  have hden : 0 < 1 + e * (m - 1) * (1 - e) := by
    have : 0 ≤ e * (m - 1) * (1 - e) := mul_nonneg (mul_nonneg he.le (by linarith)) h1e.le
    linarith
  have hg0 : 0 < g := by rw [hg]; positivity
  have hinv : 1 / ((1 + e * r) * g) = 1 + e / (1 + e * r) * (m - r + e / (1 - e)) := by
    rw [hg]
    field_simp
    ring
  have hle : 1 / ((1 + e * r) * g) ≤ 1 + 2 * beta / 5 := by
    rw [hinv]
    have h2 : e / (1 + e * r) * (m - r + e / (1 - e)) ≤ beta / n * (2 * n / 5) := by
      apply mul_le_mul her (by linarith) hF' (div_nonneg hb.le hn0.le)
    have h3 : beta / n * (2 * n / 5) = 2 * beta / 5 := by field_simp
    linarith
  have hpos : 0 < (1 + e * r) * g := mul_pos h1r hg0
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hpos] at hle
  linarith

/-- §9.5, the contradiction: a saving `K ≥ (1+er) g R_*` with `R_* > 8/15` and
`(1+er) g ≥ 1/(1 + 2 beta/5)` exceeds the (D9.1) allowance `c/8`. -/
lemma missing_loop_excluded (beta e r g Rs K : ℝ) (hb : 0 < beta ∧ beta < 1)
    (hg : 1 / (1 + 2 * beta / 5) ≤ (1 + e * r) * g) (hRs : 8 / 15 < Rs)
    (hK : (1 + e * r) * g * Rs ≤ K) (hD91 : K ≤ (4 - beta) / 8) : False := by
  have hcmp := missing_loop_comparison beta hb
  have hpos : 0 < 1 / (1 + 2 * beta / 5) := by
    have : 0 < 1 + 2 * beta / 5 := by linarith [hb.1]
    positivity
  have h1 : 8 / 15 * (1 / (1 + 2 * beta / 5)) < Rs * ((1 + e * r) * g) :=
    mul_lt_mul hRs hg hpos (by linarith)
  have h2 : (8 / 15) / (1 + 2 * beta / 5) = 8 / 15 * (1 / (1 + 2 * beta / 5)) := by ring
  linarith

/-- §9.5: the missing-loop root `mu^2 = (m-1) mu + (m-1)`, `mu > 0`, `m ≥ 3`, has excess
`xi = mu - (m-1) ≥ sqrt 3 - 1`, and `(sqrt 3 - 1)^2 > 1/2`. -/
lemma missing_loop_root_excess (m mu : ℝ) (hm : 3 ≤ m) (hmu : 0 < mu)
    (heq : mu ^ 2 = (m - 1) * mu + (m - 1)) :
    Real.sqrt 3 - 1 ≤ mu - (m - 1) ∧ 1 / 2 < (Real.sqrt 3 - 1) ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs74 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs1 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  set xi := mu - (m - 1) with hxi
  have hxi0 : 0 < xi := by
    have : mu * xi = m - 1 := by rw [hxi]; nlinarith
    by_contra h
    push Not at h
    nlinarith
  have hf : xi ^ 2 + (m - 1) * xi - (m - 1) = 0 := by
    rw [hxi]
    nlinarith
  refine ⟨?_, by nlinarith⟩
  by_contra h
  push Not at h
  have hx1 : xi < 1 := by linarith
  have h1 : (m - 1) * (xi - 1) ≤ 2 * (xi - 1) := by nlinarith
  have h2 : xi ^ 2 + 2 * xi < (Real.sqrt 3 - 1) ^ 2 + 2 * (Real.sqrt 3 - 1) := by nlinarith
  have h4 : (Real.sqrt 3 - 1) ^ 2 + 2 * (Real.sqrt 3 - 1) - 2 = 0 := by nlinarith
  nlinarith

/-- §9.5, the integer step: (D9.4) and `xi > 1/sqrt 2` give `m - 1 < n/c`; with `3 < c` and
`m ≥ 1` this forces `3m - 2 ≤ n`. -/
lemma missing_loop_order (n m : ℕ) (c : ℝ) (hc : 3 < c) (hm : 1 ≤ m)
    (h : (m : ℝ) - 1 < n / c) : 3 * m - 2 ≤ n := by
  have hc0 : 0 < c := by linarith
  rw [lt_div_iff₀ hc0] at h
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h3 : 3 * ((m : ℝ) - 1) < n := by nlinarith
  have h4 : 3 * (m : ℤ) - 3 < n := by
    have : (3 * ((m : ℝ) - 1)) = ((3 * (m : ℤ) - 3 : ℤ) : ℝ) := by push_cast; ring
    rw [this] at h3
    exact_mod_cast h3
  omega

/-- §§9.3–9.4 composed: a first component with `m` active vertices, `d = n - m ≥ 1` outside
(`n ≥ 4` when `d = 1`), `R_* ≥ 15/16` and `R_* ≥ m - Q_*` is impossible, from (D9.3) with
`T = 1 - beta + beta d/n` and (D9.1), through (D9.4) and (D9.5). -/
lemma large_error_case_excluded (n m beta e r P Q Rs : ℝ) (hn : 3 ≤ n)
    (hb : 0 < beta ∧ beta < 1) (he : 0 < e) (hr : 0 < r) (her : e / (1 + e * r) ≤ beta / n)
    (he2 : e < 2 / n) (hrP : r ≤ P) (hPQ : P ≤ Q) (hD91 : (P - n / (4 - beta)) ^ 2 ≤ 1 / 2)
    (hD93 : (1 - beta + beta * ((n - m) / n)) * Rs +
      (1 + e * r) * (Q ^ 2 / (1 + e * Q) - P ^ 2 / (1 + e * P)) +
      (4 - beta) / 4 * (P - n / (4 - beta)) ^ 2 ≤ (4 - beta) / 8)
    (hd : 1 ≤ n - m) (hd' : 2 ≤ n - m ∨ (n - m = 1 ∧ 4 ≤ n)) (hRs : 15 / 16 ≤ Rs)
    (hRm : m - Q ≤ Rs) : False := by
  have hn0 : 0 < n := by linarith
  have hT : 0 ≤ 1 - beta + beta * ((n - m) / n) := by
    have : 0 ≤ beta * ((n - m) / n) := mul_nonneg hb.1.le (div_nonneg (by linarith) hn0.le)
    linarith [hb.2]
  have hD94 := perron_square_bound n beta e r P Q (1 - beta + beta * ((n - m) / n)) Rs hn hb he
    hr her he2 hrP hPQ hT (by linarith) hD91 hD93
  have hD95 := perron_square_bound_half n beta Q (n - m) Rs hn0 hb (by linarith) (by linarith)
    hD94
  exact large_error_excluded n m Q Rs hn0 hd hd' hRs hRm hD95

end NLA.SP08.Proof

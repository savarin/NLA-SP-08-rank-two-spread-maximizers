/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RemainingComponent
public import Proof.NearestInteger

/-! The strict location of the second clique (§10.1), in vertex units: `x = N/(ch)`,
`k = p/h` an integer, `B = b/h`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- (D10.1) (§10.1): if `B < k` for an integer `k`, the second square is strictly inside the grid
distance, `|B - x| < d_*`, and (D9.1) gives `(k - x)^2 ≤ 1/2`, then `d_* > 0`, `x < k` and
`k - 1 < B < k`. -/
lemma second_size_between_vertices (x B : ℝ) (k : ℤ) (hBk : B < k)
    (hBx : |B - x| < integerDistance x) (hk : ((k : ℝ) - x) ^ 2 ≤ 1 / 2) :
    0 < integerDistance x ∧ x < k ∧ (k : ℝ) - 1 < B := by
  have hd0 : 0 < integerDistance x := lt_of_le_of_lt (abs_nonneg _) hBx
  have hxk : x < k := by
    by_contra h
    push Not at h
    have h1 := integerDistance_le x k
    have h2 : |x - (k : ℝ)| = x - k := abs_of_nonneg (by linarith)
    have h3 : |B - x| = x - B := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    linarith
  have hk1 : (k : ℝ) - x < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have h1 := integerDistance_le x (k - 1)
  have h2 : |x - ((k - 1 : ℤ) : ℝ)| = x - (k - 1) := by
    push_cast
    exact abs_of_nonneg (by linarith)
  have h3 : x - B < integerDistance x := lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _)
    hBx
  exact ⟨hd0, hxk, by linarith⟩

/-- §§10.1–10.6, in mass units: from (D10.1) `(k - 1) h < b` with `p = k h`, `k ≥ 1`, `h > 0`:
`b/p > 1 - 1/k`; for `k ≥ 4` also `h^2 < b^2/9`. -/
lemma second_component_ratio (k h b : ℝ) (hk : 1 ≤ k) (hh : 0 < h) (hb : (k - 1) * h < b) :
    1 - 1 / k < b / (k * h) ∧ (4 ≤ k → h ^ 2 < b ^ 2 / 9) := by
  have hk0 : 0 < k := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have : (1 - 1 / k) * (k * h) = (k - 1) * h := by field_simp
    linarith
  · intro hk4
    have h3 : 3 * h < b := by nlinarith
    nlinarith

/-- §10.6: `b/p > 3/4` with `p = 1 + s`, `b = 1 - t` is `3s + 4t < 1`. -/
lemma ratio_three_quarters (s t : ℝ) (hs : 0 < s) (h : 3 / 4 < (1 - t) / (1 + s)) :
    3 * s + 4 * t < 1 := by
  rw [lt_div_iff₀ (by linarith)] at h
  linarith

/-- §10.2, the vertex count: `m h ≥ b > (k - 1) h` with `h > 0` and integers `m, k` gives
`m ≥ k`. -/
lemma second_component_vertex_count (m k : ℕ) (h b : ℝ) (hh : 0 < h) (hm : b ≤ m * h)
    (hk : ((k : ℝ) - 1) * h < b) : k ≤ m := by
  have h1 : ((k : ℝ) - 1) * h < m * h := lt_of_lt_of_le hk hm
  have h2 : (k : ℝ) - 1 < m := lt_of_mul_lt_mul_right h1 hh.le
  have h3 : (k : ℤ) - 1 < m := by exact_mod_cast h2
  omega

end NLA.SP08.Proof

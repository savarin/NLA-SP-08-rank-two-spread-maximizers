/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordExchange
public import Mathlib.Topology.Order.IntermediateValue

/-! Existence and uniqueness of the two pressure-preserving run endpoints (§7.2). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma exists_zero_Ioo {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : f 0 < 0) (hfT : 0 < f T) : ∃ x, 0 < x ∧ x < T ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hT.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f T) from ⟨hf0.le, hfT.le⟩)
  refine ⟨x, ?_, ?_, hfx⟩
  · exact lt_of_le_of_ne hx.1 (by intro h; subst x; linarith)
  · exact lt_of_le_of_ne hx.2 (by intro h; subst x; linarith)

lemma clique_pressure_endpoint (T G : ℝ) (hT : 0 < T) (hG : 0 < G)
    (hcapacity : T < 1 → G < T ^ 2 / (1 - T)) :
    ∃! b : ℝ, 0 < b ∧ b < T ∧ b < 1 ∧ b ^ 2 / (1 - b) = G := by
  let upper := min T 1
  have hupper : 0 < upper := lt_min hT (by norm_num)
  let f := fun b : ℝ => b ^ 2 + G * b - G
  have hf0 : f 0 < 0 := by dsimp [f]; linarith
  have hfupper : 0 < f upper := by
    by_cases ht : T < 1
    · have hc := (lt_div_iff₀ (by linarith : 0 < 1 - T)).mp (hcapacity ht)
      dsimp [f, upper]
      rw [min_eq_left ht.le]
      nlinarith
    · have ht' : 1 ≤ T := le_of_not_gt ht
      dsimp [f, upper]
      rw [min_eq_right ht']
      norm_num
  obtain ⟨b, hb0, hbupper, hfb⟩ := exists_zero_Ioo hupper f (by dsimp [f]; fun_prop) hf0 hfupper
  have hbT : b < T := lt_of_lt_of_le hbupper (min_le_left _ _)
  have hb1 : b < 1 := lt_of_lt_of_le hbupper (min_le_right _ _)
  have hbG : b ^ 2 / (1 - b) = G := by
    apply (div_eq_iff (by linarith : 1 - b ≠ 0)).mpr
    dsimp [f] at hfb
    nlinarith
  refine ⟨b, ⟨hb0, hbT, hb1, hbG⟩, ?_⟩
  intro c hc
  have hcG := (div_eq_iff (by linarith [hc.2.2.1] : 1 - c ≠ 0)).mp hc.2.2.2
  have hbG' := (div_eq_iff (by linarith : 1 - b ≠ 0)).mp hbG
  have hzero : (c - b) * (c + b + G) = 0 := by nlinarith [hcG, hbG']
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (ne_of_gt (by linarith [hc.1])))

def joinPressurePolynomial (T G u : ℝ) : ℝ :=
  G * (1 - (1 + T) * u + u ^ 2) - u * (T * (2 + T) - (1 + T) * u)

lemma joinPressure_upper_negative (T G : ℝ) (hT : 0 < T) (hG : 0 < G)
    (hcapacity : T < 1 → G < T ^ 2 / (1 - T)) :
    joinPressurePolynomial T G (min T 1) < 0 := by
  by_cases ht : T < 1
  · have hc := (lt_div_iff₀ (by linarith : 0 < 1 - T)).mp (hcapacity ht)
    rw [min_eq_left ht.le]
    dsimp [joinPressurePolynomial]
    nlinarith
  · have ht' : 1 ≤ T := le_of_not_gt ht
    rw [min_eq_right ht']
    dsimp [joinPressurePolynomial]
    have hg := mul_nonpos_of_nonneg_of_nonpos hG.le (by linarith : 1 - T ≤ 0)
    nlinarith

lemma upward_quadratic_root_unique (a b c T x y : ℝ) (ha : 0 < a)
    (hT : a * T ^ 2 + b * T + c < 0) (hx : x < T) (hy : y < T)
    (hfx : a * x ^ 2 + b * x + c = 0) (hfy : a * y ^ 2 + b * y + c = 0) : x = y := by
  by_contra hxy
  have hfactor : (x - y) * (a * (x + y) + b) = 0 := by nlinarith [hfx, hfy]
  have hsum := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hxy)
  have hid : a * T ^ 2 + b * T + c = a * (T - x) * (T - y) := by
    linear_combination hfx + (T - x) * hsum
  have hpos : 0 < a * (T - x) * (T - y) :=
    mul_pos (mul_pos ha (sub_pos.mpr hx)) (sub_pos.mpr hy)
  linarith

lemma join_run_pressure_total (T u : ℝ) :
    joinRunF 1 (T - u) u =
      u * (T * (2 + T) - (1 + T) * u) / (1 - (1 + T) * u + u ^ 2) := by
  dsimp [joinRunF]
  congr 1 <;> ring

lemma join_pressure_endpoint (T G : ℝ) (hT : 0 < T) (hG : 0 < G)
    (hcapacity : T < 1 → G < T ^ 2 / (1 - T)) :
    ∃! u : ℝ, 0 < u ∧ u < T ∧ u < 1 ∧ 0 < 1 - u * (1 + T - u) ∧
      joinRunF 1 (T - u) u = G := by
  let upper := min T 1
  have hupper : 0 < upper := lt_min hT (by norm_num)
  have hfupper := joinPressure_upper_negative T G hT hG hcapacity
  obtain ⟨u, hu0, huupper, hfu⟩ := exists_zero_Ioo hupper
    (fun u => -joinPressurePolynomial T G u) (by dsimp [joinPressurePolynomial]; fun_prop)
    (by dsimp [joinPressurePolynomial]; linarith) (by linarith)
  have hroot : joinPressurePolynomial T G u = 0 := neg_eq_zero.mp hfu
  have huT : u < T := lt_of_lt_of_le huupper (min_le_left _ _)
  have hu1 : u < 1 := lt_of_lt_of_le huupper (min_le_right _ _)
  have hbracket : 0 < T * (2 + T) - (1 + T) * u := by
    have hm := mul_lt_mul_of_pos_left huT (by linarith : 0 < 1 + T)
    nlinarith
  have hnum : 0 < u * (T * (2 + T) - (1 + T) * u) := mul_pos hu0 hbracket
  have hden : 0 < 1 - u * (1 + T - u) := by
    dsimp [joinPressurePolynomial] at hroot
    have heq : G * (1 - u * (1 + T - u)) = u * (T * (2 + T) - (1 + T) * u) := by
      nlinarith
    have hpos := heq.symm ▸ hnum
    exact (mul_pos_iff_of_pos_left hG).mp hpos
  have hpressure : joinRunF 1 (T - u) u = G := by
    rw [join_run_pressure_total]
    apply (div_eq_iff (by nlinarith [hden] : 1 - (1 + T) * u + u ^ 2 ≠ 0)).mpr
    dsimp [joinPressurePolynomial] at hroot
    nlinarith
  refine ⟨u, ⟨hu0, huT, hu1, hden, hpressure⟩, ?_⟩
  intro v hv
  have hvpressure := hv.2.2.2.2
  rw [join_run_pressure_total] at hvpressure
  have hvroot := (div_eq_iff (by nlinarith [hv.2.2.2.1] :
    1 - (1 + T) * v + v ^ 2 ≠ 0)).mp hvpressure
  apply upward_quadratic_root_unique (G + 1 + T)
    (-(G * (1 + T) + T * (2 + T))) G upper v u (by positivity)
    (by dsimp [upper, joinPressurePolynomial] at hfupper ⊢; nlinarith)
    (lt_min hv.2.1 hv.2.2.1) huupper
  · nlinarith [hvroot]
  · dsimp [joinPressurePolynomial] at hroot
    nlinarith

lemma nonclique_pressure_capacity {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (_hD : D.IsHermitian)
    (hentries : ∀ i j, D i j ≤ 1) (hmissing : ∃ i j, D i j < 1)
    (u : Fin n → ℝ) (hu : ∀ i, 1 ≤ u i)
    (heq : ∀ i, u i - kernelAction w D u i = 1) (hT : (∑ i, w i) < 1) :
    weightedPair w 1 u - (∑ i, w i) < (∑ i, w i) ^ 2 / (1 - ∑ i, w i) := by
  let T := ∑ i, w i
  let e : Fin n → ℝ := fun _ => 1 / (1 - T)
  let E : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => (hw i).le)
  have hden : 0 < 1 - T := sub_pos.mpr hT
  have hE : E.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    rfl
  have he : ∀ i, 1 ≤ e i := by
    intro i
    change 1 ≤ 1 / (1 - T)
    apply (le_div_iff₀ hden).mpr
    linarith
  have heqE : ∀ i, e i - kernelAction w E e i = 1 := by
    intro i
    change 1 / (1 - T) - (∑ j, w j * (1 * (1 / (1 - T)))) = 1
    simp only [one_mul, ← Finset.sum_mul]
    change 1 / (1 - T) - T * (1 / (1 - T)) = 1
    calc
      _ = (1 - T) / (1 - T) := by ring
      _ = 1 := div_self hden.ne'
  have hcomp := resolvent_strict_monotone w hw D E hE hentries hmissing u e hu he heq heqE
  have hmass : weightedPair w 1 e = T / (1 - T) := by
    simp only [weightedPair, Pi.one_apply, mul_one, e, ← Finset.sum_mul]
    change T * (1 / (1 - T)) = T / (1 - T)
    ring
  rw [hmass] at hcomp
  have hc := (lt_div_iff₀ hden).mp hcomp
  apply (lt_div_iff₀ hden).mpr
  change (weightedPair w 1 u - T) * (1 - T) < T ^ 2
  nlinarith

end NLA.SP08.Proof

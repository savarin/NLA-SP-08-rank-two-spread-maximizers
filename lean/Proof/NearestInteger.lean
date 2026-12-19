/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Tactic

/-! The nearest-integer step in §1.1 of the expanded review. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x :=
  abs_nonneg _

lemma integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 :=
  abs_sub_round x

lemma integerDistance_le (x : ℝ) (z : ℤ) : integerDistance x ≤ |x - (z : ℝ)| :=
  round_le x z

lemma nearest_distance_eq {x : ℝ} {k : ℕ} (hk : IsNearestInteger x k) :
    |x - (k : ℝ)| = integerDistance x := by
  exact le_antisymm (hk (round x)) (integerDistance_le x (k : ℤ))

lemma nearest_iff_distance_eq (x : ℝ) (k : ℕ) :
    IsNearestInteger x k ↔ |x - (k : ℝ)| = integerDistance x := by
  constructor
  · exact nearest_distance_eq
  · intro h z
    rw [h]
    exact integerDistance_le x z

lemma nearest_size_exists {x : ℝ} (hx : 1 / 2 < x) :
    ∃ k : ℕ, IsNearestInteger x k := by
  have hr : (0 : ℝ) < (round x : ℝ) := by
    have h := (abs_le.mp (abs_sub_round x)).2
    linarith
  have hr' : 0 ≤ round x := by exact_mod_cast hr.le
  have heq : ((round x).toNat : ℝ) = (round x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hr'
  refine ⟨(round x).toNat, ?_⟩
  intro z
  rw [heq]
  exact round_le x z

lemma nearest_size_bounds {n k : ℕ} {x : ℝ} (hx : 1 / 2 < x)
    (hxn : x ≤ (n : ℝ) - 1) (hk : IsNearestInteger x k) : 1 ≤ k ∧ k < n := by
  have hd : |x - (k : ℝ)| ≤ 1 / 2 := by
    rw [nearest_distance_eq hk]
    exact integerDistance_le_half x
  have hd' := abs_le.mp hd
  constructor
  · by_contra h
    have hk0 : k = 0 := by omega
    simp only [hk0, Nat.cast_zero, sub_zero] at hd'
    linarith [hd'.2]
  · by_contra h
    have hkn : n ≤ k := by omega
    have hkn' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
    linarith [hd'.1]

lemma block_center_bounds (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    1 / 2 < (n : ℝ) / (3 + a) ∧ (n : ℝ) / (3 + a) ≤ (n : ℝ) - 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < 3 + a := by linarith [ha.1]
  constructor
  · apply (lt_div_iff₀ hc).2
    nlinarith [ha.2]
  · apply (div_le_iff₀ hc).2
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith)
      (show 0 ≤ a + 1 by linarith [ha.1])]

lemma nearest_block_size_bounds (n : ℕ) (hn : 2 ≤ n) (a : ℝ)
    (ha : -1 ≤ a ∧ a < 1) (k : ℕ) (hk : IsNearestInteger ((n : ℝ) / (3 + a)) k) :
    1 ≤ k ∧ k < n := by
  obtain ⟨hx, hxn⟩ := block_center_bounds n hn a ha
  exact nearest_size_bounds hx hxn hk

lemma nearest_block_size_exists (n : ℕ) (hn : 2 ≤ n) (a : ℝ)
    (ha : -1 ≤ a ∧ a < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ IsNearestInteger ((n : ℝ) / (3 + a)) k := by
  obtain ⟨hx, hxn⟩ := block_center_bounds n hn a ha
  obtain ⟨k, hk⟩ := nearest_size_exists hx
  obtain ⟨hk1, hkn⟩ := nearest_size_bounds hx hxn hk
  exact ⟨k, hk1, hkn, hk⟩

lemma nearest_distance_sq {x : ℝ} {k : ℕ} (hk : IsNearestInteger x k) :
    integerDistance x ^ 2 = (x - (k : ℝ)) ^ 2 := by
  rw [← nearest_distance_eq hk, sq_abs]

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InterlacingLists

/-! The stronger head-sensitive interlacing loss in review §4.6. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma InterlacingLists.square_loss {xs ys : List ℝ} (h : InterlacingLists xs ys) :
    (xs.sum - ys.sum) ^ 2 + (ys.map (fun x => x ^ 2)).sum ≤
      (xs.map (fun x => x ^ 2)).sum := by
  obtain ⟨lo, hlo⟩ := xs.finite_toSet.bddBelow
  obtain ⟨hi, hhi⟩ := xs.finite_toSet.bddAbove
  have hc := interlacing_list_comparison xs ys h lo hi hi
    (fun x hx => ⟨hlo hx, hhi hx⟩) le_rfl
  exact hc.2.2.1

lemma interlacing_head_square_loss (x : ℝ) (tail ys : List ℝ)
    (h : InterlacingLists (x :: tail) ys) (r : ℝ) (hr : ∀ y ∈ ys, y ≤ r) :
    let d := ys.sum - (x :: tail).sum
    d ^ 2 + 2 * (x + d) * (x - r) ≤
      ((x :: tail).map (fun z => z ^ 2)).sum - (ys.map (fun z => z ^ 2)).sum := by
  generalize heq : x :: tail = xs at h
  induction h generalizing x tail r with
  | single z =>
      cases heq
      simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil]
      ring_nf
      exact le_rfl
  | @step a b c zs ws hab hbc ht ih =>
      cases heq
      have hb := hr b (by simp)
      have hrest : ∀ y ∈ ws, y ≤ r - b + c := by
        intro y hy
        have hh := ht.head_bounds.2 y hy
        linarith
      have hi := ih c zs (r - b + c) hrest rfl
      dsimp only at hi ⊢
      simp only [List.sum_cons, List.map_cons] at hi ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hbc)]

lemma list_entry_le_sqrt_sq (ys : List ℝ) (y : ℝ) (hy : y ∈ ys) :
    y ≤ Real.sqrt ((ys.map (fun z => z ^ 2)).sum) := by
  have hsum : y ^ 2 ≤ (ys.map (fun z => z ^ 2)).sum := by
    exact List.single_le_sum (l := ys.map (fun z => z ^ 2)) (fun z hz => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hz
      exact sq_nonneg r) (y ^ 2) (List.mem_map.mpr ⟨y, hy, rfl⟩)
  have hnonneg : 0 ≤ (ys.map (fun z => z ^ 2)).sum := by nlinarith [sq_nonneg y]
  have hs := Real.sq_sqrt hnonneg
  have hr := Real.sqrt_nonneg ((ys.map (fun z => z ^ 2)).sum)
  nlinarith

lemma strong_interlacing_loss (x : ℝ) (tail ys : List ℝ)
    (h : InterlacingLists (x :: tail) ys) (hx : 1 / 2 ≤ x)
    (hd : 0 ≤ ys.sum - (x :: tail).sum) :
    let d := ys.sum - (x :: tail).sum
    let rho := (ys.map (fun z => z ^ 2)).sum
    let tau := ((x :: tail).map (fun z => z ^ 2)).sum
    d ^ 2 + 2 * rho + 2 * (1 / 2 + d) * max (1 / 2 - Real.sqrt rho) 0 ≤ tau + rho := by
  dsimp only
  let d := ys.sum - (x :: tail).sum
  let rho := (ys.map (fun z => z ^ 2)).sum
  let tau := ((x :: tail).map (fun z => z ^ 2)).sum
  have hs := h.square_loss
  have hs' : d ^ 2 + rho ≤ tau := by dsimp only [d, rho, tau]; nlinarith only [hs]
  by_cases hr : Real.sqrt rho ≤ 1 / 2
  · rw [max_eq_left (by linarith : 0 ≤ 1 / 2 - Real.sqrt rho)]
    have hh := interlacing_head_square_loss x tail ys h (Real.sqrt rho)
      (list_entry_le_sqrt_sq ys)
    dsimp only at hh
    have hp := mul_le_mul (by linarith : 1 / 2 + d ≤ x + d)
      (by linarith : 1 / 2 - Real.sqrt rho ≤ x - Real.sqrt rho)
      (by linarith : 0 ≤ 1 / 2 - Real.sqrt rho)
      (by dsimp only [d]; linarith only [hx, hd] : 0 ≤ x + d)
    change d ^ 2 + 2 * rho + 2 * (1 / 2 + d) * (1 / 2 - Real.sqrt rho) ≤ tau + rho
    change d ^ 2 + 2 * (x + d) * (x - Real.sqrt rho) ≤ tau - rho at hh
    linarith
  · rw [max_eq_right (by linarith : 1 / 2 - Real.sqrt rho ≤ 0)]
    change d ^ 2 + 2 * rho + 2 * (1 / 2 + d) * 0 ≤ tau + rho
    linarith

lemma strong_loss_minimum (d rho tau : ℝ) (hd : 0 ≤ d) (hrho : 0 ≤ rho)
    (hstrong : d ^ 2 + 2 * rho + 2 * (1 / 2 + d) *
      max (1 / 2 - Real.sqrt rho) 0 ≤ tau + rho) :
    (d ≤ 1 / 2 → 3 / 8 + d / 2 + d ^ 2 / 2 ≤ tau + rho) ∧
      (1 / 2 ≤ d → d ^ 2 + 1 / 2 ≤ tau + rho) := by
  have hs := Real.sq_sqrt hrho
  have hr := Real.sqrt_nonneg rho
  have _hd := hd
  by_cases hhalf : Real.sqrt rho ≤ 1 / 2
  · rw [max_eq_left (by linarith : 0 ≤ 1 / 2 - Real.sqrt rho)] at hstrong
    constructor
    · intro _
      nlinarith [sq_nonneg (Real.sqrt rho - (1 / 2 + d) / 2)]
    · intro hdl
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - Real.sqrt rho)
        (by linarith : 0 ≤ d - Real.sqrt rho)]
  · rw [max_eq_right (by linarith : 1 / 2 - Real.sqrt rho ≤ 0)] at hstrong
    constructor
    · intro _
      nlinarith [sq_nonneg (d - 1 / 2)]
    · intro _
      nlinarith

end NLA.SP08.Proof

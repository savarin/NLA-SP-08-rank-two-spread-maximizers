/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LargeCase
public import Mathlib.Algebra.Order.Chebyshev

/-! The discrete nonclique patterns of §9.1 for an unweighted kernel `C` with a vertex set `S`.
The rank-one error `R_* = ∑ C_ij^2 - Q^2` of a unit eigenvector bounds the error of every
principal block; two unlooped vertices give `R_* ≥ 1`; one unlooped vertex with a looped
nonneighbour gives `R_* ≥ 15/16`; otherwise the graph on `S` is `J` with one missing loop, whose
error is above `8/15` on three vertices and at least `5/8` on four. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- §9.1: restricting the rank-one approximant `Q w w^T` to a principal block. If every quadratic
form of `C` on the block `W` is at most `ν ≥ 0` times the squared norm, then
`∑_{W×W} C_ij^2 - ν^2 ≤ ∑ C_ij^2 - Q^2`. -/
lemma rank_one_error_restrict {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ)
    (heig : C *ᵥ w = Q • w) (W : Finset (Fin n)) (ν : ℝ)
    (hray : ∀ v : Fin n → ℝ, ∑ i ∈ W, ∑ j ∈ W, v i * C i j * v j ≤ ν * ∑ i ∈ W, v i ^ 2) :
    ∑ i ∈ W, ∑ j ∈ W, C i j ^ 2 - ν ^ 2 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  have he : ∀ i, ∑ j, C i j * w j = Q * w i := by
    intro i
    have := congrFun heig i
    simpa [Matrix.mulVec, dotProduct] using this
  have hw' : ∑ i, w i ^ 2 = 1 := by
    rw [← hw]
    simp [dotProduct, sq]
  have hquad : ∑ i, ∑ j, w i * C i j * w j = Q := by
    calc ∑ i, ∑ j, w i * C i j * w j = ∑ i, w i * (Q * w i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← he i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = Q * ∑ i, w i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = Q := by rw [hw', mul_one]
  have hexp : ∀ i j, (C i j - Q * w i * w j) ^ 2 =
      C i j ^ 2 - 2 * Q * (w i * C i j * w j) + Q ^ 2 * (w i ^ 2 * w j ^ 2) := by
    intro i j
    ring
  have hprod : ∀ s : Finset (Fin n), ∑ i ∈ s, ∑ j ∈ s, Q ^ 2 * (w i ^ 2 * w j ^ 2) =
      Q ^ 2 * (∑ i ∈ s, w i ^ 2) ^ 2 := by
    intro s
    rw [sq (∑ i ∈ s, w i ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hlin : ∀ s : Finset (Fin n), ∑ i ∈ s, ∑ j ∈ s, 2 * Q * (w i * C i j * w j) =
      2 * Q * ∑ i ∈ s, ∑ j ∈ s, w i * C i j * w j := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hsplit : ∀ s : Finset (Fin n), ∑ i ∈ s, ∑ j ∈ s, (C i j - Q * w i * w j) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, C i j ^ 2 - 2 * Q * ∑ i ∈ s, ∑ j ∈ s, w i * C i j * w j +
        Q ^ 2 * (∑ i ∈ s, w i ^ 2) ^ 2 := by
    intro s
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hlin, hprod]
  have hfull : ∑ i, ∑ j, (C i j - Q * w i * w j) ^ 2 = ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
    rw [hsplit, hquad, hw']
    ring
  have hsub : ∑ i ∈ W, ∑ j ∈ W, (C i j - Q * w i * w j) ^ 2 ≤
      ∑ i, ∑ j, (C i j - Q * w i * w j) ^ 2 := by
    calc ∑ i ∈ W, ∑ j ∈ W, (C i j - Q * w i * w j) ^ 2
        ≤ ∑ i ∈ W, ∑ j, (C i j - Q * w i * w j) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ i, ∑ j, (C i j - Q * w i * w j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set a := ∑ i ∈ W, ∑ j ∈ W, w i * C i j * w j with hadef
  set b := ∑ i ∈ W, w i ^ 2 with hbdef
  have ha : a ≤ ν * b := hray w
  have ha' : -(ν * b) ≤ a := by
    have habs := hray (fun i => |w i|)
    have hb' : ∑ i ∈ W, |w i| ^ 2 = b := by simp [hbdef, sq_abs]
    rw [hb'] at habs
    have hcmp : ∀ i j, -(|w i| * C i j * |w j|) ≤ w i * C i j * w j := by
      intro i j
      have hc := hnonneg i j
      have h1 : -(|w i| * |w j|) ≤ w i * w j := by
        rw [← abs_mul]
        exact neg_abs_le _
      nlinarith
    have hsum : -(∑ i ∈ W, ∑ j ∈ W, |w i| * C i j * |w j|) ≤ a := by
      rw [hadef, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => hcmp i j
    linarith
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : 0 ≤ Q ^ 2 * b ^ 2 - 2 * Q * a + ν ^ 2 := by
    rcases le_total 0 Q with hQ | hQ
    · nlinarith [sq_nonneg (Q * b - ν), mul_le_mul_of_nonneg_left ha hQ]
    · nlinarith [sq_nonneg (Q * b + ν), mul_le_mul_of_nonpos_left ha' hQ]
  have hW := hsplit W
  rw [← hadef, ← hbdef] at hW
  linarith

/-- A sum over three distinct indices. -/
lemma sum_triple {n : ℕ} (f : Fin n → ℝ) (u x y : Fin n) (hux : u ≠ x) (huy : u ≠ y)
    (hxy : x ≠ y) : ∑ i ∈ ({u, x, y} : Finset (Fin n)), f i = f u + f x + f y := by
  rw [Finset.sum_insert (by simp [hux, huy]), Finset.sum_pair hxy]
  ring

/-- §9.1, two unlooped vertices: with the looped universal vertex `u` and two unlooped
nonadjacent vertices `x, y`, the block has eigenvalues `2, -1, 0`, so `R_* ≥ 1`. -/
lemma two_unlooped_error {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ)
    (heig : C *ᵥ w = Q • w) (u x y : Fin n) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (h1 : C u u = 1) (h2 : C u x = 1) (h3 : C x u = 1) (h4 : C u y = 1) (h5 : C y u = 1)
    (h6 : C x x = 0) (h7 : C y y = 0) (h8 : C x y = 0) (h9 : C y x = 0) :
    1 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  have h := rank_one_error_restrict C hnonneg w hw Q heig {u, x, y} 2 (by
    intro v
    simp only [sum_triple _ u x y hux huy hxy, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    nlinarith [sq_nonneg (v u - v x - v y), sq_nonneg (v x - v y)])
  simp only [sum_triple _ u x y hux huy hxy, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
  norm_num at h
  linarith

/-- §9.1, one unlooped vertex `y` adjacent to the universal vertex `u` but not to the looped
vertex `x`: the block has squared norm six and root below `9/4`, so `R_* ≥ 15/16`. -/
lemma mixed_unlooped_error {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ)
    (heig : C *ᵥ w = Q • w) (u x y : Fin n) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (h1 : C u u = 1) (h2 : C u x = 1) (h3 : C x u = 1) (h4 : C u y = 1) (h5 : C y u = 1)
    (h6 : C x x = 1) (h7 : C y y = 0) (h8 : C x y = 0) (h9 : C y x = 0) :
    15 / 16 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  have h := rank_one_error_restrict C hnonneg w hw Q heig {u, x, y} (9 / 4) (by
    intro v
    simp only [sum_triple _ u x y hux huy hxy, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    nlinarith [sq_nonneg (v u - 4 / 5 * v x - 4 / 5 * v y), sq_nonneg (v x - 16 / 9 * v y),
      sq_nonneg (v y)])
  simp only [sum_triple _ u x y hux huy hxy, h1, h2, h3, h4, h5, h6, h7, h8, h9] at h
  norm_num at h
  linarith

/-- The quadratic form of `J` with one missing loop at `u`, on the block `S`:
`∑_{S×S} v_i C_ij v_j = 2 v_u s + s^2` with `s = ∑_{S∖u} v`. -/
lemma missing_loop_quadratic {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (u : Fin n) (hu : u ∈ S) (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1)
    (v : Fin n → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, v i * C i j * v j =
      2 * v u * ∑ i ∈ S.erase u, v i + (∑ i ∈ S.erase u, v i) ^ 2 := by
  set s := ∑ i ∈ S.erase u, v i with hs
  have hrow_u : ∑ j ∈ S, v u * C u j * v j = v u * s := by
    rw [← Finset.add_sum_erase S _ hu, hS u hu u hu]
    simp only [and_self, ite_true, mul_zero, zero_mul, zero_add]
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hju : j ≠ u := Finset.ne_of_mem_erase hj
    rw [hS u hu j (Finset.mem_of_mem_erase hj), ite_eq_right (fun h => hju h.2)]
    ring
  have hrow : ∀ i ∈ S.erase u, ∑ j ∈ S, v i * C i j * v j = v i * (v u + s) := by
    intro i hi
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    have hiS := Finset.mem_of_mem_erase hi
    rw [← Finset.add_sum_erase S _ hu, hS i hiS u hu, ite_eq_right (fun h => hiu h.1), hs,
      mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hS i hiS j (Finset.mem_of_mem_erase hj), ite_eq_right (fun h => hiu h.1)]
      ring
  rw [← Finset.add_sum_erase S _ hu, hrow_u, Finset.sum_congr rfl hrow, ← Finset.sum_mul]
  rw [← hs]
  ring

/-- §9.1, the missing-loop pattern on `S`: for `ν > 0` with `(|S| - 1)(ν + 1) ≤ ν^2`,
`R_* ≥ |S|^2 - 1 - ν^2`. -/
lemma missing_loop_error {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ)
    (heig : C *ᵥ w = Q • w) (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S)
    (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) (ν : ℝ) (hν : 0 < ν)
    (hνeq : ((S.card : ℝ) - 1) * (ν + 1) ≤ ν ^ 2) :
    (S.card : ℝ) ^ 2 - 1 - ν ^ 2 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  have hcard : ((S.erase u).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩)]
    simp
  have hk0 : 0 ≤ (S.card : ℝ) - 1 := by
    rw [← hcard]
    positivity
  have hray : ∀ v : Fin n → ℝ, ∑ i ∈ S, ∑ j ∈ S, v i * C i j * v j ≤ ν * ∑ i ∈ S, v i ^ 2 := by
    intro v
    rw [missing_loop_quadratic C S u hu hS v, ← Finset.add_sum_erase S _ hu]
    set s := ∑ i ∈ S.erase u, v i
    set T := ∑ i ∈ S.erase u, v i ^ 2
    set k := (S.card : ℝ) - 1 with hkdef
    have hCS : s ^ 2 ≤ k * T := by
      have := sq_sum_le_card_mul_sum_sq (s := S.erase u) (f := v)
      rw [hcard] at this
      exact this
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hνk : k < ν := by
      rcases eq_or_lt_of_le hk0 with h | h
      · rw [← h]
        exact hν
      · nlinarith
    set x := v u
    have hid : (ν - k) * (k * ν * x ^ 2 - 2 * k * x * s + (ν - k) * s ^ 2) =
        ((ν - k) * s - k * x) ^ 2 + k * (ν ^ 2 - k * ν - k) * x ^ 2 := by ring
    have hq : 0 ≤ k * ν * x ^ 2 - 2 * k * x * s + (ν - k) * s ^ 2 := by
      have hr : 0 ≤ ((ν - k) * s - k * x) ^ 2 + k * (ν ^ 2 - k * ν - k) * x ^ 2 := by
        have : 0 ≤ ν ^ 2 - k * ν - k := by nlinarith
        positivity
      by_contra hcon
      push Not at hcon
      have := mul_neg_of_pos_of_neg (sub_pos.mpr hνk) hcon
      linarith
    rcases eq_or_lt_of_le hk0 with h | h
    · have hs0 : s ^ 2 ≤ 0 := by rw [← h] at hCS; linarith
      have : s = 0 := by nlinarith [sq_nonneg s]
      rw [this]
      nlinarith [sq_nonneg x]
    · have hkT : ν * s ^ 2 ≤ ν * (k * T) := mul_le_mul_of_nonneg_left hCS hν.le
      have : 0 ≤ k * (ν * (x ^ 2 + T) - (2 * x * s + s ^ 2)) := by nlinarith
      have := (mul_nonneg_iff_of_pos_left h).mp this
      linarith
  have h := rank_one_error_restrict C hnonneg w hw Q heig S ν hray
  have hsq : ∀ i ∈ S, ∀ j ∈ S, C i j ^ 2 = 1 * C i j * 1 := by
    intro i hi j hj
    rw [hS i hi j hj]
    split_ifs <;> norm_num
  have htot : ∑ i ∈ S, ∑ j ∈ S, C i j ^ 2 = (S.card : ℝ) ^ 2 - 1 := by
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsq i hi j hj]
    rw [missing_loop_quadratic C S u hu hS (fun _ => 1)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    ring
  rw [htot] at h
  exact h

/-- A principal block of a missing-loop pattern that contains the missing loop is again one. -/
lemma missing_loop_subset {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S W : Finset (Fin n))
    (u : Fin n) (hWS : W ⊆ S)
    (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) :
    ∀ i ∈ W, ∀ j ∈ W, C i j = if i = u ∧ j = u then 0 else 1 :=
  fun i hi j hj => hS i (hWS hi) j (hWS hj)

/-- §9.1: the missing-loop pattern on at least three vertices has `R_* > 8/15`
(on three vertices `R_* = (sqrt 3 - 1)^2`). -/
lemma missing_loop_error_three {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ)
    (heig : C *ᵥ w = Q • w) (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S) (hcard : 3 ≤ S.card)
    (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) :
    8 / 15 < ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  obtain ⟨W, huW, hWS, hW⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr hu) (by simp) hcard
  have h := missing_loop_error C hnonneg w hw Q heig W u (huW (Finset.mem_singleton_self u))
    (missing_loop_subset C S W u hWS hS) (1093 / 400) (by norm_num) (by rw [hW]; norm_num)
  rw [hW] at h
  norm_num at h
  linarith

/-- §9.1: the missing-loop pattern on at least four vertices has `R_* ≥ 5/8`
(on four vertices `R_* = ((sqrt 21 - 3)/2)^2`). -/
lemma missing_loop_error_four {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ)
    (heig : C *ᵥ w = Q • w) (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S) (hcard : 4 ≤ S.card)
    (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) :
    5 / 8 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  obtain ⟨W, huW, hWS, hW⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr hu) (by simp) hcard
  have h := missing_loop_error C hnonneg w hw Q heig W u (huW (Finset.mem_singleton_self u))
    (missing_loop_subset C S W u hWS hS) (18957 / 5000) (by norm_num) (by rw [hW]; norm_num)
  rw [hW] at h
  norm_num at h
  linarith

/-- §9.1, the exhaustive split for an active nonclique threshold graph on `S`: on `S` the entries
are `C_ij = 1 ↔ 1 < t_i t_j` with `t ≥ 0`, every vertex of `S` has a neighbour in `S`, and some
pair in `S` is not adjacent. Then `R_* ≥ 15/16`, or on `S` the graph is `J` with one missing
loop. -/
lemma nonclique_pattern_split {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ) (heig : C *ᵥ w = Q • w)
    (S : Finset (Fin n)) (t : Fin n → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hthr : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j)
    (hact : ∀ i ∈ S, ∃ j ∈ S, C i j = 1) (hnon : ∃ i ∈ S, ∃ j ∈ S, C i j = 0) :
    15 / 16 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 ∨
      ∃ u ∈ S, ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1 := by
  obtain ⟨i0, hi0, j0, hj0, hzero⟩ := hnon
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S t ⟨i0, hi0⟩
  have h01 : ∀ i j, C i j ≠ 1 → C i j = 0 := fun i j h => (hbin i j).resolve_right h
  have hsymm : ∀ i ∈ S, ∀ j ∈ S, C i j = C j i := by
    intro i hi j hj
    rcases hbin i j with h | h
    · have hji : C j i ≠ 1 := by
        intro h'
        have h2 := (hthr j hj i hi).mp h'
        rw [mul_comm] at h2
        rw [(hthr i hi j hj).mpr h2] at h
        norm_num at h
      rw [h, h01 j i hji]
    · rw [h, (hthr j hj i hi).mpr (by rw [mul_comm]; exact (hthr i hi j hj).mp h)]
  have huniv : ∀ i ∈ S, C i u = 1 := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := hact i hi
    have h1 := (hthr i hi j hj).mp hij
    have : t i * t j ≤ t i * t u := mul_le_mul_of_nonneg_left (hmax j hj) (ht i hi)
    exact (hthr i hi u hu).mpr (by linarith)
  have huniv' : ∀ i ∈ S, C u i = 1 := fun i hi => by rw [hsymm u hu i hi]; exact huniv i hi
  have huu : C u u = 1 := huniv u hu
  have hloop_t : ∀ i ∈ S, C i i = 1 → 1 < t i := by
    intro i hi h
    have h1 := (hthr i hi i hi).mp h
    by_contra hcon
    push Not at hcon
    nlinarith [ht i hi]
  have hunl_t : ∀ i ∈ S, C i i = 0 → t i ≤ 1 := by
    intro i hi h
    by_contra hcon
    push Not at hcon
    have h1 : 1 < t i * t i := by nlinarith
    rw [(hthr i hi i hi).mpr h1] at h
    norm_num at h
  have hll : ∀ i ∈ S, ∀ j ∈ S, C i i = 1 → C j j = 1 → C i j = 1 := by
    intro i hi j hj h1 h2
    have := hloop_t i hi h1
    have := hloop_t j hj h2
    exact (hthr i hi j hj).mpr (by nlinarith)
  have hzz : ∀ i ∈ S, ∀ j ∈ S, C i i = 0 → C j j = 0 → C i j = 0 := by
    intro i hi j hj h1 h2
    apply h01
    intro h
    have h3 := (hthr i hi j hj).mp h
    have := hunl_t i hi h1
    have := hunl_t j hj h2
    nlinarith [ht i hi, ht j hj]
  obtain ⟨y, hy, hyy⟩ : ∃ y ∈ S, C y y = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : C i0 i0 = 1 := (hbin i0 i0).resolve_left (hcon i0 hi0)
    have h2 : C j0 j0 = 1 := (hbin j0 j0).resolve_left (hcon j0 hj0)
    rw [hll i0 hi0 j0 hj0 h1 h2] at hzero
    norm_num at hzero
  have hyu : y ≠ u := fun h => by rw [h, huu] at hyy; norm_num at hyy
  by_cases htwo : ∃ y' ∈ S, C y' y' = 0 ∧ y' ≠ y
  · obtain ⟨y', hy', hy'y', hne'⟩ := htwo
    have hy'u : y' ≠ u := fun h => by rw [h, huu] at hy'y'; norm_num at hy'y'
    left
    exact le_trans (by norm_num) (two_unlooped_error C hnonneg w hw Q heig u y y'
      (Ne.symm hyu) (Ne.symm hy'u) (Ne.symm hne') huu (huniv' y hy) (huniv y hy)
      (huniv' y' hy') (huniv y' hy') hyy hy'y' (hzz y hy y' hy' hyy hy'y')
      (hzz y' hy' y hy hy'y' hyy))
  · push Not at htwo
    have hothers : ∀ i ∈ S, i ≠ y → C i i = 1 := by
      intro i hi hiy
      rcases hbin i i with h | h
      · exact absurd (htwo i hi h) hiy
      · exact h
    by_cases hmixed : ∃ x ∈ S, x ≠ y ∧ C x y = 0
    · obtain ⟨x, hx, hxy, hxy0⟩ := hmixed
      have hxu : x ≠ u := fun h => by rw [h, huniv' y hy] at hxy0; norm_num at hxy0
      left
      exact mixed_unlooped_error C hnonneg w hw Q heig u x y (Ne.symm hxu) (Ne.symm hyu) hxy
        huu (huniv' x hx) (huniv x hx) (huniv' y hy) (huniv y hy) (hothers x hx hxy) hyy hxy0
        (by rw [hsymm y hy x hx]; exact hxy0)
    · push Not at hmixed
      right
      refine ⟨y, hy, fun i hi j hj => ?_⟩
      by_cases hiy : i = y
      · by_cases hjy : j = y
        · rw [hiy, hjy, hyy]
          simp
        · rw [ite_eq_right (fun h => hjy h.2), hiy, hsymm y hy j hj]
          exact (hbin j y).resolve_left (hmixed j hj hjy)
      · rw [ite_eq_right (fun h => hiy h.1)]
        by_cases hjy : j = y
        · rw [hjy]
          exact (hbin i y).resolve_left (hmixed i hi hiy)
        · exact hll i hi j hj (hothers i hi hiy) (hothers j hj hjy)

/-- §9.1: every active nonclique threshold graph on at least four vertices has `R_* ≥ 5/8`. -/
lemma nonclique_error_four {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ) (heig : C *ᵥ w = Q • w)
    (S : Finset (Fin n)) (t : Fin n → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hthr : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j)
    (hact : ∀ i ∈ S, ∃ j ∈ S, C i j = 1) (hnon : ∃ i ∈ S, ∃ j ∈ S, C i j = 0)
    (hcard : 4 ≤ S.card) : 5 / 8 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  rcases nonclique_pattern_split C hnonneg hbin w hw Q heig S t ht hthr hact hnon with
    h | ⟨u, hu, hS⟩
  · linarith
  · exact missing_loop_error_four C hnonneg w hw Q heig S u hu hcard hS

/-- §9.1: every active nonclique threshold graph on at least three vertices has `R_* > 1/2`. -/
lemma nonclique_error_three {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ C i j) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ) (heig : C *ᵥ w = Q • w)
    (S : Finset (Fin n)) (t : Fin n → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hthr : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j)
    (hact : ∀ i ∈ S, ∃ j ∈ S, C i j = 1) (hnon : ∃ i ∈ S, ∃ j ∈ S, C i j = 0)
    (hcard : 3 ≤ S.card) : 1 / 2 < ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  rcases nonclique_pattern_split C hnonneg hbin w hw Q heig S t ht hthr hact hnon with
    h | ⟨u, hu, hS⟩
  · linarith
  · have := missing_loop_error_three C hnonneg w hw Q heig S u hu hcard hS
    linarith

end NLA.SP08.Proof

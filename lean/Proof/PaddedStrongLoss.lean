/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.StrongInterlacing
public import Proof.PaddedLists

/-! Reverse-negation keeps the padding and supplies the stronger loss for the actual lists. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma InterlacingLists.append_pair {xs ys : List ℝ} (h : InterlacingLists xs ys)
    (a b : ℝ) (hab : a ≤ b) (hb : ∀ x ∈ xs, b ≤ x) :
    InterlacingLists (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | single x =>
      exact .step (hb x (by simp)) hab (.single a)
  | @step x y z tail shorter hxy hyz ht ih =>
      exact .step hxy hyz (ih (fun r hr => hb r (by simp [hr])))

noncomputable def reverseNeg (xs : List ℝ) : List ℝ := xs.reverse.map (fun x => -x)

lemma reverseNeg_mem (xs : List ℝ) (s : ℝ) : -s ∈ reverseNeg xs ↔ s ∈ xs := by
  simp [reverseNeg]

lemma reverseNeg_sum (xs : List ℝ) : (reverseNeg xs).sum = -xs.sum := by
  simp only [reverseNeg, List.map_reverse, List.sum_reverse]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma reverseNeg_sq (xs : List ℝ) :
    ((reverseNeg xs).map (fun x => x ^ 2)).sum = (xs.map (fun x => x ^ 2)).sum := by
  simp [reverseNeg, List.map_map, Function.comp_def, List.map_reverse]

lemma InterlacingLists.reverse_neg {xs ys : List ℝ} (h : InterlacingLists xs ys) :
    InterlacingLists (reverseNeg xs) (reverseNeg ys) := by
  induction h with
  | single x => exact .single (-x)
  | @step x y z tail shorter hxy hyz ht ih =>
      have hb : ∀ r ∈ reverseNeg (z :: tail), -y ≤ r := by
        intro r hr
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        have hs' : s ∈ z :: tail := List.mem_reverse.mp hs
        have hh := ht.head_bounds.1 s hs'
        linarith
      have hnew := ih.append_pair (-x) (-y) (by linarith) hb
      simpa only [reverseNeg, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc] using hnew

lemma padded_strong_interlacing {xs ys : List ℝ} (D : AlternatingEndpoints xs ys)
    (hd : 0 ≤ D.survivor) (hex : ∃ s ∈ ys, s ≤ -1 / 2) :
    let rho := (D.middle.map (fun x => x ^ 2)).sum
    let tau := (ys.map (fun x => x ^ 2)).sum
    (D.survivor ≤ 1 / 2 →
      3 / 8 + D.survivor / 2 + D.survivor ^ 2 / 2 ≤ tau + rho) ∧
      (1 / 2 ≤ D.survivor → D.survivor ^ 2 + 1 / 2 ≤ tau + rho) := by
  dsimp only
  have hneg := D.interior.reverse_neg
  obtain ⟨s, hs, hsbound⟩ := hex
  cases heq : reverseNeg ys with
  | nil => rw [heq] at hneg; cases hneg
  | cons x tail =>
      rw [heq] at hneg
      have hsmem : -s ∈ x :: tail := by rw [← heq]; exact (reverseNeg_mem ys s).mpr hs
      have hhead := hneg.head_bounds.1 (-s) hsmem
      have hx : 1 / 2 ≤ x := by linarith
      have hd' : 0 ≤ (reverseNeg D.middle).sum - (x :: tail).sum := by
        rw [← heq, reverseNeg_sum, reverseNeg_sum]
        dsimp only [AlternatingEndpoints.survivor] at hd
        linarith
      have hstrong := strong_interlacing_loss x tail (reverseNeg D.middle) hneg hx hd'
      dsimp only at hstrong
      rw [← heq, reverseNeg_sum, reverseNeg_sum, reverseNeg_sq, reverseNeg_sq] at hstrong
      have hdsum : -D.middle.sum - -ys.sum = D.survivor := by
        dsimp only [AlternatingEndpoints.survivor]
        ring
      rw [hdsum] at hstrong
      apply strong_loss_minimum D.survivor _ _ hd _ hstrong
      apply List.sum_nonneg
      intro r hr
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact sq_nonneg v

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockSpectrum

/-! The order-two case of the asymmetric reduction, review §1.5. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma spread_sq_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) :
    spread A hA ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by
  have hrange : Set.range hA.eigenvalues = {hA.eigenvalues 0, hA.eigenvalues 1} := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  have hs := hA.trace_eq_sum_eigenvalues
  simp only [Matrix.trace_fin_two, Fin.sum_univ_two] at hs
  have hp := hA.det_eq_prod_eigenvalues
  simp only [Matrix.det_fin_two, Fin.prod_univ_two] at hp
  change A 0 0 + A 1 1 = hA.eigenvalues 0 + hA.eigenvalues 1 at hs
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = hA.eigenvalues 0 * hA.eigenvalues 1 at hp
  have hs2 := congrArg (fun r : ℝ => r ^ 2) hs
  rw [spread, hrange, csSup_pair, csInf_pair]
  by_cases h : hA.eigenvalues 0 ≤ hA.eigenvalues 1
  · simp only [sup_eq_right.mpr h, inf_eq_left.mpr h]
    nlinarith [hs2, hp]
  · have h' := le_of_not_ge h
    simp only [sup_eq_left.mpr h', inf_eq_right.mpr h']
    nlinarith [hs2, hp]

lemma maxSpreadSq_two (a : ℝ) (ha : -1 ≤ a ∧ a < 1) :
    maxSpreadSq 2 a = (1 - a) ^ 2 + 4 := by
  obtain ⟨k, hk1, hk2, hk⟩ := nearest_block_size_exists 2 (by norm_num) a ha
  have hk' : k = 1 := by omega
  subst k
  have h := nearest_block_polynomial 2 a ha.1 1 hk
  norm_num at h
  rw [← h]
  ring

lemma order_two_upper_bound (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A) :
    spread A hA ^ 2 ≤ maxSpreadSq 2 a := by
  have hd0 := hbox 0 0
  have hd1 := hbox 1 1
  have ho := hbox 0 1
  have hdiff : |A 0 0 - A 1 1| ≤ 1 - a := by
    apply abs_le.mpr
    constructor <;> linarith
  have hoff : |A 0 1| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [ha.1]
  have hd2 : (A 0 0 - A 1 1) ^ 2 ≤ (1 - a) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by linarith [ha.2])).mpr hdiff
  have ho2 : (A 0 1) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp hoff |>.1, abs_le.mp hoff |>.2]
  have hsym : A 1 0 = A 0 1 := by
    have h := congrFun (congrFun hA.eq (0 : Fin 2)) (1 : Fin 2)
    simpa [Matrix.conjTranspose_apply] using h
  rw [spread_sq_two A hA, hsym, maxSpreadSq_two a ha]
  nlinarith

end NLA.SP08.Proof

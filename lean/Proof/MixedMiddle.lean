/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MixedSpectra

/-! Middle-root locations for both mixed rank-one complements, with endpoint g=1 retained. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma four_charpoly_eval (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    A.charpoly.eval x = (x - orderedValue hA 0) *
      ((x - orderedValue hA 1) * ((x - orderedValue hA 2) * (x - orderedValue hA 3))) := by
  rw [ordered_charpoly_eval A hA]
  norm_num [Fin.prod_univ_succ]

lemma four_middle_tests (a b c d u v : ℝ) (ha : 1 < a) (hb : 0 < b)
    (hc : c < 0) (hd : d ≤ -1) (hu : 0 < u ∧ u ≤ 1) (hv : 0 < v ∧ v < 1)
    (hpos : 0 ≤ (u - a) * ((u - b) * ((u - c) * (u - d))))
    (hneg : 0 ≤ (-v - a) * ((-v - b) * ((-v - c) * (-v - d)))) : u ≤ b ∧ c ≤ -v := by
  constructor
  · by_contra h
    have h1 : u - a < 0 := by linarith
    have h2 : 0 < u - b := by linarith
    have h3 : 0 < (u - c) * (u - d) := mul_pos (by linarith) (by linarith)
    have hn := mul_neg_of_neg_of_pos h1 (mul_pos h2 h3)
    linarith
  · by_contra h
    have h1 : -v - a < 0 := by linarith
    have h2 : -v - b < 0 := by linarith
    have h3 : -v - c < 0 := by linarith
    have h4 : 0 < -v - d := by linarith
    have hn := mul_neg_of_neg_of_pos h1
      (mul_pos_of_neg_of_neg h2 (mul_neg_of_neg_of_pos h3 h4))
    linarith

lemma mixed_complement_middle_signs (z beta : ℝ) (hz : z = 0 ∨ z = 1)
    (hb : 0 < beta ∧ beta < 2) :
    let hT := (rankOneComplement_isHermitian (mixedArray z) (mixedArray_isHermitian z) beta).neg
    0 < orderedValue hT 1 ∧ orderedValue hT 2 < 0 := by
  dsimp only
  let T := -rankOneComplement (mixedArray z) beta
  let hT := (rankOneComplement_isHermitian (mixedArray z) (mixedArray_isHermitian z) beta).neg
  have hext := mixed_complement_extremes z beta hb
  have hpoly : beta * (orderedValue hT 0 * (orderedValue hT 1 *
      (orderedValue hT 2 * orderedValue hT 3))) = 2 - beta := by
    have hsec : beta * T.charpoly.eval 0 = 2 - beta := by
      rcases hz with rfl | rfl
      · simpa only [mixedZero, mixedBase, zero_pow (by decide : 4 ≠ 0),
          zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
          add_zero, sub_zero, neg_zero, zero_add, mul_one] using mixed_zero_secular beta 0 hb.1.ne'
      · simpa only [mixedOne, mixedBase, zero_pow (by decide : 4 ≠ 0),
          zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
          add_zero, sub_zero, neg_zero, zero_add, mul_one] using mixed_one_secular beta 0 hb.1.ne'
    rw [four_charpoly_eval T hT 0] at hsec
    nlinarith [hsec]
  have hbc : orderedValue hT 1 * orderedValue hT 2 < 0 := by
    by_contra h
    have hnn : 0 ≤ orderedValue hT 1 * orderedValue hT 2 := le_of_not_gt h
    have had : orderedValue hT 0 * orderedValue hT 3 < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hext.1]) (by linarith [hext.2])
    have hn := mul_nonpos_of_nonpos_of_nonneg had.le hnn
    have hn' := mul_nonpos_of_nonneg_of_nonpos hb.1.le hn
    nlinarith [hpoly, hn']
  have ho := orderedValue_antitone hT (by decide : (1 : Fin 4) ≤ 2)
  rcases mul_neg_iff.mp hbc with h | h
  · exact h
  · exfalso
    linarith [h.1, h.2]

lemma mixed_zero_middle_bounds (g : ℝ) (hg : 0 < g ∧ g ≤ 1) :
    let beta := 2 - g
    let hT := (rankOneComplement_isHermitian (mixedArray 0) (mixedArray_isHermitian 0) beta).neg
    2 * g / 5 ≤ orderedValue hT 1 ∧ orderedValue hT 2 ≤ -(11 / 20) := by
  dsimp only
  let beta := 2 - g
  let T := -rankOneComplement (mixedArray 0) beta
  let hT := (rankOneComplement_isHermitian (mixedArray 0) (mixedArray_isHermitian 0) beta).neg
  have hb : 0 < beta ∧ beta < 2 := by dsimp [beta]; constructor <;> linarith
  have hext := mixed_complement_extremes 0 beta hb
  have hmid := mixed_complement_middle_signs 0 beta (Or.inl rfl) hb
  have hP (x : ℝ) : beta * T.charpoly.eval x = mixedZero g x := by
    have h := mixed_zero_secular beta x hb.1.ne'
    have he : 2 - beta = g := by dsimp [beta]; ring
    simpa only [he] using h
  have htest1 : 0 ≤ T.charpoly.eval (2 * g / 5) := by
    have h := mixed_zero_positive_test g hg
    rw [← hP] at h
    nlinarith
  have htest2 : 0 ≤ T.charpoly.eval (-(11 / 20)) := by
    have h := mixed_zero_negative_test g hg.1.le
    rw [← hP] at h
    nlinarith
  rw [four_charpoly_eval T hT] at htest1 htest2
  exact four_middle_tests _ _ _ _ _ _ hext.1 hmid.1 hmid.2 hext.2
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ htest1 htest2

lemma mixed_one_middle_bounds (g : ℝ) (hg : 0 < g ∧ g ≤ 1) :
    let beta := 2 - g
    let hT := (rankOneComplement_isHermitian (mixedArray 1) (mixedArray_isHermitian 1) beta).neg
    g * (1 + g) / 2 ≤ orderedValue hT 1 ∧ orderedValue hT 2 ≤ -(1 / 2 - g / 5) := by
  dsimp only
  let beta := 2 - g
  let T := -rankOneComplement (mixedArray 1) beta
  let hT := (rankOneComplement_isHermitian (mixedArray 1) (mixedArray_isHermitian 1) beta).neg
  have hb : 0 < beta ∧ beta < 2 := by dsimp [beta]; constructor <;> linarith
  have hext := mixed_complement_extremes 1 beta hb
  have hmid := mixed_complement_middle_signs 1 beta (Or.inr rfl) hb
  have hP (x : ℝ) : beta * T.charpoly.eval x = mixedOne g x := by
    have h := mixed_one_secular beta x hb.1.ne'
    have he : 2 - beta = g := by dsimp [beta]; ring
    simpa only [he] using h
  have htest1 : 0 ≤ T.charpoly.eval (g * (1 + g) / 2) := by
    have h := mixed_one_positive_test g ⟨hg.1.le, hg.2⟩
    rw [← hP] at h
    nlinarith
  have htest2 : 0 ≤ T.charpoly.eval (-(1 / 2 - g / 5)) := by
    have h := mixed_one_negative_test g ⟨hg.1.le, hg.2⟩
    rw [← hP] at h
    nlinarith
  rw [four_charpoly_eval T hT] at htest1 htest2
  exact four_middle_tests _ _ _ _ _ _ hext.1 hmid.1 hmid.2 hext.2
    ⟨by nlinarith, by nlinarith⟩ ⟨by linarith, by linarith⟩ htest1 htest2

end NLA.SP08.Proof

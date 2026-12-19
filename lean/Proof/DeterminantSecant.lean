/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PaddedLists
public import Proof.SpectralDeterminant

/-! The determinant secant for actual matrices, including repeated top eigenvalues (§3.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma rank_one_padded_secant {k : ℕ} (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin (k + 2) → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hAB : B = A - t • vecMulVec w w) (hp : 0 ≤ orderedValue hA 0)
    (D : AlternatingEndpoints (paddedTail hA) (paddedInterior hB)) :
    let p := orderedValue hA 0
    t * (orderedVector hA 0 ⬝ᵥ w) ^ 2 * (p - D.hi) * (p - D.lo) ≤
      (p - orderedValue hB 0) * (p - orderedValue hB (Fin.last (k + 1))) * (p - D.survivor) := by
  dsimp only
  let p := orderedValue hA 0
  have hlist := rank_one_padded_lists A B hA hB w t ht hAB
  have hhimem : D.hi ∈ paddedTail hA := D.hi_mem
  have hhi : D.hi ≤ p := paddedTail_upper A hA hp D.hi hhimem
  have hcomp := D.comparison hlist p hhi
  have hsurv : D.survivor ≤ p := le_trans hcomp.2.1.2 hhi
  have htop := rank_one_downdate_value_le A B hA hB w t ht hAB 0
  have hlast := orderedValue_antitone hB
    (by change 0 ≤ k + 1; omega : (0 : Fin (k + 2)) ≤ Fin.last (k + 1))
  have hfactor : 0 ≤ (p - orderedValue hB 0) *
      (p - orderedValue hB (Fin.last (k + 1))) := by
    apply mul_nonneg (sub_nonneg.mpr htop)
    exact sub_nonneg.mpr (le_trans hlast htop)
  by_cases heq : D.hi = p
  · have hzero : p - D.hi = 0 := by rw [heq]; ring
    rw [hzero, mul_zero, zero_mul]
    exact mul_nonneg hfactor (sub_nonneg.mpr hsurv)
  · have hstrict : D.hi < p := lt_of_le_of_ne hhi heq
    have hmidpos := D.middle_product_pos p hstrict
    have hprod := mul_le_mul_of_nonneg_left hcomp.2.2.2 hfactor
    have hdet := padded_determinant_identity A B hA hB w t hAB
    change (p - orderedValue hB 0) * (p - orderedValue hB (Fin.last (k + 1))) *
      ((paddedInterior hB).map (fun x => p - x)).prod =
        t * (orderedVector hA 0 ⬝ᵥ w) ^ 2 *
          ((paddedTail hA).map (fun x => p - x)).prod at hdet
    rw [D.product_eq p] at hdet
    apply (mul_le_mul_iff_of_pos_right hmidpos).mp
    calc
      _ = (p - orderedValue hB 0) * (p - orderedValue hB (Fin.last (k + 1))) *
          ((paddedInterior hB).map (fun x => p - x)).prod := by rw [hdet]; ring
      _ ≤ _ := hprod
      _ = _ := by ring

end NLA.SP08.Proof

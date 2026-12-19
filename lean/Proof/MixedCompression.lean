/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MixedMiddle
public import Proof.NegatedMoments

/-! The mixed-array spectral tests transferred to full matrices (§§4.2–4.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma complement_submatrix {m n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin m → Fin n) (beta : ℝ) :
    (rankOneComplement H beta).submatrix f f = rankOneComplement (H.submatrix f f) beta := by
  apply Matrix.ext
  intro i j
  rfl

lemma mixed_full_rho {n : ℕ} (H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (hH : H.IsHermitian) (f : Fin 4 ↪ Fin (n + 4)) (z : ℝ)
    (hsub : H.submatrix f f = mixedArray z) (ys : List ℝ)
    (D : AlternatingEndpoints (paddedTail hH) ys) (r : ℝ) (hr : 0 < r)
    (hthird : r < orderedValue (mixedArray_isHermitian z) 2) :
    2 ≤ orderedValue hH 0 ∧
      r ^ 2 < frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2 := by
  have h0 := principal_compression_ordered_le f H hH (hH.submatrix f) 0
  have h1 := principal_compression_ordered_le f H hH (hH.submatrix f) 1
  have h2 := principal_compression_ordered_le f H hH (hH.submatrix f) 2
  have hb := principal_compression_bottom f H hH (hH.submatrix f)
  rw [orderedValue_congr hsub _ (mixedArray_isHermitian z) 0] at h0
  rw [orderedValue_congr hsub _ (mixedArray_isHermitian z) 1] at h1
  rw [orderedValue_congr hsub _ (mixedArray_isHermitian z) 2] at h2
  rw [orderedValue_congr hsub _ (mixedArray_isHermitian z) (Fin.last 3)] at hb
  have hp := mixedArray_two_top z
  change orderedValue (mixedArray_isHermitian z) 0 ≤ orderedValue hH 0 at h0
  change orderedValue (mixedArray_isHermitian z) 1 ≤ orderedValue hH 1 at h1
  change orderedValue (mixedArray_isHermitian z) 2 ≤ orderedValue hH 2 at h2
  have hbottom : orderedValue hH (Fin.last (n + 3)) < 0 :=
    lt_of_le_of_lt hb (mixedArray_bottom_negative z)
  have hs := padded_rho_third_lower H hH ys D (by linarith [hp.2]) hbottom.le
  exact ⟨hp.1.trans h0, by nlinarith⟩

lemma mixed_full_tau {n : ℕ} (H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (hH : H.IsHermitian) (f : Fin 4 ↪ Fin (n + 4)) (z beta : ℝ)
    (hsub : H.submatrix f f = mixedArray z) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsmall : let hT := (rankOneComplement_isHermitian (mixedArray z)
      (mixedArray_isHermitian z) beta).neg
      u ≤ orderedValue hT 1 ∧ orderedValue hT 2 ≤ -v) :
    u ^ 2 + v ^ 2 ≤ ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum := by
  let K := rankOneComplement H beta
  let hK := rankOneComplement_isHermitian H hH beta
  have heq : (-K).submatrix f f = -rankOneComplement (mixedArray z) beta := by
    apply Matrix.ext
    intro i j
    change -(H (f i) (f j) - (1 / beta) * (1 * 1)) =
      -((mixedArray z) i j - (1 / beta) * (1 * 1))
    rw [show H (f i) (f j) = mixedArray z i j from congrFun (congrFun hsub i) j]
  have h1 : u ≤ orderedValue (hK.neg.submatrix f) 1 := by
    rw [orderedValue_congr heq _
      (rankOneComplement_isHermitian (mixedArray z) (mixedArray_isHermitian z) beta).neg 1]
    exact hsmall.1
  have h2 : orderedValue (hK.neg.submatrix f) 2 ≤ -v := by
    rw [orderedValue_congr heq _
      (rankOneComplement_isHermitian (mixedArray z) (mixedArray_isHermitian z) beta).neg 2]
    exact hsmall.2
  have hs := compressed_middle_square_bound (-K) hK.neg f u v hu hv h1 h2
  have hm := paddedInterior_sq (-K) hK.neg
  rw [paddedInterior_neg_sq K hK] at hm
  rw [← hm] at hs
  exact hs

lemma mixed_zero_full_bound {n : ℕ} (H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (hH : H.IsHermitian) (f : Fin 4 ↪ Fin (n + 4)) (hsub : H.submatrix f f = mixedArray 0)
    (g : ℝ) (hg : 0 < g ∧ g ≤ 1) :
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH (2 - g))).map
      (fun x => x ^ 2)).sum
    (2 + g) * (1 + g) / 8 < (2 - g) * tau + g * (29 / 100) := by
  apply mixed_zero_compression_bound g _ ⟨hg.1.le, hg.2⟩
  exact mixed_full_tau H hH f 0 (2 - g) hsub (2 * g / 5) (11 / 20)
    (by linarith) (by norm_num) (mixed_zero_middle_bounds g hg)

lemma mixed_one_full_bound {n : ℕ} (H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (hH : H.IsHermitian) (f : Fin 4 ↪ Fin (n + 4)) (hsub : H.submatrix f f = mixedArray 1)
    (g : ℝ) (hg : 0 < g ∧ g ≤ 1) :
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH (2 - g))).map
      (fun x => x ^ 2)).sum
    (2 + g) * (1 + g) / 8 < (2 - g) * tau + g * (29 / 500) := by
  apply mixed_one_compression_bound g _ ⟨hg.1.le, hg.2⟩
  exact mixed_full_tau H hH f 1 (2 - g) hsub (g * (1 + g) / 2) (1 / 2 - g / 5)
    (by nlinarith) (by linarith) (mixed_one_middle_bounds g hg)

end NLA.SP08.Proof

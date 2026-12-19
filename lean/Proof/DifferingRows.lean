/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PaddedStrongLoss
public import Proof.NegatedMoments
public import Proof.SmallSpectralBounds

/-! The differing-row compression supplies the actual head-sensitive list loss (§4.6). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma ordered_neg_middle_three (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) :
    orderedValue hA.neg 1 = -orderedValue hA 1 := by
  have ht := ordered_trace A hA
  have hn := ordered_trace (-A) hA.neg
  rw [Matrix.trace_neg] at hn
  simp only [Fin.sum_univ_three] at ht hn
  have he := ordered_neg_extremes A hA
  change orderedValue hA.neg 0 = -orderedValue hA 2 ∧
    orderedValue hA.neg 2 = -orderedValue hA 0 at he
  linarith [he.1, he.2]

lemma differing_interior_witness {n : ℕ}
    (H : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (hH : H.IsHermitian)
    (f : Fin 3 ↪ Fin (n + 3)) (beta : ℝ) (hb : 0 < beta ∧ beta ≤ 2)
    (hsub : (-rankOneComplement H beta).submatrix f f = shiftedDiffering beta) :
    ∃ s ∈ paddedInterior (rankOneComplement_isHermitian H hH beta), s ≤ -1 / 2 := by
  let K := rankOneComplement H beta
  let hK := rankOneComplement_isHermitian H hH beta
  have heq : K.submatrix f f = -shiftedDiffering beta := by
    apply Matrix.ext
    intro i j
    have hh := congrFun (congrFun hsub i) j
    change -K (f i) (f j) = shiftedDiffering beta i j at hh
    change K (f i) (f j) = -shiftedDiffering beta i j
    linarith
  have hmid := principal_compression_ordered_lower f K hK (hK.submatrix f) 1
  rw [orderedValue_congr heq _ (shiftedDiffering_isHermitian beta).neg 1,
    ordered_neg_middle_three (shiftedDiffering beta) (shiftedDiffering_isHermitian beta)] at hmid
  have hind : (⟨n + 3 - 3 + (1 : Fin 3).val,
      by change n + 3 - 3 + 1 < n + 3; omega⟩ : Fin (n + 3)) = ⟨n + 1, by omega⟩ := by
    apply Fin.ext
    change n + 3 - 3 + 1 = n + 1
    omega
  rw [hind] at hmid
  refine ⟨orderedValue hK ⟨n + 1, by omega⟩, ?_, ?_⟩
  · apply (insertDescending_mem 0 _ (interiorEigenvalues hK)).mpr
    right
    apply List.mem_ofFn.mpr
    refine ⟨Fin.last n, ?_⟩
    congr 1
  · linarith [shiftedDiffering_middle beta hb]

lemma differing_rows_strong_loss {n : ℕ}
    (H : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (hH : H.IsHermitian)
    (f : Fin 3 ↪ Fin (n + 3)) (beta : ℝ) (hb : 0 < beta ∧ beta ≤ 2)
    (hsub : (-rankOneComplement H beta).submatrix f f = shiftedDiffering beta)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) (hd : 0 ≤ D.survivor) :
    let rho := frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum
    (D.survivor ≤ 1 / 2 → 3 / 8 + D.survivor / 2 + D.survivor ^ 2 / 2 ≤ tau + rho) ∧
      (1 / 2 ≤ D.survivor → D.survivor ^ 2 + 1 / 2 ≤ tau + rho) := by
  have h := padded_strong_interlacing D hd (differing_interior_witness H hH f beta hb hsub)
  dsimp only at h
  rw [padded_rho_moment H hH _ D] at h
  exact h

lemma differing_rows_tau_quarter {n : ℕ}
    (H : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (hH : H.IsHermitian)
    (f : Fin 3 ↪ Fin (n + 3)) (beta : ℝ) (hb : 0 < beta ∧ beta ≤ 2)
    (hsub : (-rankOneComplement H beta).submatrix f f = shiftedDiffering beta) :
    1 / 4 ≤ ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum := by
  obtain ⟨s, hs, hbound⟩ := differing_interior_witness H hH f beta hb hsub
  have hsq : s ^ 2 ≤ ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum := by
    apply List.single_le_sum _ (s ^ 2) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    intro r hr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    exact sq_nonneg v
  nlinarith

end NLA.SP08.Proof

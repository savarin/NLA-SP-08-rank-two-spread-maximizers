/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.DeterminantSecant
public import Proof.PerronOverlap
public import Proof.SpectralScaling
public import Proof.BinaryComplement

/-! Matrix and list identities for H-J/beta, with nonnegative determinant slack (§§3.3–3.5). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma outer_isHermitian {n : ℕ} (w : Fin n → ℝ) : (vecMulVec w w).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  change w j * w i = w i * w j
  ring

noncomputable def rankOneComplement {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := H - (1 / beta) • vecMulVec 1 1

lemma rankOneComplement_isHermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) : (rankOneComplement H beta).IsHermitian :=
  hH.sub ((outer_isHermitian 1).smul (by simp [IsSelfAdjoint]))

lemma rankOneComplement_scaled {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (hb : beta ≠ 0) : (-beta) • rankOneComplement H beta =
      binaryComplement (1 - beta) H := by
  apply Matrix.ext
  intro i j
  change -beta * (H i j - (1 / beta) * (1 * 1)) = 1 - (1 - (1 - beta)) * H i j
  field_simp [hb]
  ring

lemma rankOneComplement_trace {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta : ℝ) :
    (rankOneComplement H beta).trace = H.trace - (n : ℝ) / beta := by
  rw [rankOneComplement, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma rankOneComplement_moment {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (beta : ℝ) (hb : beta ≠ 0) :
    beta ^ 2 * frobeniusSq (rankOneComplement H beta) =
      (n : ℝ) ^ 2 - beta * (2 - beta) * frobeniusSq H := by
  have h := frobeniusSq_smul (rankOneComplement H beta) (-beta)
  rw [rankOneComplement_scaled H beta hb, binaryComplement_frobenius (1 - beta) H hbinary] at h
  nlinarith [h]

lemma rankOneComplement_spread {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (hb : 0 < beta) :
    spread (binaryComplement (1 - beta) H) (binaryComplement_isHermitian _ H hH) =
      beta * spread (rankOneComplement H beta) (rankOneComplement_isHermitian H hH beta) := by
  apply spread_of_negative_multiple _ _ _ _ beta hb.le
  exact (rankOneComplement_scaled H beta hb.ne').symm

lemma perron_padded_slack_nonneg {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hentries : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1) (ys : List ℝ)
    (D : AlternatingEndpoints (paddedTail hH) ys) (hp : 0 < orderedValue hH 0) :
    let p := orderedValue hH 0
    (((orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ)) ^ 2 - p) *
      (p - D.hi) * (p - D.lo)) / p ≥ 0 := by
  dsimp only
  let p := orderedValue hH 0
  have hhi : D.hi ≤ p := paddedTail_upper H hH hp.le D.hi D.hi_mem
  have hlo : D.lo ≤ p := paddedTail_upper H hH hp.le D.lo D.lo_mem
  by_cases heq : D.hi = p
  · have hz : p - D.hi = 0 := by rw [heq]; ring
    rw [hz, mul_zero, zero_mul, zero_div]
  · have hgap : orderedValue hH 1 < orderedValue hH 0 :=
      lt_of_le_of_lt (D.bounds _ (paddedTail_second_mem H hH)).2 (lt_of_le_of_ne hhi heq)
    have hv := simple_top_overlap H hH hentries hgap
    have hmean : orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ) =
        ∑ i, orderedVector hH 0 i := by simp only [dotProduct, Pi.one_apply, mul_one]
    rw [hmean]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hhi))
      (sub_nonneg.mpr hlo)) hp.le

lemma padded_delta_trace {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) :
    D.delta = (k + 2 : ℕ) / beta - orderedValue hH 0 +
      orderedValue (rankOneComplement_isHermitian H hH beta) 0 +
      orderedValue (rankOneComplement_isHermitian H hH beta) (Fin.last (k + 1)) := by
  dsimp [AlternatingEndpoints.delta]
  rw [paddedTail_sum H hH, paddedInterior_sum _ (rankOneComplement_isHermitian H hH beta),
    rankOneComplement_trace]
  ring

lemma padded_rho_moment {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (ys : List ℝ) (D : AlternatingEndpoints (paddedTail hH) ys) :
    (D.middle.map (fun x => x ^ 2)).sum =
      frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2 := by
  rw [D.middle_sq, paddedTail_sq H hH]

lemma complement_trace_identity {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (hb : beta ≠ 0)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) :
    beta * (-orderedValue (rankOneComplement_isHermitian H hH beta) (Fin.last (k + 1)) -
      orderedValue (rankOneComplement_isHermitian H hH beta) 0) =
      (k + 2 : ℕ) - beta * (orderedValue hH 0 + D.delta) := by
  rw [padded_delta_trace H hH beta D]
  field_simp [hb]
  ring

lemma complement_moment_identity {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (beta : ℝ) (hb : beta ≠ 0) (q : ℝ) :
    beta ^ 2 * ((-orderedValue (rankOneComplement_isHermitian H hH beta)
        (Fin.last (k + 1))) ^ 2 + orderedValue (rankOneComplement_isHermitian H hH beta) 0 ^ 2 +
      ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map (fun x => x ^ 2)).sum) =
      (k + 2 : ℕ) ^ 2 - beta * (2 - beta) * (q ^ 2 + (frobeniusSq H - q ^ 2)) := by
  rw [paddedInterior_sq _ (rankOneComplement_isHermitian H hH beta)]
  have h := rankOneComplement_moment H hbinary beta hb
  nlinarith [h]

end NLA.SP08.Proof

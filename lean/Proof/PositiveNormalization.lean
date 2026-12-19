/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BinaryComplement
public import Proof.KernelLowerBound

/-! The positive-branch bottom-root bound and normalized parameter inequalities (§6.1). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma weighted_positive_complement_lower {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1) (x : Fin n → ℝ) :
    -(1 - a) * (∑ i, w i) / 2 * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (weightedArray w (binaryComplement a H) *ᵥ x) := by
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j => 1 - H i j
  have hE : ∀ i j, 0 ≤ E i j ∧ E i j ≤ 1 := by
    intro i j
    dsimp [E]
    constructor <;> linarith [(hH i j).1, (hH i j).2]
  have hmatrix : weightedArray w (binaryComplement a H) =
      a • vecMulVec (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)) +
        (1 - a) • weightedArray w E := by
    apply Matrix.ext
    intro i j
    change weightedArray w (binaryComplement a H) i j =
      a * (Real.sqrt (w i) * Real.sqrt (w j)) + (1 - a) * weightedArray w E i j
    rw [weightedArray_apply, weightedArray_apply]
    change Real.sqrt (w i) * (1 - (1 - a) * H i j) * Real.sqrt (w j) =
      a * (Real.sqrt (w i) * Real.sqrt (w j)) +
        (1 - a) * (Real.sqrt (w i) * (1 - H i j) * Real.sqrt (w j))
    ring
  rw [hmatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, quadratic_outer]
  simp only [smul_eq_mul]
  have hbound := weighted_kernel_quadratic_lower w hw E hE x
  have hscaled := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr ha.2)
  have hpositive := mul_nonneg ha.1 (sq_nonneg (x ⬝ᵥ (fun i => Real.sqrt (w i))))
  nlinarith

lemma positive_bottom_eigenvalue_bound {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hentries : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1) :
    ∀ i, -(1 - a) * (∑ j, w j) / 2 ≤
      (weightedArray_isHermitian w _ (binaryComplement_isHermitian a H hH)).eigenvalues i := by
  intro i
  let hA := weightedArray_isHermitian w _ (binaryComplement_isHermitian a H hH)
  have h := weighted_positive_complement_lower w hw a ha H hentries (hA.eigenvectorBasis i)
  rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, eigenvector_dot_self _ hA i] at h
  simpa only [smul_eq_mul, mul_one] using h

lemma positive_normalization_parameters (N beta L : ℝ) (hN : 2 ≤ N)
    (hb : 0 < beta ∧ beta < 1) (htop : beta * L ≤ N) (hspread : N < beta * (L + 1)) :
    beta / N ≤ 1 / L ∧ 1 / L < beta / (N - beta) ∧ 1 / L < 1 ∧
      N / 2 < L ∧ (1 / L) * (N - 1) < beta := by
  have hNpos : 0 < N := by linarith
  have hL : 1 < L := by
    by_contra h
    have hmul := mul_le_mul_of_nonneg_left (show L + 1 ≤ 2 by linarith) hb.1.le
    nlinarith
  have hLpos : 0 < L := by linarith
  have hden : 0 < N - beta := by linarith [hb.2]
  have hhalf : N / 2 < L := by
    have hm := mul_lt_mul_of_pos_right hb.2 (show 0 < L + 1 by linarith)
    nlinarith
  refine ⟨?_, ?_, ?_, hhalf, ?_⟩
  · apply (div_le_div_iff₀ hNpos hLpos).mpr
    simpa only [one_mul] using htop
  · apply (div_lt_div_iff₀ hLpos hden).mpr
    nlinarith
  · exact (div_lt_one hLpos).mpr hL
  · have hbound : N - 1 < beta * L := by nlinarith [hb.2]
    have hdiv := (div_lt_iff₀ hLpos).mpr hbound
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hdiv

/-- The rounded spread lower bound with its positive denominators cleared gives `eta < 4/5`. -/
lemma positive_eta_four_fifths (n N beta L : ℝ) (hn : 4 ≤ n) (hN : 2 ≤ N)
    (hb : 0 < beta ∧ beta < 1) (hL : 0 < L)
    (hbound : N ^ 2 * (16 * n ^ 2 - beta * (4 - beta) ^ 2) ≤
      4 * n ^ 2 * (4 - beta) * beta ^ 2 * (L + 1) ^ 2) : 1 / L < 4 / 5 := by
  have hn2 : 16 ≤ n ^ 2 := by nlinarith
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hc : 0 < 4 - beta := by linarith [hb.2]
  have hcoef1 : beta ^ 2 * (4 - beta) ≤ 3 := by
    have hf := mul_nonneg (sub_nonneg.mpr hb.2.le)
      (show 0 ≤ 3 + 3 * beta - beta ^ 2 by nlinarith [hb.1, hb.2])
    nlinarith
  have hcoef2 : beta * (4 - beta) ^ 2 ≤ 9 := by
    have hf := mul_nonneg (sub_nonneg.mpr hb.2.le)
      (show 0 ≤ beta ^ 2 - 7 * beta + 9 by nlinarith [hb.2, sq_nonneg beta])
    nlinarith
  have hLstrong : 5 / 4 < L := by
    by_contra h
    have hLsq : (L + 1) ^ 2 ≤ 81 / 16 := by nlinarith [le_of_not_gt h]
    have hu1 := mul_le_mul_of_nonneg_left hcoef1
      (show 0 ≤ 4 * n ^ 2 * (L + 1) ^ 2 by positivity)
    have hu2 := mul_le_mul_of_nonneg_left hLsq (show 0 ≤ 12 * n ^ 2 by positivity)
    have hl1 := mul_le_mul_of_nonneg_left hcoef2 (sq_nonneg N)
    have hl2 := mul_le_mul_of_nonneg_right hN2
      (show 0 ≤ 16 * n ^ 2 - 9 by nlinarith)
    nlinarith [hbound, hu1, hu2, hl1, hl2]
  apply (div_lt_iff₀ hL).mpr
  linarith

lemma positive_interval_bottom_bound {n : ℕ} (a : ℝ) (ha : 0 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (p : ExtremePair A hA) : -(1 - a) * (n : ℝ) / 2 ≤ sInf (Set.range hA.eigenvalues) := by
  let H := endpointDeficit a A
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hH : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    change 0 ≤ (1 - A i j) / (1 - a) ∧ (1 - A i j) / (1 - a) ≤ 1
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
    · apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
  have hmatrix : weightedArray (fun _ : Fin n => (1 : ℝ)) (binaryComplement a H) = A := by
    rw [binaryComplement_endpointDeficit a ha.2 A]
    apply Matrix.ext
    intro i j
    simp only [weightedArray_apply, Real.sqrt_one, one_mul, mul_one]
  have hbound := weighted_positive_complement_lower (fun _ : Fin n => (1 : ℝ))
    (by intro i; norm_num) a ⟨ha.1, ha.2.le⟩ H hH p.y
  rw [hmatrix, p.bottom_eigen, dotProduct_smul, p.y_unit] at hbound
  simpa only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using hbound

lemma positive_maximizer_normalization {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) (p : ExtremePair A hA) :
    ∃ r L N : ℝ, 0 < r ∧ r ≤ (n : ℝ) / 2 ∧ 2 ≤ N ∧ 0 < L ∧
      (1 - a) * r = -sInf (Set.range hA.eigenvalues) ∧
      (1 - a) * r * L = sSup (Set.range hA.eigenvalues) ∧ N * r = n ∧
      (1 - a) / N ≤ 1 / L ∧ 1 / L < (1 - a) / (N - (1 - a)) ∧
        1 / L < 1 ∧ N / 2 < L ∧ (1 / L) * (N - 1) < 1 - a := by
  have ha' : -1 ≤ a ∧ a < 1 := ⟨by linarith [ha.1], ha.2⟩
  have hsign := maximizer_extreme_signs hn a ha' A hA hbox hmax p
  have hb : 0 < 1 - a := by linarith [ha.2]
  let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
  have hr : 0 < r := div_pos (neg_pos.mpr hsign.1) hb
  have hroot : (1 - a) * r = -sInf (Set.range hA.eigenvalues) := mul_div_cancel₀ _ hb.ne'
  have hbottom := positive_interval_bottom_bound a ⟨ha.1.le, ha.2⟩ A hA hbox p
  have hrbound : r ≤ (n : ℝ) / 2 := by nlinarith [hroot, hbottom]
  let L := sSup (Set.range hA.eigenvalues) / ((1 - a) * r)
  let N := (n : ℝ) / r
  have hL : 0 < L := div_pos hsign.2 (mul_pos hb hr)
  have htop : (1 - a) * r * L = sSup (Set.range hA.eigenvalues) :=
    mul_div_cancel₀ _ (mul_pos hb hr).ne'
  have hNr : N * r = n := div_mul_cancel₀ _ hr.ne'
  have hN : 2 ≤ N := by nlinarith [hrbound, hNr]
  have hnorm := frobeniusSq_le_order_sq A (by
    intro i j
    have h := hbox i j
    constructor <;> linarith [ha.1])
  have hq := p.extrema_sq_le_frobenius
  have htopbound : sSup (Set.range hA.eigenvalues) ≤ n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hq.1]
  have hs := maximizer_spread_gt_order hn a ha' A hA hmax
  have hscaled_top : (1 - a) * L ≤ N := by
    apply (mul_le_mul_iff_of_pos_right hr).mp
    nlinarith [htop, hNr]
  have hscaled_spread : N < (1 - a) * (L + 1) := by
    apply (mul_lt_mul_iff_of_pos_right hr).mp
    dsimp [spread] at hs
    nlinarith [htop, hNr, hroot, hs]
  have hparams := positive_normalization_parameters N (1 - a) L hN
    ⟨hb, by linarith [ha.1]⟩ hscaled_top hscaled_spread
  exact ⟨r, L, N, hr, hrbound, hN, hL, hroot, htop, hNr, hparams⟩

lemma positive_maximizer_eta_lt_four_fifths {n : ℕ} (hn : 4 ≤ n) (a : ℝ)
    (ha : 0 < a ∧ a < 1) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (r L N : ℝ) (_hr : 0 < r) (hL : 0 < L) (hN : 2 ≤ N) (hNr : N * r = n)
    (hspread : spread A hA = (1 - a) * r * (L + 1)) : 1 / L < 4 / 5 := by
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hc : 0 < 3 + a := by linarith [ha.1]
  have ha' : -1 ≤ a ∧ a < 1 := ⟨by linarith [ha.1], ha.2⟩
  have hallow := maximizer_rounding_allowance (by omega : 2 ≤ n) a ha' A hA hmax
  have hraw := (div_le_iff₀ hb).mp (hallow.1.trans hallow.2)
  have hmul := mul_le_mul_of_nonneg_left hraw hc.le
  rw [mul_sub, mul_div_cancel₀ _ hc.ne', hspread] at hmul
  have hbase : 16 * (n : ℝ) ^ 2 - (1 - a) * (3 + a) ^ 2 ≤
      4 * (3 + a) * (1 - a) ^ 2 * r ^ 2 * (L + 1) ^ 2 := by nlinarith [hmul]
  have hsquare : N ^ 2 * r ^ 2 = (n : ℝ) ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hNr
    nlinarith [h]
  have hnormalized := mul_le_mul_of_nonneg_left hbase (sq_nonneg N)
  have hright : N ^ 2 * (4 * (3 + a) * (1 - a) ^ 2 * r ^ 2 * (L + 1) ^ 2) =
      4 * (n : ℝ) ^ 2 * (3 + a) * (1 - a) ^ 2 * (L + 1) ^ 2 := by
    calc
      _ = 4 * (3 + a) * (1 - a) ^ 2 * (N ^ 2 * r ^ 2) * (L + 1) ^ 2 := by ring
      _ = _ := by rw [hsquare]; ring
  rw [hright] at hnormalized
  apply positive_eta_four_fifths n N (1 - a) L (by exact_mod_cast hn) hN
    ⟨hb, by linarith [ha.1]⟩ hL
  simpa only [show 4 - (1 - a) = 3 + a by ring] using hnormalized

end NLA.SP08.Proof

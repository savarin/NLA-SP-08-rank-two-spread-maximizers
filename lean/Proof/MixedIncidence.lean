/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MixedCompression
public import Proof.NegativeNecessary

/-! Actual matrix exclusion once the mixed-compression estimates hold (§4.5). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

set_option maxHeartbeats 800000 in
-- This assembly combines the trace identities, matrix master inequality, and strict margins.
lemma matrix_mixed_incidence_impossible {k : ℕ}
    (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hH : H.IsHermitian)
    (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (g : ℝ) (hg : 0 < g ∧ g ≤ 1)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH (2 - g))))
    (h0 : ℝ) (hh0 : 0 ≤ h0 ∧ h0 ≤ 1)
    (hp : 2 ≤ orderedValue hH 0) (hbp : 1 ≤ D.hi)
    (hproduct : 1 ≤ orderedValue hH 0 * (-D.lo))
    (hrho : h0 + 9 / 1024 <
      frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2)
    (hmix : (2 + g) * (1 + g) / 8 < (2 - g) *
      ((paddedInterior (rankOneComplement_isHermitian H hH (2 - g))).map
        (fun x => x ^ 2)).sum + g * h0)
    (hcap : (4 * (k + 2 : ℕ) ^ 2 / (2 + g) -
      spread (binaryComplement (g - 1) H) (binaryComplement_isHermitian _ H hH) ^ 2) /
        (2 - g) ≤ (2 + g) / 4) : False := by
  let beta := 2 - g
  let p := orderedValue hH 0
  let delta := D.delta
  let d := D.survivor
  let rho := frobeniusSq H - p ^ 2 - D.hi ^ 2 - D.lo ^ 2
  let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
    (fun x => x ^ 2)).sum
  let W := (((orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ)) ^ 2 - p) *
    (p - D.hi) * (p - D.lo)) / p
  let h := p + delta - (k + 2 : ℕ) / (2 + g)
  let Delta := (4 * (k + 2 : ℕ) ^ 2 / (2 + g) -
    spread (binaryComplement (g - 1) H) (binaryComplement_isHermitian _ H hH) ^ 2) / beta
  have hb : 0 < beta ∧ beta < 2 := by dsimp [beta]; constructor <;> linarith
  have hppos : 0 < p := by dsimp [p]; linarith
  have hentries : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    rcases hbinary i j with he | he <;> rw [he] <;> norm_num
  obtain ⟨hlo, hhi, hdel, hd, hrhononneg, htaubound⟩ :=
    complement_padded_data H hH hbinary beta hb.1 hppos D
  have hWnonneg : 0 ≤ W := perron_padded_slack_nonneg H hH hentries _ D hppos
  have hgamma : 2 - beta = g := by dsimp [beta]; ring
  have hc : 4 - beta = 2 + g := by dsimp [beta]; ring
  have ha : 1 - beta = g - 1 := by dsimp [beta]; ring
  have hmaster := matrix_master_inequality H hH hbinary beta hb hppos D
  dsimp only at hmaster
  rw [hgamma, hc, ha] at hmaster
  change (2 + g) * (h - masterAlpha g (d / p) * delta) ^ 2 +
    4 / masterM g (d / p) * (masterB g p d delta rho tau + g * W) ≤ Delta at hmaster
  have hBcap := master_B_cap g p d delta rho tau W h Delta hg.1.le hppos
    (hd.2.trans hhi.2) hmaster hcap
  have hdef := matrix_deficit_identity H hH hbinary beta hb.1 (by dsimp [beta]; linarith) D
  dsimp only at hdef
  rw [hgamma, hc, ha] at hdef
  change Delta = (2 + g) * h ^ 2 +
    2 * g * (frobeniusSq H - (p + delta) ^ 2) + 2 * beta * tau at hdef
  have hR : 1 ≤ frobeniusSq H - p ^ 2 := by
    change 0 ≤ rho at hrhononneg
    dsimp only [rho] at hrhononneg
    nlinarith [sq_nonneg D.lo]
  have hdelta : 0 < delta := by
    by_contra hnot
    have hdn : delta ≤ 0 := le_of_not_gt hnot
    have hq : 0 ≤ p + delta := by linarith [hdel.1, hlo.1]
    have ht : 1 ≤ frobeniusSq H - (p + delta) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ -delta) hq]
    have ht' := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 2 * g)
    have hs := mul_nonneg (by linarith : 0 ≤ 2 + g) (sq_nonneg h)
    have hremain := mul_nonneg hg.1.le (by linarith : 0 ≤ 1 - h0)
    change (2 + g) * (1 + g) / 8 < beta * tau + g * h0 at hmix
    change Delta ≤ (2 + g) / 4 at hcap
    nlinarith
  have hdeq : d = D.hi - (-D.lo) - delta := by
    have hh := D.survivor_eq
    change d = D.hi + D.lo - delta at hh
    linarith
  have hx : d / p < 1 / 2 := negative_large_ratio_impossible g p d delta rho tau W
    D.hi (-D.lo) hg hppos (hd.2.trans hhi.2) hdelta.le hrhononneg htaubound hhi.2
    hdeq hproduct hWnonneg hBcap
  have hnecessary := negative_necessary_inequality g p d delta rho tau W ⟨hg.1.le, hg.2⟩
    hppos ⟨hdelta.le, hdel.2.trans hhi.2⟩ hx hBcap
  exact mixed_incidence_scalar_impossible g p d delta rho tau W h0 hg hp hWnonneg
    hrho hmix hnecessary

def mixedLoopEmbedding : Fin 2 ↪ Fin 4 where
  toFun i := ![0, 3] i
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

lemma mixedLoop_submatrix (z : ℝ) :
    (mixedArray z).submatrix mixedLoopEmbedding mixedLoopEmbedding = loopNeighbor := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mixed_incidence_impossible {n : ℕ}
    (H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) (hH : H.IsHermitian)
    (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (f : Fin 4 ↪ Fin (n + 4))
    (z : ℝ) (hz : z = 0 ∨ z = 1) (hsub : H.submatrix f f = mixedArray z)
    (g : ℝ) (hg : 0 < g ∧ g ≤ 1)
    (hcap : (4 * (n + 4 : ℕ) ^ 2 / (2 + g) -
      spread (binaryComplement (g - 1) H) (binaryComplement_isHermitian _ H hH) ^ 2) /
        (2 - g) ≤ (2 + g) / 4) : False := by
  classical
  have hb : 0 < 2 - g := by linarith
  obtain ⟨D⟩ := complement_padded_endpoints H hH (2 - g) hb
  let f2 := mixedLoopEmbedding.trans f
  have hloop : H.submatrix f2 f2 = loopNeighbor := by
    calc
      _ = (H.submatrix f f).submatrix mixedLoopEmbedding mixedLoopEmbedding := rfl
      _ = _ := by rw [hsub, mixedLoop_submatrix]
  have hl := loop_neighbor_spectral_bounds H hH f2 hloop
  have h1 := principal_compression_ordered_le f H hH (hH.submatrix f) 1
  rw [orderedValue_congr hsub _ (mixedArray_isHermitian z) 1] at h1
  change orderedValue (mixedArray_isHermitian z) 1 ≤ orderedValue hH 1 at h1
  have hsecond : 1 ≤ orderedValue hH 1 := (mixedArray_two_top z).2.trans h1
  have he := paddedTail_endpoints H hH _ D
  have hbp : 1 ≤ D.hi := by rw [he.1]; exact hsecond.trans (le_max_left _ _)
  have hlo : D.lo = orderedValue hH (Fin.last (n + 3)) := by
    rw [he.2, min_eq_left hl.2.1.le]
  have hproduct : 1 ≤ orderedValue hH 0 * (-D.lo) := by rw [hlo]; exact hl.2.2.2
  rcases hz with rfl | rfl
  · have hr := mixed_full_rho H hH f 0 hsub _ D (11 / 20) (by norm_num) mixedArray_third_zero
    exact matrix_mixed_incidence_impossible H hH hbinary g hg D (29 / 100)
      (by norm_num) hr.1 hbp hproduct (mixed_zero_margin.trans hr.2)
      (mixed_zero_full_bound H hH f hsub g hg) hcap
  · have hr := mixed_full_rho H hH f 1 hsub _ D (13 / 50) (by norm_num) mixedArray_third_one
    exact matrix_mixed_incidence_impossible H hH hbinary g hg D (29 / 500)
      (by norm_num) hr.1 hbp hproduct (mixed_one_margin.trans hr.2)
      (mixed_one_full_bound H hH f hsub g hg) hcap

end NLA.SP08.Proof

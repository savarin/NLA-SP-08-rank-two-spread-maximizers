/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneComplement
public import Proof.MasterInequality

/-! The matrix completed-square master inequality, with every spectral premise supplied. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

set_option maxHeartbeats 800000 in
-- The combined trace, determinant, and square identities require a larger elaboration budget.
lemma matrix_master_inequality {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (beta : ℝ) (hb : 0 < beta ∧ beta < 2) (hp : 0 < orderedValue hH 0)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) :
    let p := orderedValue hH 0
    let delta := D.delta
    let d := D.survivor
    let rho := frobeniusSq H - p ^ 2 - D.hi ^ 2 - D.lo ^ 2
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum
    let W := (((orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ)) ^ 2 - p) *
      (p - D.hi) * (p - D.lo)) / p
    let h := p + delta - (k + 2 : ℕ) / (4 - beta)
    (4 - beta) * (h - masterAlpha (2 - beta) (d / p) * delta) ^ 2 +
      4 / masterM (2 - beta) (d / p) * (masterB (2 - beta) p d delta rho tau + (2 - beta) * W) ≤
        (4 * (k + 2 : ℕ) ^ 2 / (4 - beta) -
          spread (binaryComplement (1 - beta) H)
            (binaryComplement_isHermitian _ H hH) ^ 2) / beta := by
  dsimp only
  let K := rankOneComplement H beta
  let hK := rankOneComplement_isHermitian H hH beta
  let p := orderedValue hH 0
  let delta := D.delta
  let d := D.survivor
  let rho := frobeniusSq H - p ^ 2 - D.hi ^ 2 - D.lo ^ 2
  let tau := ((paddedInterior hK).map (fun x => x ^ 2)).sum
  let v := (orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ)) ^ 2
  let W := ((v - p) * (p - D.hi) * (p - D.lo)) / p
  let q := p + delta
  let t := frobeniusSq H - q ^ 2
  let L := ((2 - beta) * t + beta * tau) / 2
  let h := q - (k + 2 : ℕ) / (4 - beta)
  let n : ℝ := (k + 2 : ℕ)
  let u := orderedValue hK 0
  let l := -orderedValue hK (Fin.last (k + 1))
  let defect := (D.hi - delta) * (-D.lo + delta)
  have hbeta : 2 - (2 - beta) = beta := by ring
  have hc : 2 + (2 - beta) = 4 - beta := by ring
  have hlist := rank_one_padded_lists H K hH hK 1 (1 / beta) (div_nonneg (by norm_num) hb.1.le) rfl
  have hhi : D.hi ≤ p := paddedTail_upper H hH hp.le D.hi D.hi_mem
  have hcomp := D.comparison hlist p hhi
  have hd : d ≤ p := le_trans hcomp.2.1.2 hhi
  have hdeq : d = D.hi + D.lo - delta := D.survivor_eq
  have hdeq' : D.hi - -D.lo - delta = d := by linarith [hdeq]
  have htrace : beta * (l - u) = n - beta * (p + delta) :=
    complement_trace_identity H hH beta hb.1.ne' D
  have hmoment : beta ^ 2 * (l ^ 2 + u ^ 2 + tau) =
      n ^ 2 - beta * (2 - beta) * ((p + delta) ^ 2 + t) := by
    simpa only [q, t] using complement_moment_identity H hH hbinary beta hb.1.ne' q
  have hproduct : beta * (p + l) * (p - u) =
      L + p ^ 2 + (2 - beta) * p * delta + delta ^ 2 - n * delta := by
    have hx := spectral_secant_trace_identity (2 - beta) n p delta t tau l u
      (by simpa only [hbeta] using hb.1.ne') (by simpa only [hbeta] using htrace)
      (by simpa only [hbeta] using hmoment)
    simpa only [hbeta] using hx
  have hsec := rank_one_padded_secant H K hH hK 1 (1 / beta)
    (div_nonneg (by norm_num) hb.1.le) rfl hp.le D
  change (1 / beta) * v * (p - D.hi) * (p - D.lo) ≤
    (p - u) * (p - orderedValue hK (Fin.last (k + 1))) * (p - d) at hsec
  have hl : p - orderedValue hK (Fin.last (k + 1)) = p + l := by dsimp [l]; ring
  rw [hl] at hsec
  have hscaled := mul_le_mul_of_nonneg_left hsec hb.1.le
  have hleft : beta * ((1 / beta) * v * (p - D.hi) * (p - D.lo)) =
      v * (p - D.hi) * (p - D.lo) := by
    have hinv : beta * (1 / beta) = 1 := mul_div_cancel₀ _ hb.1.ne'
    calc
      _ = (beta * (1 / beta)) * v * (p - D.hi) * (p - D.lo) := by ring
      _ = _ := by rw [hinv, one_mul]
  rw [hleft] at hscaled
  have hpmul := congrArg (fun x : ℝ => x * (p - d)) hproduct
  have hsec' : v * (p - D.hi) * (p + -D.lo) ≤
      (p - (D.hi - -D.lo - delta)) *
        (L + p ^ 2 + (2 - beta) * p * delta + delta ^ 2 - n * delta) := by
    rw [hdeq']
    nlinarith [hscaled, hpmul]
  have hrearr := secant_rewrite p D.hi (-D.lo) delta v L (2 - beta) n hp.ne' hsec'
  rw [hdeq'] at hrearr
  have hsecfinal : p * (p - d) * (p - delta) - p * defect + p * W ≤
      (p - d) * (L + p ^ 2 + (2 - beta) * p * delta + delta ^ 2 - n * delta) := by
    simpa only [defect, W, sub_eq_add_neg, mul_assoc] using hrearr
  have hdefect : 2 * defect = t + 2 * p * delta - d ^ 2 - rho := by
    dsimp [defect, t, rho, q]
    rw [hdeq]
    ring
  have hmaster := master_inequality (2 - beta) p d delta n t rho tau defect W
    (by linarith [hb.2]) hp hd hdefect
    (by simpa only [hbeta] using hsecfinal)
  dsimp only at hmaster
  simp only [hc, hbeta] at hmaster
  have hspread : spread (binaryComplement (1 - beta) H) (binaryComplement_isHermitian _ H hH) =
      beta * (l + u) := by
    rw [rankOneComplement_spread H hH beta hb.1, spread_ordered K hK]
    dsimp [l, u]
    ring
  have hdeficit : (4 * n ^ 2 / (4 - beta) -
      spread (binaryComplement (1 - beta) H) (binaryComplement_isHermitian _ H hH) ^ 2) / beta =
        (4 - beta) * h ^ 2 + 4 * L := by
    rw [hspread]
    have hx := spectral_deficit_identity (2 - beta) n q t tau l u
      (by simpa only [hbeta] using hb.1.ne') (by rw [hc]; linarith [hb.2])
      (by simpa only [hbeta, q] using htrace) (by simpa only [hbeta, q] using hmoment)
    simp only [hbeta, hc] at hx
    calc
      _ = (4 - beta) * (q - n / (4 - beta)) ^ 2 +
          2 * (2 - beta) * t + 2 * beta * tau := hx
      _ = _ := by dsimp [h, L, n]; ring
  change (4 - beta) * (h - masterAlpha (2 - beta) (d / p) * delta) ^ 2 +
      4 / masterM (2 - beta) (d / p) * (masterB (2 - beta) p d delta rho tau + (2 - beta) * W) ≤
        (4 * n ^ 2 / (4 - beta) -
          spread (binaryComplement (1 - beta) H) (binaryComplement_isHermitian _ H hH) ^ 2) / beta
  rw [hdeficit]
  exact hmaster

lemma matrix_deficit_identity {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (beta : ℝ) (hb : 0 < beta) (hc : beta ≠ 4)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) :
    let q := orderedValue hH 0 + D.delta
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum
    (4 * (k + 2 : ℕ) ^ 2 / (4 - beta) -
      spread (binaryComplement (1 - beta) H) (binaryComplement_isHermitian _ H hH) ^ 2) / beta =
        (4 - beta) * (q - (k + 2 : ℕ) / (4 - beta)) ^ 2 +
          2 * (2 - beta) * (frobeniusSq H - q ^ 2) + 2 * beta * tau := by
  dsimp only
  let K := rankOneComplement H beta
  let hK := rankOneComplement_isHermitian H hH beta
  let q := orderedValue hH 0 + D.delta
  have htrace := complement_trace_identity H hH beta hb.ne' D
  have hmoment := complement_moment_identity H hH hbinary beta hb.ne' q
  have hbeta : 2 - (2 - beta) = beta := by ring
  have hfour : 2 + (2 - beta) = 4 - beta := by ring
  have hx := spectral_deficit_identity (2 - beta) (k + 2 : ℕ) q (frobeniusSq H - q ^ 2)
    (((paddedInterior hK).map (fun x => x ^ 2)).sum)
    (-orderedValue hK (Fin.last (k + 1))) (orderedValue hK 0)
    (by simpa only [hbeta] using hb.ne') (by rw [hfour]; exact sub_ne_zero.mpr (Ne.symm hc))
    (by simpa only [hbeta, q] using htrace) (by simpa only [hbeta] using hmoment)
  rw [rankOneComplement_spread H hH beta hb, spread_ordered K hK]
  simp only [hbeta, hfour] at hx
  convert hx using 1; ring

end NLA.SP08.Proof

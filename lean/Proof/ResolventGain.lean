/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ResolventBounds

/-! Rayleigh and squared-spread gains from a positive replacement resolvent (§6.7). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma rayleigh_resolvent_gain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (x e : Fin n → ℝ) (L c : ℝ) (hc : 0 ≤ c) (hx : 0 < x ⬝ᵥ x)
    (hxe : x ⬝ᵥ x ≤ x ⬝ᵥ e) (heq : A *ᵥ x = L • x + c • e) :
    L + c ≤ sSup (Set.range hA.eigenvalues) := by
  have hbound := quadratic_le_of_eigenvalues_le A hA (sSup (Set.range hA.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) x
  rw [heq, dotProduct_add, dotProduct_smul, dotProduct_smul] at hbound
  simp only [smul_eq_mul] at hbound
  have hcomp := mul_le_mul_of_nonneg_left hxe hc
  exact (mul_le_mul_iff_of_pos_right hx).mp (by nlinarith [hbound, hcomp])

lemma weighted_resolvent_rayleigh_gain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (w g : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, 0 < g i ∧ g i ≤ 1) (hpos : ∃ i, 0 < w i) (L c : ℝ) (hc : 0 ≤ c)
    (heq : A *ᵥ (fun i => Real.sqrt (w i) * g i) =
      L • (fun i => Real.sqrt (w i) * g i) + c • (fun i => Real.sqrt (w i))) :
    L + c ≤ sSup (Set.range hA.eigenvalues) := by
  apply rayleigh_resolvent_gain A hA _ _ L c hc _ _ heq
  · have hnorm : (fun i => Real.sqrt (w i) * g i) ⬝ᵥ
        (fun i => Real.sqrt (w i) * g i) = ∑ i, w i * g i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = Real.sqrt (w i) ^ 2 * g i ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hw i)]
    rw [hnorm]
    obtain ⟨j, hj⟩ := hpos
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos hj (sq_pos_of_pos (hg j).1)⟩
  · apply Finset.sum_le_sum
    intro i _
    have hsq : g i ^ 2 ≤ g i := by nlinarith [(hg i).1, (hg i).2]
    have hmul := mul_le_mul_of_nonneg_left hsq (hw i)
    have hroot := Real.sq_sqrt (hw i)
    calc
      _ = w i * g i ^ 2 := by nlinarith [hroot]
      _ ≤ w i * g i := hmul
      _ = _ := by nlinarith [hroot]

lemma replacement_spread_gain (beta L Lhat kappa : ℝ) (hb : 0 < beta) (hL : 0 < L)
    (hk : 0 ≤ kappa) (hgain : L + kappa / (beta * L) ≤ Lhat) :
    2 * (1 + 1 / L) * kappa ≤ beta * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := by
  have hc : 0 ≤ kappa / (beta * L) := div_nonneg hk (mul_pos hb hL).le
  have hlhat : 0 < Lhat := lt_of_lt_of_le hL (le_trans (by linarith) hgain)
  have hsq := mul_nonneg (sub_nonneg.mpr hgain)
    (show 0 ≤ Lhat + L + 2 by linarith)
  have hden : beta * L ≠ 0 := ne_of_gt (mul_pos hb hL)
  have hstep : 2 * (L + 1) * (kappa / (beta * L)) ≤
      (Lhat + 1) ^ 2 - (L + 1) ^ 2 := by nlinarith [hsq, sq_nonneg (Lhat - L)]
  have hs := mul_le_mul_of_nonneg_left hstep hb.le
  have hid : beta * (2 * (L + 1) * (kappa / (beta * L))) =
      2 * (1 + 1 / L) * kappa := by
    field_simp [hden, hL.ne', hb.ne']
  simpa only [hid] using hs

end NLA.SP08.Proof

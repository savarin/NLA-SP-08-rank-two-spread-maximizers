/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeightedReplacement
public import Proof.ReplacementScalars

/-! The positive-sum replacement in cell coordinates (§6.5): a clique of mass `p>1`, a clique of
mass `b<1` with the same resolvent cost `G`, and isolates of mass `s`. Its complement has bottom
eigenvalue exactly `-1`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma diagonal_three_quadratic (d v : Fin 3 → ℝ) :
    v ⬝ᵥ (diagonal d *ᵥ v) = d 0 * v 0 ^ 2 + d 1 * v 1 ^ 2 + d 2 * v 2 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  ring

/-- The top eigenvalue of `diag(0,b,0)` is below one when `b<1`. -/
lemma side_clique_top_lt_one (b : ℝ) (hb : b < 1) :
    orderedValue (isHermitian_diagonal_of_self_adjoint ![0, b, 0]
      (by simp [IsSelfAdjoint, star_trivial])) 0 < 1 := by
  set hR := isHermitian_diagonal_of_self_adjoint ![(0 : ℝ), b, 0]
    (by simp [IsSelfAdjoint, star_trivial])
  set v := orderedVector hR 0
  have hv : v ⬝ᵥ v = 1 := orderedVector_unit hR 0
  have hval : v ⬝ᵥ (diagonal ![0, b, 0] *ᵥ v) = orderedValue hR 0 := by
    rw [orderedVector_eigen hR 0, dotProduct_smul, smul_eq_mul, hv, mul_one]
  rw [diagonal_three_quadratic] at hval
  have hv3 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    rw [← hv]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero] at hval
  rw [← hval]
  by_cases hb0 : b ≤ 0
  · nlinarith [sq_nonneg (v 1)]
  · push Not at hb0
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The replacement: cells of masses `p`, `b`, `s` with clique array `diag(p,b,0)`, update vector
`sqrt(mass)`, `p^2/(p-1)=N+beta+G`, `b^2/(1-b)=G` and `s=N-p-b ≥ 0`. Then `-1` is the bottom
eigenvalue of `-(diag(p,b,0) - (1/beta) sqrt(mass) sqrt(mass)ᵀ)`. -/
lemma two_clique_replacement_bottom (N beta G p b s : ℝ) (hbeta : 0 < beta) (hp : 1 < p)
    (hb : 0 ≤ b ∧ b < 1) (hs : 0 ≤ s) (hpressure : p ^ 2 / (p - 1) = N + beta + G)
    (hG : b ^ 2 / (1 - b) = G) (hmass : s = N - p - b) :
    orderedValue (weightedComplement_isHermitian (diagonal ![p, b, 0])
      (isHermitian_diagonal_of_self_adjoint ![p, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
      beta ![Real.sqrt p, Real.sqrt b, Real.sqrt s]).neg (Fin.last 2) = -1 := by
  have hR := isHermitian_diagonal_of_self_adjoint ![(0 : ℝ), b, 0]
    (by simp [IsSelfAdjoint, star_trivial])
  have hsplit :
      diagonal ![p, b, 0] = diagonal ![0, b, 0] + p • vecMulVec ![1, 0, 0] ![1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal]
  have hp1 : 1 - p ≠ 0 := by intro h; linarith
  have hb1 : 1 - b ≠ 0 := by intro h; linarith [hb.2]
  have hp0 : 0 ≤ p := by linarith
  set v : Fin 3 → ℝ := ![Real.sqrt p / (1 - p), Real.sqrt b / (1 - b), Real.sqrt s]
  have heq : ∀ i, v i - (diagonal ![p, b, 0] *ᵥ v) i =
      ![Real.sqrt p, Real.sqrt b, Real.sqrt s] i := by
    intro i
    rw [Matrix.mulVec_diagonal]
    fin_cases i
    · simp only [v, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
    · simp [v]
      field_simp
    · simp [v]
  have hsum : ![Real.sqrt p, Real.sqrt b, Real.sqrt s] ⬝ᵥ v = -beta := by
    simp only [dotProduct, Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : Real.sqrt p * (Real.sqrt p / (1 - p)) = p / (1 - p) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt hp0]
    have h2 : Real.sqrt b * (Real.sqrt b / (1 - b)) = b / (1 - b) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt hb.1]
    rw [h1, h2, Real.mul_self_sqrt hs]
    have hbG : b / (1 - b) = b + G := by
      rw [← hG]
      field_simp
      ring
    have hkey := replacement_resolvent_mass N beta G b p hp hpressure
    rw [hbG, hmass]
    linarith
  exact weighted_replacement_bottom_of_update (diagonal ![p, b, 0]) (diagonal ![0, b, 0])
    (isHermitian_diagonal_of_self_adjoint ![p, b, 0] (by simp [IsSelfAdjoint, star_trivial])) hR
    ![1, 0, 0] p hp0 hsplit (side_clique_top_lt_one b hb.2) beta hbeta _ v heq hsum

/-- The replacement parameters from the sign data (§6.5). The positive side has mass `TP` and
`B_0>1` with `p_0=B_0/(B_0-1) ≤ TP`; the negative side has mass `TQ ≥ 0` and resolvent mass
`U ≥ TQ`; `B_0-U=beta`. With `N=TP+TQ` and `G=U-TQ`, the smaller pressure root `1<p≤2` and the
clique size `b` fit in `N`, and the two-clique replacement has bottom eigenvalue `-1`. -/
lemma replacement_parameters (TP TQ B0 U beta : ℝ) (hbeta : 0 < beta) (hB : 1 < B0)
    (hTP : B0 / (B0 - 1) ≤ TP) (hTQ : 0 ≤ TQ) (hU : TQ ≤ U) (hdiff : B0 - U = beta)
    (hcmp : TQ < 1 → U - TQ ≤ TQ ^ 2 / (1 - TQ)) :
    ∃ p b : ℝ, 1 < p ∧ p ≤ 2 ∧ p ≤ B0 / (B0 - 1) ∧ p ≤ TP ∧
      p ^ 2 / (p - 1) = (TP + TQ) + beta + (U - TQ) ∧
      0 ≤ b ∧ b < 1 ∧ b ≤ TQ ∧ b ^ 2 / (1 - b) = U - TQ ∧
      orderedValue (weightedComplement_isHermitian (diagonal ![p, b, 0])
        (isHermitian_diagonal_of_self_adjoint ![p, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
        beta ![Real.sqrt p, Real.sqrt b, Real.sqrt (TP + TQ - p - b)]).neg (Fin.last 2) = -1 := by
  have hsum : (TP + TQ) + beta + (U - TQ) = TP + B0 := by linarith
  obtain ⟨hcomparison, hfour⟩ := pressure_sum_lower TP B0 hB hTP
  obtain ⟨p, hp1, hp2, hpressure⟩ := comparison_clique_pressure_root (TP + B0) hfour
  have hB1 : 0 < B0 - 1 := sub_pos.mpr hB
  have hp0 : 1 < B0 / (B0 - 1) := (one_lt_div hB1).mpr (by linarith)
  have hpp0 := pressure_root_le_perron_comparison p (B0 / (B0 - 1)) (TP + B0) ⟨hp1, hp2⟩ hp0
    hpressure hcomparison
  obtain ⟨b, hb0, hb1, hbG⟩ := negative_clique_size_exists (U - TQ) (by linarith)
  have hbTQ := negative_mass_ge_clique_size b TQ (U - TQ) ⟨hb0, hb1⟩ hbG hTQ hcmp
  have hpTP : p ≤ TP := hpp0.trans hTP
  refine ⟨p, b, hp1, hp2, hpp0, hpTP, hsum ▸ hpressure, hb0, hb1, hbTQ, hbG, ?_⟩
  exact two_clique_replacement_bottom (TP + TQ) beta (U - TQ) p b (TP + TQ - p - b) hbeta hp1
    ⟨hb0, hb1⟩ (by linarith) (hsum ▸ hpressure) hbG rfl

end NLA.SP08.Proof

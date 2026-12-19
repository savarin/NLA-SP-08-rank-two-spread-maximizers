/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeightedReplacement
public import Proof.ResolventGain

/-! The Rayleigh gain of a clique-cell replacement at the original parameter `eta = 1/L` (§6.7).
For cells of masses `w` whose kernel is diagonal with weighted entries `d` (a clique cell of
mass `m` has `d = m`, an independent cell `d = 0`), the resolvent at `-eta` is explicit:
`g_i = L/(L+d_i)`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The resolvent vector `g_i = L/(L+d_i)` of a diagonal kernel solves the eigen-equation of
`J/beta - D` up to a multiple of `sqrt w`, so the top eigenvalue of the replacement is at least
`<1,g>/beta` as soon as that is at least `L` (§6.7). -/
lemma diagonal_resolvent_gain {n : ℕ} (d w : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (beta L : ℝ) (hL : 0 < L)
    (hG : L ≤ (∑ i, w i * (L / (L + d i))) / beta) :
    (∑ i, w i * (L / (L + d i))) / beta ≤
      sSup (Set.range (weightedComplement_isHermitian (diagonal d)
        (isHermitian_diagonal_of_self_adjoint d (by simp [IsSelfAdjoint, star_trivial])) beta
        (fun i => Real.sqrt (w i))).neg.eigenvalues) := by
  set G := ∑ i, w i * (L / (L + d i)) with hGdef
  set g : Fin n → ℝ := fun i => L / (L + d i) with hgdef
  have hLd : ∀ i, 0 < L + d i := fun i => by linarith [hd i]
  have hg : ∀ i, 0 < g i ∧ g i ≤ 1 := fun i =>
    ⟨div_pos hL (hLd i), (div_le_one (hLd i)).mpr (by linarith [hd i])⟩
  have hgi : ∀ i, (L + d i) * g i = L := fun i => by
    simp only [g]
    field_simp [(hLd i).ne']
  have huv : (fun i => Real.sqrt (w i)) ⬝ᵥ (fun i => Real.sqrt (w i) * g i) = G := by
    simp only [dotProduct, hGdef]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have heq : -weightedComplement (diagonal d) beta (fun i => Real.sqrt (w i)) *ᵥ
      (fun i => Real.sqrt (w i) * g i) =
      L • (fun i => Real.sqrt (w i) * g i) + (G / beta - L) • (fun i => Real.sqrt (w i)) := by
    funext i
    have hmul : (-weightedComplement (diagonal d) beta (fun i => Real.sqrt (w i)) *ᵥ
        (fun i => Real.sqrt (w i) * g i)) i =
        (1 / beta) * G * Real.sqrt (w i) - d i * (Real.sqrt (w i) * g i) := by
      rw [← huv, Matrix.neg_mulVec, weightedComplement, Matrix.sub_mulVec, Matrix.smul_mulVec,
        vecMulVec_mulVec]
      simp only [Pi.neg_apply, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
        op_smul_eq_mul]
      ring
    rw [hmul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-Real.sqrt (w i)) * hgi i
  have hc : 0 ≤ G / beta - L := by linarith
  have hgain := weighted_resolvent_rayleigh_gain _
    ((weightedComplement_isHermitian (diagonal d)
      (isHermitian_diagonal_of_self_adjoint d (by simp [IsSelfAdjoint, star_trivial])) beta
      (fun i => Real.sqrt (w i))).neg) w g hw hg hpos L (G / beta - L) hc heq
  linarith

/-- (D6.1) in spread form for a diagonal clique-cell replacement of total mass `N` (§6.7): if the
original graph has cost `K_H = L(N - beta L)` and the replacement's explicit cost
`K̂ = Σ w_i d_i L/(L+d_i)` is at most `K_H`, then with `kappa = K_H - K̂` the replacement's top
eigenvalue `L̂` satisfies `2(1+1/L) kappa ≤ beta((L̂+1)^2 - (L+1)^2)`. -/
lemma diagonal_replacement_spread_gain {n : ℕ} (d w : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (beta L N KH : ℝ) (hb : 0 < beta) (hL : 0 < L)
    (hN : ∑ i, w i = N) (hKH : KH = L * (N - beta * L))
    (hk : ∑ i, w i * d i * (L / (L + d i)) ≤ KH) :
    let Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal d)
      (isHermitian_diagonal_of_self_adjoint d (by simp [IsSelfAdjoint, star_trivial])) beta
      (fun i => Real.sqrt (w i))).neg.eigenvalues)
    let kappa := KH - ∑ i, w i * d i * (L / (L + d i))
    2 * (1 + 1 / L) * kappa ≤ beta * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := by
  intro Lhat kappa
  have hLd : ∀ i, 0 < L + d i := fun i => by linarith [hd i]
  have hG : ∑ i, w i * (L / (L + d i)) = N - (∑ i, w i * d i * (L / (L + d i))) / L := by
    rw [← hN, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hLd i).ne', hL.ne']
    ring
  have hk0 : 0 ≤ kappa := by simp only [kappa]; linarith
  have hGeq : (∑ i, w i * (L / (L + d i))) / beta = L + kappa / (beta * L) := by
    rw [hG]
    simp only [kappa]
    rw [hKH]
    field_simp
    ring_nf
  have hgain := diagonal_resolvent_gain d w hd hw hpos beta L hL
    (by rw [hGeq]; have := div_nonneg hk0 (mul_pos hb hL).le; linarith)
  rw [hGeq] at hgain
  exact replacement_spread_gain beta L Lhat kappa hb hL hk0 hgain

end NLA.SP08.Proof

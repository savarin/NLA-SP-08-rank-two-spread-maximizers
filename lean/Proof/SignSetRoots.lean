/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositiveStructure
public import Proof.ResolventBounds

/-! The negative sign set of the bottom vector has Perron root below one (§6.5). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A nonnegative vector with `u - Hu` strictly positive forces the Perron root of a symmetric
nonnegative `H` below one: pairing with the nonnegative top eigenvector `φ` gives
`(1-q)⟨φ,u⟩ = ⟨φ,u-Hu⟩ > 0`. -/
lemma perron_root_lt_one_of_resolvent {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hentries : ∀ i j, 0 ≤ H i j) (u r : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 < r i) (heq : ∀ i, u i - (H *ᵥ u) i = r i) :
    sSup (Set.range hH.eigenvalues) < 1 := by
  obtain ⟨φ, hφ, hnorm, heig⟩ := nonnegative_top_eigenvector hn H hH hentries
  set q := sSup (Set.range hH.eigenvalues)
  have hpair : φ ⬝ᵥ (H *ᵥ u) = q * (φ ⬝ᵥ u) := by
    rw [real_symmetric_dot H hH φ u, heig, smul_dotProduct, smul_eq_mul]
  have hdiff : φ ⬝ᵥ u - φ ⬝ᵥ (H *ᵥ u) = φ ⬝ᵥ r := by
    rw [← dotProduct_sub]
    exact congrArg (dotProduct φ) (funext heq)
  have hex : ∃ i, φ i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : φ ⬝ᵥ φ = 0 := by simp [dotProduct, h]
    rw [hz] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨i, hi⟩ := hex
  have hφi : 0 < φ i := lt_of_le_of_ne (hφ i) (Ne.symm hi)
  have hφr : 0 < φ ⬝ᵥ r := by
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ φ j * r j := fun j _ => mul_nonneg (hφ j) (hr j).le
    calc
      0 < φ i * r i := mul_pos hφi (hr i)
      _ ≤ ∑ j, φ j * r j := Finset.single_le_sum hterm (Finset.mem_univ i)
  have hφu : 0 ≤ φ ⬝ᵥ u := Finset.sum_nonneg (fun j _ => mul_nonneg (hφ j) (hu j))
  rw [hpair] at hdiff
  by_contra hq
  push Not at hq
  nlinarith

/-- The weighted form: positive weights `w`, a nonnegative symmetric kernel `D`, and a
nonnegative solution of `t - K_D t = 1` put the top eigenvalue of the cell array below one. -/
lemma weighted_root_lt_one_of_resolvent {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (heq : ∀ i, kernelAction w D t i = t i - 1) :
    sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) < 1 := by
  apply perron_root_lt_one_of_resolvent hn (weightedArray w D) (weightedArray_isHermitian w D hD)
    (fun i j => ?_) (fun i => Real.sqrt (w i) * t i) (fun i => Real.sqrt (w i))
    (fun i => mul_nonneg (Real.sqrt_nonneg _) (ht i)) (fun i => Real.sqrt_pos.mpr (hw i))
    (fun i => ?_)
  · rw [weightedArray_apply]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hentries i j)) (Real.sqrt_nonneg _)
  · rw [weightedArray_mulVec_kernel w (fun i => (hw i).le) D t i, heq i]
    ring

end NLA.SP08.Proof

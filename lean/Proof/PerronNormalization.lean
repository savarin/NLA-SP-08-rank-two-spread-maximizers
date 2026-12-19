/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PerronVector
public import Proof.PerronRemainder

/-! Construct the normalized Perron function used in the exact remainder (§6.4). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma kernelAction_smul {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (r : ℝ) : kernelAction w D (r • g) = r • kernelAction w D g := by
  funext i
  simp only [kernelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma normalize_kernel_eigenfunction {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hmean : 0 < weightedPair w 1 g) (heigen : kernelAction w D g = q • g) :
    ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      kernelAction w D f = q • f ∧ weightedPair w 1 f = q := by
  let M := weightedPair w 1 g
  let f := (q / M) • g
  have hM : 0 < M := hmean
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    have hbound : kernelAction w D g i ≤ M := by
      apply Finset.sum_le_sum
      intro j _
      have hterm := mul_le_mul_of_nonneg_right (hD i j).2 (hg j)
      simpa only [one_mul, mul_one, Pi.one_apply] using mul_le_mul_of_nonneg_left hterm (hw j)
    have hi := congrFun heigen i
    change kernelAction w D g i = q * g i at hi
    have hfi : f i = (q * g i) / M := by dsimp [f]; ring
    rw [hfi]
    exact ⟨div_nonneg (mul_nonneg hq (hg i)) hM.le,
      (div_le_one hM).mpr (by rw [← hi]; exact hbound)⟩
  · dsimp [f]
    rw [kernelAction_smul, heigen]
    module
  · dsimp [f]
    rw [weightedPair_smul_right]
    change q / M * M = q
    exact div_mul_cancel₀ q hM.ne'

lemma weighted_perron_normalization {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    let q := sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues)
    ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
      kernelAction w D f = q • f ∧ weightedPair w 1 f = q := by
  let hC := weightedArray_isHermitian w D hD
  let q := sSup (Set.range hC.eigenvalues)
  have hnonneg := weightedArray_nonneg w D (fun i j => (hentries i j).1)
  obtain ⟨v, hv, hvunit, heigen⟩ := nonnegative_top_eigenvector hn (weightedArray w D) hC hnonneg
  let g := fun i => v i / Real.sqrt (w i)
  have hg : ∀ i, 0 ≤ g i := fun i => div_nonneg (hv i) (Real.sqrt_nonneg _)
  have hvg : v = fun i => Real.sqrt (w i) * g i := by
    funext i
    dsimp [g]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hw i))]
  have hsumv := nonnegative_unit_sum_pos v hv hvunit
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hv j)).mp hsumv
  have hmean : 0 < weightedPair w 1 g := by
    simp only [weightedPair, Pi.one_apply, mul_one]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (hg j))
      ⟨i, Finset.mem_univ i, mul_pos (hw i) (div_pos hi (Real.sqrt_pos.mpr (hw i)))⟩
  have hq : 0 ≤ q := by
    have h := nonnegative_spectral_abs_le_top (weightedArray w D) hC hnonneg ⟨0, hn⟩
    exact le_trans (abs_nonneg _) h
  have hgeigen : kernelAction w D g = q • g := by
    funext j
    have hj := congrFun heigen j
    rw [hvg, weightedArray_mulVec_kernel w (fun i => (hw i).le) D g j] at hj
    change Real.sqrt (w j) * kernelAction w D g j = q * (Real.sqrt (w j) * g j) at hj
    change kernelAction w D g j = q * g j
    apply mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hw j)))
    nlinarith [hj]
  exact normalize_kernel_eigenfunction w (fun i => (hw i).le) D hentries q hq g hg hmean hgeigen

end NLA.SP08.Proof

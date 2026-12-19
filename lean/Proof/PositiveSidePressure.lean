/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositiveMaximizerSigns
public import Proof.CliquePressure

/-! The positive side of the scaled bottom vector (§6.5): with `B_0=<1,t>` and
`p_0=B_0/(B_0-1)`, both its mass `T_P` and its Perron root `q_P` are at least `p_0`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Pressure on a support: if `K g = g + 1` wherever `g > 0`, with `g ≥ 0`, positive weights and
kernel entries at most one, then `B=<1,g>_w > 1`, the support mass is at least `B/(B-1)`, and so
is the top eigenvalue of the cell array. -/
lemma support_pressure_bound {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hentries : ∀ i j, D i j ≤ 1)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (i0 : Fin n) (hi0 : 0 < g i0)
    (heq : ∀ i, 0 < g i → kernelAction w D g i = g i + 1) :
    1 < weightedPair w 1 g ∧
      weightedPair w 1 g / (weightedPair w 1 g - 1) ≤
        ∑ i ∈ Finset.univ.filter (fun i => 0 < g i), w i ∧
      weightedPair w 1 g / (weightedPair w 1 g - 1) ≤
        sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) := by
  set B := weightedPair w 1 g
  have hbound : ∀ i, kernelAction w D g i ≤ B := by
    intro i
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right (hentries i j) (hg j)
    simpa only [Pi.one_apply, one_mul, mul_one] using mul_le_mul_of_nonneg_left h (hw j).le
  have hcoord : ∀ i, 0 < g i → g i + 1 ≤ B := fun i hi => (heq i hi) ▸ hbound i
  have hB : 1 < B := by linarith [hcoord i0 hi0]
  have hB1 : 0 < B - 1 := sub_pos.mpr hB
  refine ⟨hB, ?_, ?_⟩
  · apply (div_le_iff₀ hB1).mpr
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · have h := mul_le_mul_of_nonneg_left (show g i ≤ B - 1 by linarith [hcoord i hi]) (hw i).le
      simpa only [Pi.one_apply, mul_one] using h
    · have hz : g i = 0 := le_antisymm (not_lt.mp hi) (hg i)
      simp [hz]
  · set p0 := B / (B - 1)
    let x := fun i => Real.sqrt (w i) * g i
    let hC := weightedArray_isHermitian w D hD
    have hp0 : p0 * (B - 1) = B := by
      simp only [p0]
      field_simp
    have hterm : ∀ i, p0 * (w i * g i ^ 2) ≤ w i * g i * kernelAction w D g i := by
      intro i
      by_cases hi : 0 < g i
      · rw [heq i hi]
        have hc := hcoord i hi
        have hpt : p0 * g i ≤ g i + 1 := by
          have hp0pos : 0 ≤ p0 := div_nonneg (by linarith) hB1.le
          nlinarith [mul_le_mul_of_nonneg_left (show g i ≤ B - 1 by linarith) hp0pos]
        nlinarith [mul_le_mul_of_nonneg_left hpt (mul_nonneg (hw i).le (hg i))]
      · have hz : g i = 0 := le_antisymm (not_lt.mp hi) (hg i)
        simp [hz]
    have hnorm : x ⬝ᵥ x = ∑ i, w i * g i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [x]
      nlinarith [Real.sq_sqrt (hw i).le]
    have hxpos : 0 < x ⬝ᵥ x := by
      rw [hnorm]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
        ⟨i0, Finset.mem_univ _, mul_pos (hw _) (sq_pos_of_pos hi0)⟩
    have hquad : x ⬝ᵥ (weightedArray w D *ᵥ x) = ∑ i, w i * g i * kernelAction w D g i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weightedArray_mulVec_kernel w (fun i => (hw i).le) D g i]
      dsimp [x]
      calc
        _ = Real.sqrt (w i) ^ 2 * g i * kernelAction w D g i := by ring
        _ = _ := by rw [Real.sq_sqrt (hw i).le]
    have hlower : p0 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weightedArray w D *ᵥ x) := by
      rw [hnorm, hquad, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hterm i)
    have hupper := quadratic_le_of_eigenvalues_le (weightedArray w D) hC
      (sSup (Set.range hC.eigenvalues))
      (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) x
    exact (mul_le_mul_iff_of_pos_right hxpos).mp (hlower.trans hupper)

/-- The positive-side mask: `H` restricted to the positive coordinates of `z`. -/
noncomputable def positiveMask {n : ℕ} (z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => if 0 < z i ∧ 0 < z j then H i j else 0

lemma positiveMask_isHermitian {n : ℕ} (z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) : (positiveMask z H).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  have hsym : H j i = H i j := by
    have h := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hH) i) j
    simpa only [Matrix.transpose_apply] using h
  simp only [Matrix.transpose_apply, positiveMask, hsym, and_comm]

/-- The positive side: with no edges between opposite signs and `K z = z + 1`, the positive
part `t=max(z,0)` has `B_0>1`, mass `T_P ≥ p_0` and Perron root `q_P ≥ p_0`. -/
lemma positive_side_pressure {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (hentries : ∀ i j, H i j ≤ 1) (r : ℝ) (hr : 0 < r) (z : Fin n → ℝ)
    (hcut : ∀ i j, z i * z j < 0 → H i j = 0) (i0 : Fin n) (hi0 : 0 < z i0)
    (heq : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1) :
    let t : Fin n → ℝ := fun i => if 0 < z i then z i else 0
    let B := weightedPair (fun _ => 1 / r) 1 t
    1 < B ∧ B / (B - 1) ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r ∧
      B / (B - 1) ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r)
        (positiveMask z H) (positiveMask_isHermitian z H hH)).eigenvalues) := by
  intro t B
  have ht : ∀ i, 0 ≤ t i := fun i => by simp only [t]; split_ifs with h <;> linarith
  have htpos : ∀ i, 0 < t i ↔ 0 < z i := by
    intro i
    simp only [t]
    split_ifs with h <;> simp [h]
  have hfilter : Finset.univ.filter (fun i => 0 < t i) =
      Finset.univ.filter (fun i => 0 < z i) := by
    ext i
    simp [htpos i]
  have hkernel : ∀ i, 0 < t i →
      kernelAction (fun _ => 1 / r) (positiveMask z H) t i = t i + 1 := by
    intro i hti
    have hzi : 0 < z i := (htpos i).mp hti
    have hfull := heq i
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        kernelAction (fun _ => 1 / r) (positiveMask z H) t i := by
      simp only [kernelAction, positiveMask, t]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 < z j
      · simp only [hzi, hj, and_self, ite_true]
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hneg
        · simp [h0]
        · have hzero := hcut i j (mul_neg_of_pos_of_neg hzi hneg)
          simp only [hzero, hzi, hj, and_false, ite_false]
          ring
    rw [← hsplit, hfull]
    simp only [t, hzi, ite_true]
  have hmask : ∀ i j, positiveMask z H i j ≤ 1 := by
    intro i j
    unfold positiveMask
    split_ifs
    · exact hentries i j
    · norm_num
  obtain ⟨h1, h2, h3⟩ := support_pressure_bound (fun _ => 1 / r) (fun _ => by positivity)
    (positiveMask z H) (positiveMask_isHermitian z H hH) hmask t ht i0
    ((htpos i0).mpr hi0) hkernel
  rw [hfilter] at h2
  exact ⟨h1, h2, h3⟩

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MixedSpectra
public import Proof.NegatedMoments

/-! The positive replacement resolvent produces the actual bottom eigenvalue (§6.5). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma ordered_eigenvalue_of_vector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (x : Fin n → ℝ) (hx : x ≠ 0) (r : ℝ)
    (heigen : A *ᵥ x = r • x) : ∃ i, orderedValue hA i = r := by
  have hex : ∃ i, orderedVector hA i ⬝ᵥ x ≠ 0 := by
    by_contra h
    push Not at h
    have he := orderedVector_expansion hA x
    have hz : familyCombination (orderedVector hA) (fun i => orderedVector hA i ⬝ᵥ x) = 0 := by
      simp only [familyCombination, h, zero_smul, Finset.sum_const_zero]
    exact hx (he.symm.trans hz)
  obtain ⟨i, hi⟩ := hex
  have hh := real_symmetric_dot A hA (orderedVector hA i) x
  rw [heigen, orderedVector_eigen, dotProduct_smul, smul_dotProduct] at hh
  simp only [smul_eq_mul] at hh
  exact ⟨i, (mul_right_cancel₀ hi hh).symm⟩

lemma bottom_eq_of_witness {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (x : Fin (k + 2) → ℝ) (hx : x ≠ 0) (r : ℝ)
    (heigen : A *ᵥ x = r • x) (hpenult : r < orderedValue hA ⟨k, by omega⟩) :
    orderedValue hA (Fin.last (k + 1)) = r := by
  obtain ⟨i, hi⟩ := ordered_eigenvalue_of_vector A hA x hx r heigen
  by_cases hilast : i = Fin.last (k + 1)
  · simpa only [hilast] using hi
  · have hile : i ≤ (⟨k, by omega⟩ : Fin (k + 2)) := by
      have hival : i.val ≠ k + 1 := by
        intro he
        exact hilast (Fin.ext he)
      change i.val ≤ k
      omega
    have ho := orderedValue_antitone hA hile
    rw [hi] at ho
    linarith

lemma replacement_resolvent_witness {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (hb : beta ≠ 0) (v : Fin n → ℝ)
    (heq : ∀ i, v i - (H *ᵥ v) i = 1) (hsum : ∑ i, v i = -beta) :
    v ≠ 0 ∧ (-rankOneComplement H beta) *ᵥ v = (-1 : ℝ) • v := by
  have hv : v ≠ 0 := by
    intro hz
    rw [hz] at hsum
    simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
    exact hb (by linarith)
  refine ⟨hv, ?_⟩
  funext i
  change (∑ j, (-(H i j - (1 / beta) * (1 * 1))) * v j) = -1 * v i
  have hentry (j : Fin n) : (-(H i j - (1 / beta) * (1 * 1))) * v j =
      (1 / beta) * v j - H i j * v j := by ring
  simp_rw [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (1 / beta) * (∑ j, v j) - (H *ᵥ v) i = -1 * v i
  rw [hsum]
  have hinv : (1 / beta) * (-beta) = -1 := by field_simp
  rw [hinv]
  linarith [heq i]

lemma positive_replacement_bottom {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (hb : 0 < beta) (v : Fin (k + 2) → ℝ)
    (heq : ∀ i, v i - (H *ᵥ v) i = 1) (hsum : ∑ i, v i = -beta)
    (hpenult : -1 < orderedValue hH.neg ⟨k, by omega⟩) :
    orderedValue (rankOneComplement_isHermitian H hH beta).neg (Fin.last (k + 1)) = -1 := by
  let T := -rankOneComplement H beta
  let hT := (rankOneComplement_isHermitian H hH beta).neg
  obtain ⟨hv, heig⟩ := replacement_resolvent_witness H beta hb.ne' v heq hsum
  have hmono := orderedValue_mono_of_quadratic_le (-H) T hH.neg hT (fun x => ?_) ⟨k, by omega⟩
  · exact bottom_eq_of_witness T hT v hv (-1) heig (hpenult.trans_le hmono)
  · rw [negative_quadratic, negative_complement_quadratic]
    have hcoeff : 0 ≤ 1 / beta := div_nonneg (by norm_num) hb.le
    nlinarith [mul_nonneg hcoeff (sq_nonneg (∑ i, x i))]

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CompressionMoments

/-! Negation reverses spectral extrema and preserves the middle squared moment. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma negative_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (-A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
  rw [Matrix.neg_mulVec]
  change x ⬝ᵥ (-(A *ᵥ x)) = _
  exact dotProduct_neg _ _

lemma ordered_neg_extremes {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hA : A.IsHermitian) :
    orderedValue hA.neg 0 = -orderedValue hA (Fin.last k) ∧
      orderedValue hA.neg (Fin.last k) = -orderedValue hA 0 := by
  let x := orderedVector hA (Fin.last k)
  let y := orderedVector hA 0
  have hx := orderedVector_unit hA (Fin.last k)
  have hy := orderedVector_unit hA 0
  have hxq : x ⬝ᵥ (-A *ᵥ x) = -orderedValue hA (Fin.last k) := by
    rw [negative_quadratic, orderedVector_eigen, dotProduct_smul, hx]
    simp only [smul_eq_mul, mul_one]
  have hyq : y ⬝ᵥ (-A *ᵥ y) = -orderedValue hA 0 := by
    rw [negative_quadratic, orderedVector_eigen, dotProduct_smul, hy]
    simp only [smul_eq_mul, mul_one]
  have hb (v : Fin (k + 1) → ℝ) :
      (-orderedValue hA 0) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (-A *ᵥ v) ∧
        v ⬝ᵥ (-A *ᵥ v) ≤ (-orderedValue hA (Fin.last k)) * (v ⬝ᵥ v) := by
    have hu := quadratic_le_of_eigenvalues_le A hA (sSup (Set.range hA.eigenvalues))
      (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
    have hl := le_quadratic_of_le_eigenvalues A hA (sInf (Set.range hA.eigenvalues))
      (fun i => csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) v
    rw [(ordered_extrema A hA).1] at hu
    rw [(ordered_extrema A hA).2] at hl
    rw [negative_quadratic]
    constructor <;> linarith
  have he := extrema_of_unit_quadratic_bounds (-A) hA.neg
    (-orderedValue hA 0) (-orderedValue hA (Fin.last k)) x y hx hy hxq hyq hb
  rw [(ordered_extrema (-A) hA.neg).1] at he
  rw [(ordered_extrema (-A) hA.neg).2] at he
  exact he

lemma frobeniusSq_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusSq (-A) = frobeniusSq A := by
  simp only [frobeniusSq, Matrix.neg_apply, neg_sq]

lemma paddedInterior_neg_sq {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) :
    ((paddedInterior hA.neg).map (fun x => x ^ 2)).sum =
      ((paddedInterior hA).map (fun x => x ^ 2)).sum := by
  rw [paddedInterior_sq (-A) hA.neg, paddedInterior_sq A hA, frobeniusSq_neg,
    (ordered_neg_extremes A hA).1, (ordered_neg_extremes A hA).2]
  ring

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrobeniusBounds

/-! The two positive directions in the symmetric-interval three-vertex obstruction. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A vector supported on three specified coordinates. -/
def tripleVector {n : ℕ} (i j k : Fin n) (r s t : ℝ) : Fin n → ℝ :=
  r • Pi.single i 1 + s • Pi.single j 1 + t • Pi.single k 1

lemma tripleVector_dot {n : ℕ} (i j k : Fin n) (r s t : ℝ) (g : Fin n → ℝ) :
    tripleVector i j k r s t ⬝ᵥ g = r * g i + s * g j + t * g k := by
  simp [tripleVector, add_dotProduct, smul_dotProduct, single_dotProduct]

lemma tripleVector_norm {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (r s t : ℝ) : tripleVector i j k r s t ⬝ᵥ tripleVector i j k r s t = r ^ 2 + s ^ 2 + t ^ 2 := by
  rw [tripleVector_dot]
  simp [tripleVector, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  ring

lemma tripleVector_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin n) (r s t : ℝ) :
    tripleVector i j k r s t ⬝ᵥ (A *ᵥ tripleVector i j k r s t) =
      r ^ 2 * A i i + s ^ 2 * A j j + t ^ 2 * A k k + r * s * (A i j + A j i) +
        r * t * (A i k + A k i) + s * t * (A j k + A k j) := by
  simp only [tripleVector, mulVec_add, mulVec_smul, mulVec_single_one, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, single_dotProduct, smul_eq_mul,
    Matrix.col_apply, one_mul]
  ring

lemma obstruction_test_vector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : A i i = 1) (hj : A j j = 1) (heij : A i j = 1) (heik : A i k = 1)
    (hejk : A j k = -1) (hk : A k k = 1 ∨ A k k = -1) (g : Fin n → ℝ) :
    ∃ v : Fin n → ℝ, 0 < v ⬝ᵥ v ∧ v ⬝ᵥ g = 0 ∧ v ⬝ᵥ v ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hsym (p q : Fin n) : A q p = A p q := by
    have h := congrFun (congrFun hA.eq p) q
    simpa [Matrix.conjTranspose_apply] using h
  have hquad (u v : ℝ) :
      tripleVector i j k (u + v) (u - v) v ⬝ᵥ tripleVector i j k (u + v) (u - v) v ≤
        tripleVector i j k (u + v) (u - v) v ⬝ᵥ
          (A *ᵥ tripleVector i j k (u + v) (u - v) v) := by
    rw [tripleVector_norm i j k hij hik hjk, tripleVector_quadratic,
      hsym i j, hsym i k, hsym j k, hi, hj, heij, heik, hejk]
    rcases hk with hk | hk <;> rw [hk] <;> nlinarith [sq_nonneg u, sq_nonneg v]
  by_cases hsum : g i + g j = 0
  · refine ⟨tripleVector i j k 1 1 0, ?_, ?_, ?_⟩
    · rw [tripleVector_norm i j k hij hik hjk]
      norm_num
    · rw [tripleVector_dot]
      linarith
    · simpa only [add_zero, sub_zero] using hquad 1 0
  · let u := -(g i - g j + g k)
    let v := g i + g j
    refine ⟨tripleVector i j k (u + v) (u - v) v, ?_, ?_, hquad u v⟩
    · rw [tripleVector_norm i j k hij hik hjk]
      have hv : 0 < v ^ 2 := sq_pos_of_ne_zero hsum
      nlinarith [sq_nonneg u]
    · rw [tripleVector_dot]
      dsimp [u, v]
      ring

lemma obstruction_spread_loss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (p : ExtremePair A hA) (hbottom : sInf (Set.range hA.eigenvalues) ≤ 0)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : A i i = 1) (hj : A j j = 1) (heij : A i j = 1) (heik : A i k = 1)
    (hejk : A j k = -1) (hk : A k k = 1 ∨ A k k = -1) :
    spread A hA ^ 2 ≤ 2 * (frobeniusSq A - 1) := by
  obtain ⟨v, hv, horth, hquad⟩ :=
    obstruction_test_vector A hA i j k hij hik hjk hi hj heij heik hejk hk p.x
  exact spread_sq_le_twice_frobenius_loss A hA p 1
    (spectralRemainder_loss_ge_one A hA p hbottom v hv horth hquad)

end NLA.SP08.Proof

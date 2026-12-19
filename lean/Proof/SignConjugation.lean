/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CutStructure
public import Proof.FrobeniusBounds

/-! Sign conjugation and global negation of symmetric-interval maximizers. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A diagonal sign conjugation followed by an optional global sign. -/
def signConjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => s * d i * d j * A i j

lemma signConjugate_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (s : ℝ) (d : Fin n → ℝ) : (signConjugate A s d).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  have hsym : A j i = A i j := by
    have h := congrFun (congrFun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  change s * d j * d i * A j i = s * d i * d j * A i j
  rw [hsym]
  ring

lemma signConjugate_in_interval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hbox : EntriesInInterval (-1) A) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (d : Fin n → ℝ) (hd : ∀ i, d i = 1 ∨ d i = -1) :
    EntriesInInterval (-1) (signConjugate A s d) := by
  intro i j
  have h := hbox i j
  rcases hs with hs | hs <;> rcases hd i with hi | hi <;> rcases hd j with hj | hj <;>
    simp only [signConjugate, hs, hi, hj, one_mul, neg_mul, mul_one, neg_neg] <;>
    constructor <;> linarith

lemma rayleighScore_swap {n : ℕ} (x y : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    linearScore (rayleighCoefficient y x) A = -linearScore (rayleighCoefficient x y) A := by
  rw [rayleighScore_eq, rayleighScore_eq]
  ring

lemma signConjugate_maximizer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hbox : EntriesInInterval (-1) A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (d : Fin n → ℝ) (hd : ∀ i, d i = 1 ∨ d i = -1) :
    let C := signConjugate A s d
    ∃ hC : C.IsHermitian, EntriesInInterval (-1) C ∧ spread C hC = spread A hA ∧
      ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        EntriesInInterval (-1) B → spread B hB ≤ spread C hC := by
  let C := signConjugate A s d
  have hC := signConjugate_isHermitian A hA s d
  have hCbox := signConjugate_in_interval A hbox s hs d hd
  have hform : C = s • switchMatrix (-1) d A := by
    apply Matrix.ext
    intro i j
    change s * d i * d j * A i j = s * ((1 + (-1 : ℝ)) / 2 +
      d i * d j * (A i j - (1 + (-1 : ℝ)) / 2))
    ring
  have hscore : linearScore (rayleighCoefficient (signVector d p.x) (signVector d p.y)) C =
      s * spread A hA := by
    rw [hform, linearScore_smul, switch_score_identity (-1) d hd A p.x p.y]
    norm_num only [add_neg_cancel, zero_div, zero_mul, add_zero]
    rw [p.score_eq_spread]
  have hx : signVector d p.x ⬝ᵥ signVector d p.x = 1 :=
    (signVector_dot_self d p.x hd).trans p.x_unit
  have hy : signVector d p.y ⬝ᵥ signVector d p.y = 1 :=
    (signVector_dot_self d p.y hd).trans p.y_unit
  have hge : spread A hA ≤ spread C hC := by
    rcases hs with hs | hs
    · have h := rayleigh_difference_le_spread C hC _ _ hx hy
      rw [← rayleighScore_eq, hscore, hs, one_mul] at h
      exact h
    · have h := rayleigh_difference_le_spread C hC _ _ hy hx
      rw [← rayleighScore_eq, rayleighScore_swap, hscore, hs, neg_one_mul, neg_neg] at h
      exact h
  have heq : spread C hC = spread A hA := le_antisymm (hmax C hC hCbox) hge
  refine ⟨hC, hCbox, heq, ?_⟩
  intro B hB hBbox
  rw [heq]
  exact hmax B hB hBbox

lemma symmetric_maximizer_benchmark {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B → spread B hB ≤ spread A hA) :
    2 * (n : ℝ) ^ 2 - 1 ≤ spread A hA ^ 2 := by
  have h := maximizer_spread_sq_ge_exact hn (-1) (by norm_num) A hA hmax
  norm_num [maxSpreadSq] at h
  have hd0 := integerDistance_nonneg ((n : ℝ) / 2)
  have hd := integerDistance_le_half ((n : ℝ) / 2)
  nlinarith

end NLA.SP08.Proof

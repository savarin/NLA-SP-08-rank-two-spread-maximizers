/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositiveSignEquations
public import Proof.NoTies
public import Proof.NegativeClasses

/-! The sign equations at an actual maximizer with a positive top vector (§6.5): no deficit
edge joins opposite signs, a positive sum excludes zero coordinates, and the negative side of the
scaled bottom vector has Perron root below one. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Opposite signs of the bottom vector are joined by the upper entry `1`, so no deficit edge. -/
lemma positive_maximizer_cut {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (i j : Fin n) (hij : p.y i * p.y j < 0) :
    endpointDeficit a A i j = 0 := by
  have hE : 0 < rayleighCoefficient p.x p.y i j := by
    change 0 < p.x i * p.x j - p.y i * p.y j
    nlinarith [mul_pos (hx i) (hx j)]
  exact endpointDeficit_of_high ((maximizer_endpoint_signs a ha A hA hbox hmax p i j).2 hE)

/-- A zero coordinate of the bottom vector sees only upper entries, so its eigenvector equation
reads `Σ y = 0`; a nonzero sum therefore excludes zero coordinates. -/
lemma positive_maximizer_no_zero_coordinate {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (hY : ∑ j, p.y j ≠ 0) (i : Fin n) :
    p.y i ≠ 0 := by
  intro hi
  have hrow : ∀ j, A i j = 1 := by
    intro j
    apply (maximizer_endpoint_signs a ha A hA hbox hmax p i j).2
    change 0 < p.x i * p.x j - p.y i * p.y j
    rw [hi, zero_mul, sub_zero]
    exact mul_pos (hx i) (hx j)
  have heig := congrFun p.bottom_eigen i
  simp only [Matrix.mulVec, dotProduct, hrow, one_mul, Pi.smul_apply, smul_eq_mul, hi,
    mul_zero] at heig
  exact hY heig

/-- The negative side at a maximizer: with `x > 0`, bottom eigenvalue `-beta r < 0` and a
positive bottom sum, the scaled bottom vector `z` solves `K z = z + 1` for cell masses `1/r`
and the negative side of `z` has Perron root below one. -/
lemma positive_maximizer_negative_root {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let H := endpointDeficit a A
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    (∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1) ∧
      ∑ i, (1 / r) * z i = 1 - a ∧ (∀ i, z i ≠ 0) ∧
      sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
        (negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA))).eigenvalues) < 1 := by
  intro H r z
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hlam : sInf (Set.range hA.eigenvalues) = -(1 - a) * r := by
    simp only [r]
    field_simp
  have heig : ∀ i, (∑ j, p.y j) - (1 - a) * (H *ᵥ p.y) i = -(1 - a) * r * p.y i := by
    intro i
    have hrowA : (A *ᵥ p.y) i = (∑ j, p.y j) - (1 - a) * (H *ᵥ p.y) i := by
      have h := binaryComplement_mulVec a H p.y i
      rwa [binaryComplement_endpointDeficit a ha A] at h
    have h := congrFun p.bottom_eigen i
    rw [hrowA] at h
    simp only [Pi.smul_apply, smul_eq_mul, hlam] at h
    exact h
  obtain ⟨hz, hsum⟩ := positive_sum_scaled_equation H (1 - a) r hb hr p.y hY heig
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hentries : ∀ i j, 0 ≤ H i j := fun i j =>
    div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hnz : ∀ i, z i ≠ 0 := by
    intro i
    simp only [z]
    exact mul_ne_zero hc.ne' (positive_maximizer_no_zero_coordinate a ha A hA hbox hmax p hx
      hY.ne' i)
  exact ⟨hz, hsum, hnz, negative_side_root_lt_one hn H (endpointDeficit_isHermitian a A hA)
    hentries r hr z hcut hz⟩

end NLA.SP08.Proof

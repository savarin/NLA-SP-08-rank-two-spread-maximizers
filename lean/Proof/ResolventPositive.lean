/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ResolventBounds

/-! Positivity of the resolvent below the Perron pole, by the negative-part test (§6.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma one_sub_posDef_of_spectral_upper {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (u : ℝ) (hu : u < 1) (hupper : ∀ i, hD.eigenvalues i ≤ u) :
    (1 - D).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_one.sub hD, ?_⟩
  intro x hx
  have hbound := quadratic_le_of_eigenvalues_le D hD u hupper x
  have hnorm : 0 < x ⬝ᵥ x := by
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    have hne : x ⬝ᵥ x ≠ 0 := by
      intro hz
      exact hx (dotProduct_self_eq_zero.mp hz)
    exact lt_of_le_of_ne' hn hne
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hp := mul_pos (sub_pos.mpr hu) hnorm
  nlinarith

lemma positive_definite_resolvent_nonneg {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hpos : (1 - D).PosDef)
    (e g : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) (heq : (1 - D) *ᵥ g = e) :
    ∀ i, 0 ≤ g i ∧ e i ≤ g i := by
  let neg : Fin n → ℝ := fun i => max (-g i) 0
  let pos : Fin n → ℝ := fun i => max (g i) 0
  have hneg : ∀ i, 0 ≤ neg i := fun i => le_max_right _ _
  have hpos' : ∀ i, 0 ≤ pos i := fun i => le_max_right _ _
  have hsplit : g = pos - neg := by
    funext i
    by_cases hi : 0 ≤ g i
    · simp only [pos, neg, Pi.sub_apply, max_eq_left hi,
        max_eq_right (neg_nonpos.mpr hi), sub_zero]
    · have hi' : g i ≤ 0 := le_of_not_ge hi
      simp only [pos, neg, Pi.sub_apply, max_eq_right hi',
        max_eq_left (neg_nonneg.mpr hi'), zero_sub, neg_neg]
  have hperp : neg ⬝ᵥ pos = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : 0 ≤ g i
    · simp [neg, neg_nonpos.mpr hi]
    · simp [pos, le_of_not_ge hi]
  have hcross : neg ⬝ᵥ ((1 - D) *ᵥ pos) ≤ 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hperp]
    have hn : 0 ≤ neg ⬝ᵥ (D *ᵥ pos) := by
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (hneg i)
      change 0 ≤ ∑ j, D i j * pos j
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hD i j) (hpos' j)
    linarith
  have hright : 0 ≤ neg ⬝ᵥ e :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hneg i) (he i))
  have hg : ∀ i, 0 ≤ g i := by
    intro i
    by_contra hi
    have hgi : g i < 0 := lt_of_not_ge hi
    have hn0 : neg ≠ 0 := by
      intro hn
      have hc := congrFun hn i
      have hstrict : 0 < neg i := lt_of_lt_of_le (neg_pos.mpr hgi) (le_max_left _ _)
      change neg i = 0 at hc
      linarith
    have hstrict : 0 < neg ⬝ᵥ ((1 - D) *ᵥ neg) := by
      simpa only [star_trivial] using hpos.dotProduct_mulVec_pos hn0
    have hid : neg ⬝ᵥ e = neg ⬝ᵥ ((1 - D) *ᵥ pos) - neg ⬝ᵥ ((1 - D) *ᵥ neg) := by
      rw [← heq, hsplit, Matrix.mulVec_sub, dotProduct_sub]
    linarith
  intro i
  refine ⟨hg i, ?_⟩
  have hn : 0 ≤ (D *ᵥ g) i := by
    change 0 ≤ ∑ j, D i j * g j
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hD i j) (hg j)
  have hi := congrFun heq i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hi
  change g i - (D *ᵥ g) i = e i at hi
  linarith

lemma positive_definite_resolvent_exists {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hpos : (1 - D).PosDef)
    (e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∃! g : Fin n → ℝ, (1 - D) *ᵥ g = e ∧ ∀ i, 0 ≤ g i ∧ e i ≤ g i := by
  have hunit := hpos.isUnit
  obtain ⟨g, hg⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) e
  refine ⟨g, ⟨hg, positive_definite_resolvent_nonneg D hD hpos e g he hg⟩, ?_⟩
  intro f hf
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  exact hf.1.trans hg.symm

lemma spectral_resolvent_exists {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (hnonneg : ∀ i j, 0 ≤ D i j)
    (u : ℝ) (hu : u < 1) (hupper : ∀ i, hD.eigenvalues i ≤ u)
    (e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∃! g : Fin n → ℝ, (1 - D) *ᵥ g = e ∧ ∀ i, 0 ≤ g i ∧ e i ≤ g i := by
  exact positive_definite_resolvent_exists D hnonneg
    (one_sub_posDef_of_spectral_upper D hD u hu hupper) e he

end NLA.SP08.Proof

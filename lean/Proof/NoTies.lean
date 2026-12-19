/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.EntryPerturbation
public import Proof.ComparisonAllowance

/-! The full-box endpoint sign rule and the no-tie argument, expanded review §1.2. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma other_interval_point (a b : ℝ) (ha : a < 1) :
    ∃ c : ℝ, (a ≤ c ∧ c ≤ 1) ∧ c ≠ b := by
  by_cases hb : b = 1
  · refine ⟨a, ⟨le_rfl, ha.le⟩, ?_⟩
    rw [hb]
    exact ne_of_lt ha
  · exact ⟨1, ⟨ha.le, le_rfl⟩, Ne.symm hb⟩

lemma maximizer_entry_variation {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (i j : Fin n) (b : ℝ) (hb : a ≤ b ∧ b ≤ 1) :
    (if i = j then 1 else 2) * rayleighCoefficient p.x p.y i j * (b - A i j) ≤ 0 := by
  let C := A + entryBump i j (b - A i j)
  have hC : C.IsHermitian := hA.add (entryBump_isHermitian i j _)
  have hCbox : EntriesInInterval a C := entryBump_in_interval a A hA hbox i j b hb
  have hle := (rayleigh_difference_le_spread C hC p.x p.y p.x_unit p.y_unit).trans
    (hmax C hC hCbox)
  rw [← rayleighScore_eq, show C = A + entryBump i j (b - A i j) from rfl,
    linearScore_add, p.score_eq_spread, rayleighScore_entryBump] at hle
  linarith

lemma maximizer_endpoint_signs {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (i j : Fin n) :
    (rayleighCoefficient p.x p.y i j < 0 → A i j = a) ∧
      (0 < rayleighCoefficient p.x p.y i j → A i j = 1) := by
  have hm : (0 : ℝ) < (if i = j then 1 else 2) := by split_ifs <;> norm_num
  constructor
  · intro hE
    by_contra hne
    have hlt : a < A i j := lt_of_le_of_ne (hbox i j).1 (Ne.symm hne)
    have hp : 0 < (if i = j then 1 else 2) * rayleighCoefficient p.x p.y i j *
        (a - A i j) := by
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm hE) (sub_neg.mpr hlt)
    have hle := maximizer_entry_variation a A hA hbox hmax p i j a ⟨le_rfl, ha.le⟩
    linarith
  · intro hE
    by_contra hne
    have hlt : A i j < 1 := lt_of_le_of_ne (hbox i j).2 hne
    have hp : 0 < (if i = j then 1 else 2) * rayleighCoefficient p.x p.y i j *
        (1 - A i j) := mul_pos (mul_pos hm hE) (sub_pos.mpr hlt)
    have hle := maximizer_entry_variation a A hA hbox hmax p i j 1 ⟨ha.le, le_rfl⟩
    linarith

lemma tied_coordinates_zero {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (i j : Fin n) (hzero : rayleighCoefficient p.x p.y i j = 0) :
    p.x i = 0 ∧ p.y i = 0 ∧ p.x j = 0 ∧ p.y j = 0 := by
  obtain ⟨b, hb, hne⟩ := other_interval_point a (A i j) ha
  let t := b - A i j
  have ht : t ≠ 0 := sub_ne_zero.mpr hne
  let C := A + entryBump i j t
  have hC : C.IsHermitian := hA.add (entryBump_isHermitian i j t)
  have hCbox : EntriesInInterval a C := entryBump_in_interval a A hA hbox i j b hb
  have hscore : linearScore (rayleighCoefficient p.x p.y) C = spread A hA := by
    rw [show C = A + entryBump i j t from rfl, linearScore_add,
      rayleighScore_entryBump, hzero, mul_zero, zero_mul, add_zero, p.score_eq_spread]
  have hquad : p.x ⬝ᵥ (C *ᵥ p.x) - p.y ⬝ᵥ (C *ᵥ p.y) = spread A hA := by
    rw [← rayleighScore_eq]
    exact hscore
  have hs : spread C hC = spread A hA := by
    apply le_antisymm (hmax C hC hCbox)
    rw [← hquad]
    exact rayleigh_difference_le_spread C hC p.x p.y p.x_unit p.y_unit
  have hquadC : p.x ⬝ᵥ (C *ᵥ p.x) - p.y ⬝ᵥ (C *ᵥ p.y) = spread C hC :=
    hquad.trans hs.symm
  obtain ⟨hCx, hCy⟩ := rayleigh_equality_eigenvectors C hC p.x p.y p.x_unit p.y_unit hquadC
  let r := sSup (Set.range hC.eigenvalues) - sSup (Set.range hA.eigenvalues)
  have hr : sInf (Set.range hC.eigenvalues) - sInf (Set.range hA.eigenvalues) = r := by
    dsimp [spread] at hs
    dsimp [r]
    linarith
  have hdiff : C - A = entryBump i j t := by dsimp [C]; abel
  have hDx : entryBump i j t *ᵥ p.x = r • p.x := by
    rw [← hdiff, sub_mulVec, hCx, p.top_eigen, ← sub_smul]
  have hDy : entryBump i j t *ᵥ p.y = r • p.y := by
    rw [← hdiff, sub_mulVec, hCy, p.bottom_eigen, ← sub_smul, hr]
  have hr0 := entryBump_common_eigenvalue_zero i j t r ht p.x p.y p.x_unit p.y_unit
    p.perpendicular hDx hDy
  rw [hr0, zero_smul] at hDx hDy
  have hx := entryBump_kernel_coordinates i j t ht p.x hDx
  have hy := entryBump_kernel_coordinates i j t ht p.y hDy
  exact ⟨hx.1, hy.1, hx.2, hy.2⟩

lemma maximizer_has_no_ties {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) : ∀ i j, rayleighCoefficient p.x p.y i j ≠ 0 := by
  intro i j hzero
  obtain ⟨hxi, hyi, _, _⟩ := tied_coordinates_zero a ha A hA hbox hmax p i j hzero
  have hx0 : p.x = 0 := by
    funext q
    have hrow : rayleighCoefficient p.x p.y i q = 0 := by
      simp [rayleighCoefficient, hxi, hyi]
    exact (tied_coordinates_zero a ha A hA hbox hmax p i q hrow).2.2.1
  have hu := p.x_unit
  rw [hx0, zero_dotProduct] at hu
  norm_num at hu

lemma maximizer_entries_endpoints {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    ∀ i j, A i j = a ∨ A i j = 1 := by
  have hpos : 0 < spread A hA := by
    have h := maximizer_spread_gt_order hn a ha A hA hmax
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  obtain ⟨p⟩ := extremePair_exists (by omega : 0 < n) A hA hpos
  intro i j
  have hne := maximizer_has_no_ties a ha.2 A hA hbox hmax p i j
  obtain ⟨hneg, hpos⟩ := maximizer_endpoint_signs a ha.2 A hA hbox hmax p i j
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hneg h)
  · exact Or.inr (hpos h)

end NLA.SP08.Proof

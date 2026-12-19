/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RayleighBounds

/-! The finite endpoint reduction and existence argument in review §1.2. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A finite symmetric Boolean choice of interval endpoints, with loops included. -/
abbrev SymmetricMask (n : ℕ) :=
  {W : Matrix (Fin n) (Fin n) Bool // Wᵀ = W}

/-- Decode a symmetric Boolean mask into a symmetric endpoint matrix. -/
def endpointMatrix {n : ℕ} (a : ℝ) (W : SymmetricMask n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if W.val i j then a else 1

lemma endpoint_isHermitian {n : ℕ} (a : ℝ) (W : SymmetricMask n) :
    (endpointMatrix a W).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  have h := congrFun (congrFun W.property i) j
  change (if W.val j i then a else 1) = (if W.val i j then a else 1)
  rw [show W.val j i = W.val i j from h]

lemma endpoint_entries {n : ℕ} (a : ℝ) (W : SymmetricMask n) :
    ∀ i j, endpointMatrix a W i j = a ∨ endpointMatrix a W i j = 1 := by
  intro i j
  simp only [endpointMatrix]
  split_ifs <;> simp

lemma endpoint_in_interval {n : ℕ} (a : ℝ) (ha : a ≤ 1) (W : SymmetricMask n) :
    EntriesInInterval a (endpointMatrix a W) := by
  intro i j
  rcases endpoint_entries a W i j with h | h
  · rw [h]
    exact ⟨le_rfl, ha⟩
  · rw [h]
    exact ⟨ha, le_rfl⟩

/-- The coefficient matrix of the difference of two real Rayleigh numerators. -/
def rayleighCoefficient {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * x j - y i * y j

/-- Entrywise linear functional; symmetric off-diagonal entries are counted twice. -/
def linearScore {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, E i j * A i j

lemma rayleighScore_eq {n : ℕ} (x y : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    linearScore (rayleighCoefficient x y) A =
      x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y) := by
  calc
    _ = ∑ i, ∑ j, (x i * (A i j * x j) - y i * (A i j * y j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [rayleighCoefficient]
      ring
    _ = _ := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_sub_distrib]

lemma endpoint_rounding_dominates {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : EntriesInInterval a A) (x y : Fin n → ℝ) :
    ∃ W : SymmetricMask n, linearScore (rayleighCoefficient x y) A ≤
      linearScore (rayleighCoefficient x y) (endpointMatrix a W) := by
  classical
  let W : SymmetricMask n := ⟨(fun i j => decide (rayleighCoefficient x y i j < 0)), by
    apply Matrix.ext
    intro i j
    change decide (rayleighCoefficient x y j i < 0) = decide (rayleighCoefficient x y i j < 0)
    simp [rayleighCoefficient, mul_comm]⟩
  refine ⟨W, Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))⟩
  by_cases h : rayleighCoefficient x y i j < 0
  · simpa [endpointMatrix, W, h] using mul_le_mul_of_nonpos_left (hA i j).1 h.le
  · simpa [endpointMatrix, W, h] using mul_le_mul_of_nonneg_left (hA i j).2 (le_of_not_gt h)

lemma endpoint_dominates {n : ℕ} (hn : 0 < n) (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hbox : EntriesInInterval a A) :
    ∃ W : SymmetricMask n,
      spread A hA ≤ spread (endpointMatrix a W) (endpoint_isHermitian a W) := by
  obtain ⟨x, y, hx, hy, hs⟩ := exists_extreme_unit_vectors hn A hA
  obtain ⟨W, hW⟩ := endpoint_rounding_dominates a A hbox x y
  refine ⟨W, ?_⟩
  calc
    spread A hA = linearScore (rayleighCoefficient x y) A :=
      hs.trans (rayleighScore_eq x y A).symm
    _ ≤ linearScore (rayleighCoefficient x y) (endpointMatrix a W) := hW
    _ = _ := rayleighScore_eq x y (endpointMatrix a W)
    _ ≤ _ := rayleigh_difference_le_spread _ (endpoint_isHermitian a W) x y hx hy

lemma endpoint_maximizer_exists (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≤ 1) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B ∧ (∀ i j, B i j = a ∨ B i j = 1) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
        EntriesInInterval a A → spread A hA ≤ spread B hB := by
  classical
  let f : SymmetricMask n → ℝ := fun W =>
    spread (endpointMatrix a W) (endpoint_isHermitian a W)
  let W0 : SymmetricMask n := ⟨fun _ _ => false, rfl⟩
  have hne : (Set.range f).Nonempty := ⟨f W0, ⟨W0, rfl⟩⟩
  obtain ⟨W, hW⟩ := hne.csSup_mem (Set.finite_range f)
  refine ⟨endpointMatrix a W, endpoint_isHermitian a W, endpoint_in_interval a ha W,
    endpoint_entries a W, ?_⟩
  intro A hA hbox
  obtain ⟨V, hV⟩ := endpoint_dominates hn a A hA hbox
  apply hV.trans
  change f V ≤ f W
  rw [hW]
  exact le_csSup (Set.finite_range f).bddAbove ⟨V, rfl⟩

end NLA.SP08.Proof

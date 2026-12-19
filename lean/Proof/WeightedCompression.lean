/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrobeniusBounds
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Repeated cells and square-root weighted symmetric arrays, including empty cells. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

/-- The symmetric array in orthonormal group-indicator coordinates. -/
noncomputable def weightedArray {k : ℕ} (w : Fin k → ℝ)
    (T : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal (fun i => Real.sqrt (w i)) * T * diagonal (fun i => Real.sqrt (w i))

lemma weightedArray_apply {k : ℕ} (w : Fin k → ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : weightedArray w T i j = Real.sqrt (w i) * T i j * Real.sqrt (w j) := by
  simp [weightedArray, Matrix.diagonal_mul, Matrix.mul_diagonal]

lemma weightedArray_isHermitian {k : ℕ} (w : Fin k → ℝ)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : T.IsHermitian) : (weightedArray w T).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  have hsym : T j i = T i j := by
    have h := congrFun (congrFun hT.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  change weightedArray w T j i = weightedArray w T i j
  rw [weightedArray_apply, weightedArray_apply, hsym]
  ring

lemma weightedArray_trace {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Matrix (Fin k) (Fin k) ℝ) : (weightedArray w T).trace = ∑ i, w i * T i i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, weightedArray_apply]
  calc
    Real.sqrt (w i) * T i i * Real.sqrt (w i) = Real.sqrt (w i) ^ 2 * T i i := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i)]

lemma weightedArray_frobenius {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusSq (weightedArray w T) = ∑ i, ∑ j, w i * w j * T i j ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [weightedArray_apply]
  simp only [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
  ring

lemma weightedArray_det {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Matrix (Fin k) (Fin k) ℝ) : (weightedArray w T).det = (∏ i, w i) * T.det := by
  simp only [weightedArray, Matrix.det_mul, Matrix.det_diagonal]
  calc
    _ = (∏ i, Real.sqrt (w i)) ^ 2 * T.det := by ring
    _ = _ := by
      rw [← Finset.prod_pow]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact Real.sq_sqrt (hw i)

lemma weightedArray_charpoly {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    (weightedArray w T).charpoly = (T * diagonal w).charpoly := by
  let D := diagonal (fun i => Real.sqrt (w i))
  have hDD : D * D = diagonal w := by
    rw [show D = diagonal (fun i => Real.sqrt (w i)) from rfl, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hw i)
  change ((D * T) * D).charpoly = _
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm D (T * D), Matrix.mul_assoc, hDD]

/-- Cardinality of a cell; zero cells are retained. -/
def cellSize {n k : ℕ} (cell : Fin n → Fin k) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun i => cell i = j)).card

/-- Integer cell cardinality viewed as a real group mass. -/
def cellMass {n k : ℕ} (cell : Fin n → Fin k) (j : Fin k) : ℝ := cellSize cell j

/-- Unnormalized group indicators. -/
def membershipMatrix {n k : ℕ} (cell : Fin n → Fin k) : Matrix (Fin n) (Fin k) ℝ :=
  fun i j => if cell i = j then 1 else 0

/-- Replace every cell of an array by its constant entry. -/
def repeatedArray {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ := T.submatrix cell cell

lemma cellMass_nonneg {n k : ℕ} (cell : Fin n → Fin k) (j : Fin k) : 0 ≤ cellMass cell j := by
  dsimp [cellMass]
  positivity

lemma membership_gram {n k : ℕ} (cell : Fin n → Fin k) :
    (membershipMatrix cell)ᵀ * membershipMatrix cell = diagonal (cellMass cell) := by
  classical
  apply Matrix.ext
  intro i j
  change (∑ p : Fin n, membershipMatrix cell p i * membershipMatrix cell p j) = _
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    have hentry (p : Fin n) : membershipMatrix cell p i * membershipMatrix cell p i =
        if cell p = i then 1 else 0 := by
      by_cases h : cell p = i <;> simp [membershipMatrix, h]
    simp_rw [hentry]
    simp [cellMass, cellSize]
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hi : cell p = i
    · simp [membershipMatrix, hi, hij]
    · simp [membershipMatrix, hi]

lemma membership_mul {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    (membershipMatrix cell * T) i j = T (cell i) j := by
  change (∑ p : Fin k, (if cell i = p then (1 : ℝ) else 0) * T p j) = _
  simp [ite_mul]

lemma repeatedArray_factor {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    repeatedArray cell T = membershipMatrix cell * T * (membershipMatrix cell)ᵀ := by
  apply Matrix.ext
  intro i j
  change T (cell i) (cell j) =
    ∑ p : Fin k, (membershipMatrix cell * T) i p * membershipMatrix cell j p
  simp [membership_mul, membershipMatrix, mul_ite]

lemma repeatedArray_isHermitian {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : T.IsHermitian) : (repeatedArray cell T).IsHermitian := by
  exact hT.submatrix cell

lemma repeated_weighted_charpoly {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    X ^ k * (repeatedArray cell T).charpoly =
      X ^ n * (weightedArray (cellMass cell) T).charpoly := by
  have h := Matrix.charpoly_mul_comm' (membershipMatrix cell) (T * (membershipMatrix cell)ᵀ)
  simp only [Fintype.card_fin] at h
  rw [← Matrix.mul_assoc, ← repeatedArray_factor, Matrix.mul_assoc, membership_gram,
    ← weightedArray_charpoly (cellMass cell) (cellMass_nonneg cell) T] at h
  exact h

lemma repeated_weighted_charpoly_of_le {n k : ℕ} (hkn : k ≤ n) (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    (repeatedArray cell T).charpoly = X ^ (n - k) * (weightedArray (cellMass cell) T).charpoly := by
  have h := Matrix.charpoly_mul_comm_of_le (membershipMatrix cell)
    (T * (membershipMatrix cell)ᵀ) (by simpa using hkn)
  rw [← Matrix.mul_assoc, ← repeatedArray_factor, Matrix.mul_assoc, membership_gram,
    ← weightedArray_charpoly (cellMass cell) (cellMass_nonneg cell) T] at h
  simpa using h

lemma repeated_weighted_nonzero_spectrum {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) (r : ℝ) (hr : r ≠ 0) :
    r ∈ spectrum ℝ (repeatedArray cell T) ↔ r ∈ spectrum ℝ (weightedArray (cellMass cell) T) := by
  have h := congrArg (Polynomial.eval r) (repeated_weighted_charpoly cell T)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly]
  change (repeatedArray cell T).charpoly.eval r = 0 ↔
    (weightedArray (cellMass cell) T).charpoly.eval r = 0
  constructor
  · intro hz
    have hzero : r ^ n * (weightedArray (cellMass cell) T).charpoly.eval r = 0 := by
      rw [← h, hz, mul_zero]
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hr)
  · intro hz
    have hzero : r ^ k * (repeatedArray cell T).charpoly.eval r = 0 := by rw [h, hz, mul_zero]
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hr)

lemma repeatedArray_rank_le {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) : (repeatedArray cell T).rank ≤ k := by
  rw [repeatedArray_factor]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))

lemma sum_by_cells {n k : ℕ} (cell : Fin n → Fin k) (f : Fin k → ℝ) :
    (∑ i, f (cell i)) = ∑ j, cellMass cell j * f j := by
  classical
  calc
    (∑ i, f (cell i)) = ∑ i, ∑ j : Fin k, if cell i = j then f j else 0 := by simp
    _ = ∑ j : Fin k, ∑ i : Fin n, if cell i = j then f j else 0 := Finset.sum_comm
    _ = _ := by simp [Finset.sum_ite, cellMass, cellSize, nsmul_eq_mul]

lemma cellMass_sum {n k : ℕ} (cell : Fin n → Fin k) : ∑ j, cellMass cell j = n := by
  have h := sum_by_cells cell (fun _ => 1)
  simpa using h.symm

lemma repeated_weighted_trace {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    (repeatedArray cell T).trace = (weightedArray (cellMass cell) T).trace := by
  rw [weightedArray_trace (cellMass cell) (cellMass_nonneg cell)]
  change (∑ i : Fin n, T (cell i) (cell i)) = _
  exact sum_by_cells cell (fun j => T j j)

lemma repeated_weighted_frobenius {n k : ℕ} (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusSq (repeatedArray cell T) = frobeniusSq (weightedArray (cellMass cell) T) := by
  rw [weightedArray_frobenius (cellMass cell) (cellMass_nonneg cell)]
  change (∑ i : Fin n, ∑ j : Fin n, T (cell i) (cell j) ^ 2) = _
  rw [sum_by_cells cell (fun p => ∑ j : Fin n, T p (cell j) ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_by_cells cell (fun j => T i j ^ 2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma repeated_weighted_spread {n k : ℕ} (hk : 0 < k) (cell : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : T.IsHermitian)
    (hl : sInf (Set.range (weightedArray_isHermitian (cellMass cell) T hT).eigenvalues) < 0)
    (hu : 0 < sSup (Set.range (weightedArray_isHermitian (cellMass cell) T hT).eigenvalues)) :
    spread (repeatedArray cell T) (repeatedArray_isHermitian cell T hT) =
      spread (weightedArray (cellMass cell) T)
        (weightedArray_isHermitian (cellMass cell) T hT) := by
  let hA := repeatedArray_isHermitian cell T hT
  let hC := weightedArray_isHermitian (cellMass cell) T hT
  have hne : (Set.range hC.eigenvalues).Nonempty :=
    ⟨_, ⟨⟨0, hk⟩, rfl⟩⟩
  have hmeml := hne.csInf_mem (Set.finite_range hC.eigenvalues)
  have hmemu := hne.csSup_mem (Set.finite_range hC.eigenvalues)
  have htransport (r : ℝ) (hr : r ≠ 0) :
      r ∈ Set.range hA.eigenvalues ↔ r ∈ Set.range hC.eigenvalues := by
    rw [← hA.spectrum_real_eq_range_eigenvalues, ← hC.spectrum_real_eq_range_eigenvalues]
    exact repeated_weighted_nonzero_spectrum cell T r hr
  apply spread_eq_sub_of_bounds _ hA (sInf (Set.range hC.eigenvalues))
    (sSup (Set.range hC.eigenvalues))
  · exact (htransport _ (ne_of_lt hl)).mpr hmeml
  · exact (htransport _ (ne_of_gt hu)).mpr hmemu
  · intro i
    by_cases hi : hA.eigenvalues i = 0
    · rw [hi]
      exact ⟨hl.le, hu.le⟩
    · have hm := (htransport _ hi).mp (Set.mem_range_self i)
      exact ⟨csInf_le (Set.finite_range _).bddBelow hm, le_csSup (Set.finite_range _).bddAbove hm⟩

lemma weightedArray_quadratic {k : ℕ} (w : Fin k → ℝ)
    (T : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ (weightedArray w T *ᵥ v) =
      (fun i => Real.sqrt (w i) * v i) ⬝ᵥ (T *ᵥ (fun i => Real.sqrt (w i) * v i)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, weightedArray_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end NLA.SP08.Proof

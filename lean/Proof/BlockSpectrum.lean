/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NearestInteger
public import Proof.SpectralSupport
public import Mathlib.Order.Interval.Finset.Fin

/-! The explicit two-block candidate from §1.1 of the expanded review. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma block_isHermitian (n : ℕ) (a : ℝ) (k : ℕ) :
    (blockMatrix n a k).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp [blockMatrix, and_comm]

lemma block_entries_endpoints (n : ℕ) (a : ℝ) (k : ℕ) :
    ∀ i j, blockMatrix n a k i j = a ∨ blockMatrix n a k i j = 1 := by
  intro i j
  simp only [blockMatrix]
  split_ifs <;> simp

lemma block_entries_interval (n : ℕ) (a : ℝ) (ha : a ≤ 1) (k : ℕ) :
    EntriesInInterval a (blockMatrix n a k) := by
  intro i j
  rcases block_entries_endpoints n a k i j with h | h
  · rw [h]
    exact ⟨le_rfl, ha⟩
  · rw [h]
    exact ⟨ha, le_rfl⟩

lemma block_rank_le_two (n : ℕ) (a : ℝ) (k : ℕ) :
    (blockMatrix n a k).rank ≤ 2 := by
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    fun i t => if t = 0 then 1 else if i.val < k then a - 1 else 0
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    fun t j => if t = 0 then 1 else if j.val < k then 1 else 0
  have hfactor : blockMatrix n a k = U * V := by
    apply Matrix.ext
    intro i j
    change (if i.val < k ∧ j.val < k then a else 1) =
      ∑ t : Fin 2, U i t * V t j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp [Fin.sum_univ_two, U, V, hi, hj]
  rw [hfactor]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

lemma block_rank_two (n : ℕ) (a : ℝ) (ha : a < 1) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) : (blockMatrix n a k).rank = 2 := by
  apply le_antisymm (block_rank_le_two n a k)
  let r : Fin 2 → Fin n := ![⟨0, by omega⟩, ⟨k, hkn⟩]
  have hminor : (blockMatrix n a k).submatrix r r = !![a, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix, blockMatrix, r, show 0 < k by omega]
  have hdet : (Matrix.det (!![a, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 := by
    simp only [Matrix.det_fin_two_of, mul_one]
    linarith
  have hrank : (Matrix.rank (!![a, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle := Matrix.rank_submatrix_le (blockMatrix n a k) r r
  rwa [hminor, hrank] at hle

lemma block_polynomial_identity (n : ℕ) (a : ℝ) (ha : -1 ≤ a) (k : ℕ) :
    (n : ℝ) ^ 2 + 2 * (1 - a) * n * k - (1 - a) * (3 + a) * (k : ℝ) ^ 2 =
      4 * (n : ℝ) ^ 2 / (3 + a) -
        (1 - a) * (3 + a) * ((n : ℝ) / (3 + a) - (k : ℝ)) ^ 2 := by
  have hc : 3 + a ≠ 0 := by linarith
  field_simp [hc]
  ring

lemma nearest_block_polynomial (n : ℕ) (a : ℝ) (ha : -1 ≤ a) (k : ℕ)
    (hk : IsNearestInteger ((n : ℝ) / (3 + a)) k) :
    (n : ℝ) ^ 2 + 2 * (1 - a) * n * k - (1 - a) * (3 + a) * (k : ℝ) ^ 2 =
      maxSpreadSq n a := by
  rw [block_polynomial_identity n a ha k, maxSpreadSq, nearest_distance_sq hk]

/-- A vector constant on the block and its complement. -/
def blockVector (n k : ℕ) (x y : ℝ) : Fin n → ℝ :=
  fun i => if i.val < k then x else y

lemma sum_blockVector (n k : ℕ) (hkn : k < n) (x y : ℝ) :
    ∑ i : Fin n, blockVector n k x y i =
      (k : ℝ) * x + ((n : ℝ) - k) * y := by
  classical
  have hc : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
    have heq : Finset.univ.filter (fun i : Fin n => i.val < k) =
        Finset.Iio (⟨k, hkn⟩ : Fin n) := by
      ext i
      simp [Fin.lt_def]
    rw [heq, Fin.card_Iio]
  have hc' : (Finset.univ.filter (fun i : Fin n => ¬i.val < k)).card = n - k := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => i.val < k)
    simp only [hc, Finset.card_univ, Fintype.card_fin] at h
    omega
  simp only [blockVector, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hc, hc',
    Nat.cast_sub hkn.le]

lemma block_mulVec (n k : ℕ) (hkn : k < n) (a x y : ℝ) (i : Fin n) :
    (blockMatrix n a k *ᵥ blockVector n k x y) i =
      if i.val < k then a * k * x + ((n : ℝ) - k) * y
      else (k : ℝ) * x + ((n : ℝ) - k) * y := by
  have hrow : (fun j => blockMatrix n a k i j * blockVector n k x y j) =
      blockVector n k (if i.val < k then a * x else x) y := by
    funext j
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp [blockMatrix, blockVector, hi, hj]
  change (∑ j, blockMatrix n a k i j * blockVector n k x y j) = _
  rw [Finset.sum_congr rfl (fun j _ => congrFun hrow j), sum_blockVector n k hkn]
  split_ifs <;> ring

/-- Trace of the nonzero two-dimensional block compression. -/
def blockTrace (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  (n : ℝ) - (1 - a) * k

/-- Discriminant of the compression; its determinant is negative for proper nonempty blocks. -/
def blockDiscriminant (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  blockTrace n a k ^ 2 + 4 * (1 - a) * k * ((n : ℝ) - k)

/-- The negative root of the block compression. -/
noncomputable def blockLowerRoot (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  (blockTrace n a k - Real.sqrt (blockDiscriminant n a k)) / 2

/-- The positive root of the block compression. -/
noncomputable def blockUpperRoot (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  (blockTrace n a k + Real.sqrt (blockDiscriminant n a k)) / 2

lemma block_discriminant_gt_trace_sq (n : ℕ) (a : ℝ) (ha : a < 1)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    blockTrace n a k ^ 2 < blockDiscriminant n a k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hp : 0 < 4 * (1 - a) * (k : ℝ) * ((n : ℝ) - k) := by positivity
  dsimp [blockDiscriminant]
  linarith

lemma block_discriminant_pos (n : ℕ) (a : ℝ) (ha : a < 1)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : 0 < blockDiscriminant n a k := by
  exact lt_of_le_of_lt (sq_nonneg _) (block_discriminant_gt_trace_sq n a ha k hk hkn)

lemma block_root_signs (n : ℕ) (a : ℝ) (ha : a < 1)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    blockLowerRoot n a k < 0 ∧ 0 < blockUpperRoot n a k := by
  have hD := block_discriminant_pos n a ha k hk hkn
  have hs := Real.sq_sqrt hD.le
  have ht := block_discriminant_gt_trace_sq n a ha k hk hkn
  have habs : |blockTrace n a k| < Real.sqrt (blockDiscriminant n a k) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    simpa only [sq_abs, hs] using ht
  have hb := abs_lt.mp habs
  dsimp [blockLowerRoot, blockUpperRoot]
  constructor <;> linarith [hb.1, hb.2]

lemma block_root_equations (n : ℕ) (a : ℝ) (ha : a < 1)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (blockLowerRoot n a k ^ 2 - blockTrace n a k * blockLowerRoot n a k -
      (1 - a) * k * ((n : ℝ) - k) = 0) ∧
    (blockUpperRoot n a k ^ 2 - blockTrace n a k * blockUpperRoot n a k -
      (1 - a) * k * ((n : ℝ) - k) = 0) := by
  have hs := Real.sq_sqrt (block_discriminant_pos n a ha k hk hkn).le
  dsimp [blockLowerRoot, blockUpperRoot, blockDiscriminant]
  dsimp [blockDiscriminant] at hs
  constructor <;> nlinarith [hs]

lemma block_root_mem_eigenvalues (n : ℕ) (a : ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (r : ℝ) (hr : r ^ 2 - blockTrace n a k * r - (1 - a) * k * ((n : ℝ) - k) = 0) :
    r ∈ Set.range (block_isHermitian n a k).eigenvalues := by
  let v := blockVector n k (r - ((n : ℝ) - k)) (k : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have hval := congrFun h (⟨k, hkn⟩ : Fin n)
    simp [v, blockVector] at hval
    omega
  have hAv : blockMatrix n a k *ᵥ v = r • v := by
    funext i
    rw [show v = blockVector n k (r - ((n : ℝ) - k)) (k : ℝ) from rfl,
      block_mulVec n k hkn]
    simp only [Pi.smul_apply, smul_eq_mul, blockVector]
    dsimp [blockTrace] at hr
    split_ifs <;> nlinarith [hr]
  rw [← (block_isHermitian n a k).spectrum_real_eq_range_eigenvalues,
    ← Matrix.spectrum_toLin']
  apply Module.End.hasEigenvalue_iff_mem_spectrum.mp
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hAv), hv⟩

lemma block_spread (n : ℕ) (a : ℝ) (ha : a < 1) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    spread (blockMatrix n a k) (block_isHermitian n a k) =
      Real.sqrt (blockDiscriminant n a k) := by
  obtain ⟨hl, hu⟩ := block_root_signs n a ha k hk hkn
  obtain ⟨hel, heu⟩ := block_root_equations n a ha k hk hkn
  have hspread := rank_two_spread (blockMatrix n a k) (block_isHermitian n a k)
    (block_rank_two n a ha k hk hkn) (blockLowerRoot n a k) (blockUpperRoot n a k)
    hl hu (block_root_mem_eigenvalues n a k hk hkn _ hel)
    (block_root_mem_eigenvalues n a k hk hkn _ heu)
  rw [hspread]
  dsimp [blockUpperRoot, blockLowerRoot]
  ring

lemma block_spread_sq (n : ℕ) (a : ℝ) (ha : a < 1) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    spread (blockMatrix n a k) (block_isHermitian n a k) ^ 2 =
      (n : ℝ) ^ 2 + 2 * (1 - a) * n * k - (1 - a) * (3 + a) * (k : ℝ) ^ 2 := by
  rw [block_spread n a ha k hk hkn,
    Real.sq_sqrt (block_discriminant_pos n a ha k hk hkn).le]
  dsimp [blockDiscriminant, blockTrace]
  ring

lemma block_rank_and_spread_sq (n : ℕ) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (blockMatrix n a k).rank = 2 ∧
      spread (blockMatrix n a k) (block_isHermitian n a k) ^ 2 =
        4 * (n : ℝ) ^ 2 / (3 + a) - (1 - a) * (3 + a) *
          ((n : ℝ) / (3 + a) - (k : ℝ)) ^ 2 := by
  constructor
  · exact block_rank_two n a ha.2 k hk hkn
  · rw [block_spread_sq n a ha.2 k hk hkn, block_polynomial_identity n a ha.1 k]

lemma nearest_block_attains_maximum (n : ℕ) (hn : 2 ≤ n) (a : ℝ)
    (ha : -1 ≤ a ∧ a < 1) (k : ℕ) (hk : IsNearestInteger ((n : ℝ) / (3 + a)) k) :
    ∃ hB : (blockMatrix n a k).IsHermitian,
      1 ≤ k ∧ k < n ∧ EntriesInInterval a (blockMatrix n a k) ∧
      (blockMatrix n a k).rank = 2 ∧ spread (blockMatrix n a k) hB ^ 2 = maxSpreadSq n a := by
  obtain ⟨hk1, hkn⟩ := nearest_block_size_bounds n hn a ha k hk
  refine ⟨block_isHermitian n a k, hk1, hkn, block_entries_interval n a ha.2.le k,
    block_rank_two n a ha.2 k hk1 hkn, ?_⟩
  rw [block_spread_sq n a ha.2 k hk1 hkn, nearest_block_polynomial n a ha.1 k hk]

end NLA.SP08.Proof

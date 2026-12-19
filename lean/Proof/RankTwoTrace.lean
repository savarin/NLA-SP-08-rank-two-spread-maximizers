/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrobeniusBounds

/-! Rank-two trace and integer rounding for symmetric sign matrices. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma sign_rows_rank_le_two {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsign : ∀ i, A i i = -1 ∨ A i i = 1)
    (hrows : ∀ i j, A i i = A j j → ∀ k, A j k = A i i * A i j * A i k) : A.rank ≤ 2 := by
  classical
  let rp : Fin n := if h : ∃ i, A i i = 1 then Classical.choose h else ⟨0, hn⟩
  let rm : Fin n := if h : ∃ i, A i i = -1 then Classical.choose h else ⟨0, hn⟩
  have hp (h : ∃ i, A i i = 1) : A rp rp = 1 := by
    dsimp [rp]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have hm (h : ∃ i, A i i = -1) : A rm rm = -1 := by
    dsimp [rm]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let U : Matrix (Fin n) (Fin 2) ℝ := fun i t =>
    if t = 0 then (if A i i = 1 then A rp i else 0)
    else (if A i i = 1 then 0 else -A rm i)
  let V : Matrix (Fin 2) (Fin n) ℝ := fun t j => if t = 0 then A rp j else A rm j
  have hfactor : A = U * V := by
    apply Matrix.ext
    intro i j
    change A i j = ∑ t : Fin 2, U i t * V t j
    rw [Fin.sum_univ_two]
    by_cases hi : A i i = 1
    · have hrp := hp ⟨i, hi⟩
      have hr := hrows rp i (by rw [hrp, hi]) j
      simpa [U, V, hi, hrp] using hr
    · have hi' : A i i = -1 := (hsign i).resolve_right hi
      have hrm := hm ⟨i, hi'⟩
      have hr := hrows rm i (by rw [hrm, hi']) j
      simpa [U, V, hi, hrm] using hr
  rw [hfactor]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

lemma trace_eq_extrema_of_rank_le_two {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hrank : A.rank ≤ 2)
    (hl : sInf (Set.range hA.eigenvalues) < 0) (hu : 0 < sSup (Set.range hA.eigenvalues)) :
    A.trace = sSup (Set.range hA.eigenvalues) + sInf (Set.range hA.eigenvalues) := by
  classical
  have hne : (Set.range hA.eigenvalues).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := hne.csSup_mem (Set.finite_range hA.eigenvalues)
  obtain ⟨j, hj⟩ := hne.csInf_mem (Set.finite_range hA.eigenvalues)
  have hij : i ≠ j := by intro h; subst j; linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun k => hA.eigenvalues k ≠ 0)
  have hcard : S.card ≤ 2 := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hrank
    exact hrank
  have hsubset : ({i, j} : Finset (Fin n)) ⊆ S := by
    intro k hk
    have hk' : k = i ∨ k = j := by simpa using hk
    rcases hk' with rfl | rfl
    · simp [S, hi, ne_of_gt hu]
    · simp [S, hj, ne_of_lt hl]
  have heq : ({i, j} : Finset (Fin n)) = S :=
    Finset.eq_of_subset_of_card_le hsubset (by simpa [hij] using hcard)
  have hsum : (∑ k ∈ S, hA.eigenvalues k) = ∑ k, hA.eigenvalues k := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    simpa [S] using hk
  have ht : A.trace = ∑ k, hA.eigenvalues k := by simpa using hA.trace_eq_sum_eigenvalues
  rw [ht, ← hsum, ← heq, Finset.sum_pair hij, hi, hj]

lemma spread_sq_le_trace_loss {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (p : ExtremePair A hA)
    (hrank : A.rank ≤ 2) (hl : sInf (Set.range hA.eigenvalues) < 0)
    (hu : 0 < sSup (Set.range hA.eigenvalues)) :
    spread A hA ^ 2 ≤ 2 * frobeniusSq A - A.trace ^ 2 := by
  have hrem := frobeniusSq_nonneg (spectralRemainder A hA p)
  rw [spectralRemainder_frobenius] at hrem
  rw [trace_eq_extrema_of_rank_le_two hn A hA hrank hl hu]
  dsimp [spread]
  nlinarith

lemma sign_trace_formula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsign : ∀ i, A i i = -1 ∨ A i i = 1) :
    ∃ k : ℕ, A.trace = (n : ℝ) - 2 * k := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => A i i = -1)
  refine ⟨S.card, ?_⟩
  have hentry (i : Fin n) : A i i = 1 - 2 * (if A i i = -1 then (1 : ℝ) else 0) := by
    rcases hsign i with h | h <;> norm_num [h]
  have hsum : (∑ i : Fin n, if A i i = -1 then (1 : ℝ) else 0) = (S.card : ℝ) := by simp [S]
  change (∑ i, A i i) = _
  calc
    (∑ i, A i i) = ∑ i, (1 - 2 * (if A i i = -1 then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl (fun i _ => hentry i)
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum]
      simp

lemma sign_trace_rounding_loss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsign : ∀ i, A i i = -1 ∨ A i i = 1) :
    4 * integerDistance ((n : ℝ) / 2) ^ 2 ≤ A.trace ^ 2 := by
  obtain ⟨k, hk⟩ := sign_trace_formula A hsign
  have hd := integerDistance_le ((n : ℝ) / 2) (k : ℤ)
  have heq : |(n : ℝ) / 2 - (k : ℝ)| = |A.trace| / 2 := by
    have hid : (n : ℝ) / 2 - (k : ℝ) = A.trace / 2 := by rw [hk]; ring
    rw [hid, abs_div]
    norm_num
  change integerDistance ((n : ℝ) / 2) ≤ |(n : ℝ) / 2 - (k : ℝ)| at hd
  rw [heq] at hd
  have h2 : 2 * integerDistance ((n : ℝ) / 2) ≤ |A.trace| := by linarith
  have hsq := (sq_le_sq₀ (mul_nonneg (by norm_num) (integerDistance_nonneg _))
    (abs_nonneg A.trace)).mpr h2
  simpa only [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq

end NLA.SP08.Proof

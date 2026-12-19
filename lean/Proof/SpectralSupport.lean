/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Tactic

/-! Finite spectral extrema and the spread of an indefinite rank-two matrix. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma spread_eq_sub_of_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (l u : ℝ)
    (hl : l ∈ Set.range hA.eigenvalues) (hu : u ∈ Set.range hA.eigenvalues)
    (hbounds : ∀ i, l ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ u) :
    spread A hA = u - l := by
  have hnonempty : (Set.range hA.eigenvalues).Nonempty := ⟨l, hl⟩
  have hsup : sSup (Set.range hA.eigenvalues) = u := by
    apply le_antisymm
    · exact csSup_le hnonempty (by rintro _ ⟨i, rfl⟩; exact (hbounds i).2)
    · exact le_csSup (Set.finite_range _).bddAbove hu
  have hinf : sInf (Set.range hA.eigenvalues) = l := by
    apply le_antisymm
    · exact csInf_le (Set.finite_range _).bddBelow hl
    · exact le_csInf hnonempty (by rintro _ ⟨i, rfl⟩; exact (hbounds i).1)
  simp only [spread, hsup, hinf]

lemma spread_nonneg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) : 0 ≤ spread A hA := by
  let i : Fin n := ⟨0, hn⟩
  have hi : hA.eigenvalues i ∈ Set.range hA.eigenvalues := ⟨i, rfl⟩
  exact sub_nonneg.mpr ((csInf_le (Set.finite_range _).bddBelow hi).trans
    (le_csSup (Set.finite_range _).bddAbove hi))

lemma rank_two_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hrank : A.rank = 2) (l u : ℝ) (hl : l < 0) (hu : 0 < u)
    (hmeml : l ∈ Set.range hA.eigenvalues) (hmemu : u ∈ Set.range hA.eigenvalues) :
    ∀ t, hA.eigenvalues t = l ∨ hA.eigenvalues t = u ∨ hA.eigenvalues t = 0 := by
  classical
  obtain ⟨i, hi⟩ := hmeml
  obtain ⟨j, hj⟩ := hmemu
  have hij : i ≠ j := by
    intro h
    subst j
    linarith
  let s : Finset (Fin n) := Finset.univ.filter (fun t => hA.eigenvalues t ≠ 0)
  have hcard : s.card = 2 := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hrank
    exact hrank
  have hsubset : ({i, j} : Finset (Fin n)) ⊆ s := by
    intro t ht
    have ht' : t = i ∨ t = j := by simpa using ht
    rcases ht' with rfl | rfl
    · simp [s, hi, ne_of_lt hl]
    · simp [s, hj, ne_of_gt hu]
  have heq : ({i, j} : Finset (Fin n)) = s :=
    Finset.eq_of_subset_of_card_le hsubset (by simp [hcard, hij])
  intro t
  by_cases ht : hA.eigenvalues t = 0
  · exact Or.inr (Or.inr ht)
  · have hts : t ∈ s := by simp [s, ht]
    rw [← heq] at hts
    have ht' : t = i ∨ t = j := by simpa using hts
    rcases ht' with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hj)

lemma rank_two_spread {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hrank : A.rank = 2) (l u : ℝ) (hl : l < 0) (hu : 0 < u)
    (hmeml : l ∈ Set.range hA.eigenvalues) (hmemu : u ∈ Set.range hA.eigenvalues) :
    spread A hA = u - l := by
  apply spread_eq_sub_of_bounds A hA l u hmeml hmemu
  intro t
  rcases rank_two_eigenvalues A hA hrank l u hl hu hmeml hmemu t with h | h | h <;>
    rw [h] <;> constructor <;> linarith

end NLA.SP08.Proof

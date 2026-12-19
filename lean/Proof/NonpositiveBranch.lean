/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeSplit
public import Proof.NegativeAssembly
public import Proof.EndpointReduction
public import Proof.CliqueComponent

/-! Assembly of the nonpositive branch `-1<a≤0` through an endpoint maximizer (§§3.1, 4.7).
Every case is closed except the clique Perron component of §4.7, which is the explicit
hypothesis `CliqueComponentExcluded`; no other premise is assumed. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The remaining case of the nonpositive branch (§4.7, step 6 of the assembly map): a maximizer
with differing unlooped rows whose nonnegative Perron vector is positive on an isolated looped
clique of the deficit graph. -/
def CliqueComponentExcluded (n : ℕ) (a : ℝ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), EntriesInInterval a A →
    (∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) →
    ∀ s : Fin n → ℝ, SignClasses a A s →
    ∀ f g l : Fin n, A f f = 1 → A g g = 1 → A l l = a → A f l ≠ A g l →
    ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w ⬝ᵥ w = 1 →
      endpointDeficit a A *ᵥ w =
        sSup (Set.range (endpointDeficit_isHermitian a A hA).eigenvalues) • w →
    ∀ S : Finset (Fin n), S.Nonempty → (∀ i ∈ S, 0 < w i) →
      (∀ i ∈ S, ∀ j, endpointDeficit a A i j = if j ∈ S then 1 else 0) → False

/-- Steps 5–9: differing unlooped rows are impossible, given the clique-component case. -/
lemma maximizer_differing_impossible {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (hclique : CliqueComponentExcluded n a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (s : Fin n → ℝ) (hS : SignClasses a A s) (f g l : Fin n)
    (hf : A f f = 1) (hg : A g g = 1) (hl : A l l = a) (hdiff : A f l ≠ A g l) : False := by
  have ha1 : a < 1 := by linarith
  have hH := endpointDeficit_isHermitian a A hA
  have hbinary := endpointDeficit_binary a ha1 A hS.ends
  obtain ⟨w, hw, hunit, heigen⟩ := nonnegative_top_eigenvector (by omega) (endpointDeficit a A) hH
    (fun i j => by rcases hbinary i j with h | h <;> simp [h])
  by_cases hcl : ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i ∈ S, 0 < w i) ∧
      ∀ i ∈ S, ∀ j, endpointDeficit a A i j = if j ∈ S then 1 else 0
  · obtain ⟨S, hSne, hSpos, hSrows⟩ := hcl
    exact hclique A hA hbox hmax s hS f g l hf hg hl hdiff w hw hunit heigen S hSne hSpos hSrows
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [orderedValue_zero_eq_sSup (k := m + 1) (endpointDeficit a A) hH] at heigen
    exact maximizer_differing_nonclique_impossible a ha A hA hmax s hS f g l hf hg hl hdiff
      w hw hunit heigen hcl

/-- **The nonpositive branch**, `3 ≤ n` and `-1<a≤0`, with the clique Perron component of
§4.7 as its only remaining hypothesis. -/
theorem nonpositive_upper_bound_of_clique_case (n : ℕ) (hn : 3 ≤ n) (a : ℝ)
    (ha : -1 < a ∧ a ≤ 0) (hclique : CliqueComponentExcluded n a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAbox : EntriesInInterval a A) :
    spread A hA ^ 2 ≤ maxSpreadSq n a := by
  have ha1 : a < 1 := by linarith
  obtain ⟨B, hB, hBbox, _, hBmax⟩ := endpoint_maximizer_exists n (by omega) a ha1.le
  obtain ⟨p, hS, hiff⟩ := maximizer_sign_classes (by omega) a ⟨ha.1, ha1⟩ B hB hBbox hBmax
  have hBbound : spread B hB ^ 2 ≤ maxSpreadSq n a := by
    by_cases hrows : ∀ f g l, B f f = 1 → B g g = 1 → B l l = a → B f l = B g l
    · exact maximizer_uniform_rows_bound (by omega) a ha B hB hBbox hBmax p hS hiff hrows
    · push Not at hrows
      obtain ⟨f, g, l, hf, hg, hl, hdiff⟩ := hrows
      exact (maximizer_differing_impossible hn a ha hclique B hB hBbox hBmax p.y hS f g l
        hf hg hl hdiff).elim
  have hle := hBmax A hA hAbox
  have hA0 := spread_nonneg (by omega : 0 < n) A hA
  nlinarith

/-- Step 6, closed: the clique Perron component is impossible for an actual maximizer. -/
theorem clique_component_excluded (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : -1 < a ∧ a ≤ 0) :
    CliqueComponentExcluded n a := by
  intro A hA _ hmax s hS f g l hf hg hl hdiff w hw _ heigen S hSne hSpos hSrows
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have ha1 : a < 1 := by linarith
  have hne : a ≠ 1 := ha1.ne
  have hsym := hermitian_entry_symm hA
  have hH := endpointDeficit_isHermitian a A hA
  have hbinary := endpointDeficit_binary a ha1 A hS.ends
  have lo {i j : Fin (m + 3)} (h : A i j = a) : endpointDeficit a A i j = 1 :=
    endpointDeficit_of_low ha1 h
  have hi {i j : Fin (m + 3)} (h : A i j = 1) : endpointDeficit a A i j = 0 :=
    endpointDeficit_of_high h
  obtain ⟨e, hsub⟩ := maximizer_differing_compression a ha1 A hA s hS f g l hf hg hl hdiff
  rw [show (1 : ℝ) - a = 2 - (1 + a) by ring] at hsub
  obtain ⟨f', hf', hf'l⟩ : ∃ f', A f' f' = 1 ∧ A f' l = a := by
    rcases hS.ends f l with h | h
    · exact ⟨f, hf, h⟩
    · rcases hS.ends g l with h' | h'
      · exact ⟨g, hg, h'⟩
      · exact (hdiff (h.trans h'.symm)).elim
  obtain ⟨e2, hloop⟩ := endpoint_loop_neighbor a ha1 A hA l f' hl hf' hf'l
  obtain ⟨hp85, hlast, _, _⟩ := loop_neighbor_spectral_bounds _ hH e2 hloop
  obtain ⟨D⟩ := complement_padded_endpoints _ hH (2 - (1 + a)) (by linarith)
  have hcap := endpoint_cap_deficit a ha1 A hA
    (maximizer_cap (by omega) a ⟨ha.1.le, ha1⟩ A hA hmax)
  rw [orderedValue_zero_eq_sSup (k := m + 1) _ hH] at heigen
  set p := orderedValue hH 0 with hpdef
  obtain ⟨i0, hi0⟩ := hSne
  have hSdiag : ∀ i ∈ S, A i i = a := by
    intro i hiS
    have h := hSrows i hiS i
    simp only [hiS, ↓reduceIte] at h
    rcases hS.ends i i with h' | h'
    · exact h'
    · rw [hi h'] at h; norm_num at h
  have hlS : l ∉ S := by
    intro hlS
    have h := hSrows l hlS f'
    rw [lo ((hsym f' l).trans hf'l)] at h
    by_cases hfS : f' ∈ S
    · exact hne ((hSdiag f' hfS).symm.trans hf')
    · simp only [hfS, ↓reduceIte] at h
      norm_num at h
  have hs0 := hS.looped_ne i0 (hSdiag i0 hi0)
  have hlC : s i0 * s l < 0 := by
    rcases sign_prod_trichotomy s i0 l hs0 (hS.looped_ne l hl) with h | h
    · exfalso
      have h1 := hSrows i0 hi0 l
      rw [lo (hS.same i0 l (hSdiag i0 hi0) hl h)] at h1
      simp only [hlS, ↓reduceIte] at h1
      norm_num at h1
    · exact h
  have huni : ∀ f c, A f f = 1 → A c c = a → s i0 * s c < 0 → A f c = A f l := by
    intro f c hff hc hcs
    exact maximizer_uniform_incidence (by omega) a ha A hA hmax s hS c l i0 f hc hl
      (sign_prod_pos_of_opposite s i0 c l hs0 hcs hlC) (hSdiag i0 hi0)
      (by linarith [mul_comm (s i0) (s c)]) hff
  have hrank := clique_case_rank_le_three a ha1 A hA s hS S i0 l hi0 hl hlS hSrows huni
  -- the Perron root is the clique size
  have hrowsum : ∀ i ∈ S, p * w i = ∑ j ∈ S, w j := by
    intro i hiS
    have h := congrFun heigen i
    change (∑ j, endpointDeficit a A i j * w j) = p * w i at h
    rw [← h]
    simp only [hSrows i hiS, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hσ : 0 < ∑ j ∈ S, w j :=
    lt_of_lt_of_le (hSpos i0 hi0) (Finset.single_le_sum (fun j _ => hw j) hi0)
  have hpS : p = S.card := by
    have h := Finset.sum_congr rfl hrowsum
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    exact mul_right_cancel₀ hσ.ne' h
  have hdiagS : ∑ i ∈ S, endpointDeficit a A i i = S.card := by
    rw [Finset.sum_congr rfl (fun i hiS =>
      (by rw [hSrows i hiS i]; simp [hiS] : endpointDeficit a A i i = 1)),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have htr : 1 ≤ (endpointDeficit a A).trace - p := by
    have hle : ∑ i ∈ insert l S, endpointDeficit a A i i ≤ ∑ i, endpointDeficit a A i i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => by rcases hbinary i i with h | h <;> simp [h])
    rw [Finset.sum_insert hlS, hdiagS, lo hl] at hle
    change 1 + (S.card : ℝ) ≤ (endpointDeficit a A).trace at hle
    linarith
  obtain ⟨hrho0, hsize⟩ := rank_three_tail _ hH hrank (by linarith) hlast htr _ D
  exact matrix_differing_clique_impossible _ hH hbinary (1 + a) ⟨by linarith, by linarith⟩ e
    hsub e2 hloop D hrho0 hsize hcap

/-- **The nonpositive branch**: for `3 ≤ n` and `-1<a≤0`, every symmetric matrix in the box has
squared spread at most `maxSpreadSq n a`. This is the `hupper` premise of
`exact_maximum_of_upper_bound` restricted to these parameters. -/
theorem nonpositive_upper_bound (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAbox : EntriesInInterval a A) :
    spread A hA ^ 2 ≤ maxSpreadSq n a :=
  nonpositive_upper_bound_of_clique_case n hn a ha (clique_component_excluded n hn a ha) A hA hAbox

end NLA.SP08.Proof

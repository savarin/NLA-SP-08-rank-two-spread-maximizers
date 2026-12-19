/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeClasses
public import Proof.BlockExclusions
public import Proof.BlockSpectrum
public import Proof.TwoCliquesIdentity

/-! The nonpositive cases with identical unlooped rows (§3.1, step 3 of the assembly map):
the target block form, the two strict block comparisons of §2, and the forbidden cuts. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial

lemma eigenvalue_range_eq_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    Set.range hA.eigenvalues = {t | A.charpoly.eval t = 0} := by
  ext t
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  rw [hA.charpoly_eq]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi]⟩

lemma spread_eq_of_charpoly_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) : spread A hA = spread B hB := by
  unfold spread
  rw [eigenvalue_range_eq_roots A hA, eigenvalue_range_eq_roots B hB, h]

/-- Repeated arrays with the same cell sizes have the same spread. -/
lemma repeated_spread_eq_of_sizes {n k : ℕ} (c c' : Fin n → Fin k)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : T.IsHermitian) (h : ∀ j, cellSize c j = cellSize c' j) :
    spread (repeatedArray c T) (repeatedArray_isHermitian c T hT) =
      spread (repeatedArray c' T) (repeatedArray_isHermitian c' T hT) := by
  apply spread_eq_of_charpoly_eq
  have hm : cellMass c = cellMass c' := funext fun j => by simp only [cellMass, h j]
  have h1 := repeated_weighted_charpoly c T
  have h2 := repeated_weighted_charpoly c' T
  rw [hm] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (h1.trans h2.symm)

/-- The block matrix as a repeated two-clique array with an empty second clique. -/
def blockCell (n k : ℕ) : Fin n → Fin 3 := fun i => if i.val < k then 0 else 2

lemma blockMatrix_repeated (n : ℕ) (a : ℝ) (k : ℕ) :
    blockMatrix n a k = repeatedArray (blockCell n k) (twoCliqueArray a) := by
  ext i j
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
    simp [blockMatrix, repeatedArray, blockCell, twoCliqueArray, hi, hj]

lemma blockCell_sizes (n k : ℕ) (hk : k ≤ n) :
    cellSize (blockCell n k) 0 = k ∧ cellSize (blockCell n k) 1 = 0 := by
  constructor
  · have h : (Finset.univ.filter (fun i : Fin n => blockCell n k i = 0)) =
        Finset.univ.filter (fun i : Fin n => i.val < k) := by
      apply Finset.filter_congr
      intro i _
      by_cases hi : i.val < k <;> simp [blockCell, hi]
    rw [cellSize, h, Fin.card_filter_val_lt]
    omega
  · rw [cellSize, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    by_cases hi : i.val < k <;> simp [blockCell, hi]

/-- The target form: one looped clique with `k` vertices and isolates, `1 ≤ k < n`. -/
lemma clique_isolates_bound {n : ℕ} (a : ℝ) (ha : -1 < a ∧ a < 1) (cell : Fin n → Fin 3)
    (h1 : cellSize cell 1 = 0) (hk : 1 ≤ cellSize cell 0) (hkn : cellSize cell 0 < n) :
    spread (repeatedArray cell (twoCliqueArray a))
      (repeatedArray_isHermitian cell _ (twoCliqueArray_isHermitian a)) ^ 2 ≤ maxSpreadSq n a := by
  set k := cellSize cell 0 with hkdef
  have hsum := cellSize_three_sum cell
  have hsum' := cellSize_three_sum (blockCell n k)
  obtain ⟨b0, b1⟩ := blockCell_sizes n k hkn.le
  have hsizes : ∀ j, cellSize cell j = cellSize (blockCell n k) j := by
    intro j
    fin_cases j
    · exact b0.symm
    · exact h1.trans b1.symm
    · change cellSize cell 2 = cellSize (blockCell n k) 2
      omega
  rw [repeated_spread_eq_of_sizes cell (blockCell n k) _ (twoCliqueArray_isHermitian a) hsizes,
    ← spread_matrix_congr _ _ (block_isHermitian n a k) _ (blockMatrix_repeated n a k),
    block_spread_sq n a ha.2 k hk hkn, block_polynomial_identity n a ha.1.le k, maxSpreadSq]
  have hd := integerDistance_sq_le ((n : ℝ) / (3 + a)) k
  have hc : 0 ≤ (1 - a) * (3 + a) := mul_nonneg (by linarith) (by linarith)
  have hsq : ((n : ℝ) / (3 + a) - k) ^ 2 = ((k : ℝ) - n / (3 + a)) ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_left hd hc]

lemma sign_prod_pos_of_common {n : ℕ} (s : Fin n → ℝ) (l i j : Fin n) (hl : s l ≠ 0)
    (hi : 0 < s l * s i) (hj : 0 < s l * s j) : 0 < s i * s j := by
  have hll : 0 < s l * s l := mul_self_pos.mpr hl
  have h := mul_pos hi hj
  have he : s l * s i * (s l * s j) = s l * s l * (s i * s j) := by ring
  rw [he] at h
  exact pos_of_mul_pos_right h hll.le

lemma sign_prod_pos_of_opposite {n : ℕ} (s : Fin n → ℝ) (l i j : Fin n) (hl : s l ≠ 0)
    (hi : s l * s i < 0) (hj : s l * s j < 0) : 0 < s i * s j := by
  have hll : 0 < s l * s l := mul_self_pos.mpr hl
  have h := mul_pos_of_neg_of_neg hi hj
  have he : s l * s i * (s l * s j) = s l * s l * (s i * s j) := by ring
  rw [he] at h
  exact pos_of_mul_pos_right h hll.le

lemma sign_prod_neg_of_mixed {n : ℕ} (s : Fin n → ℝ) (l i j : Fin n) (hl : s l ≠ 0)
    (hi : 0 < s l * s i) (hj : s l * s j < 0) : s i * s j < 0 := by
  have hll : 0 < s l * s l := mul_self_pos.mpr hl
  have h := mul_neg_of_pos_of_neg hi hj
  have he : s l * s i * (s l * s j) = s l * s l * (s i * s j) := by ring
  rw [he] at h
  exact neg_of_mul_neg_right h hll.le

lemma sign_prod_trichotomy {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) (hi : s i ≠ 0) (hj : s j ≠ 0) :
    0 < s i * s j ∨ s i * s j < 0 := by
  rcases lt_or_gt_of_ne (mul_ne_zero hi hj) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- A maximizer has both looped and unlooped vertices: the Rayleigh coefficient has trace zero. -/
lemma maximizer_has_both_kinds {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hiff : ∀ i, A i i = a ↔ rayleighCoefficient p.x p.y i i < 0) :
    (∃ i, A i i = a) ∧ (∃ j, A j j = 1) := by
  have hne := maximizer_has_no_ties a ha.2 A hA hbox hmax p
  have htr := rayleighCoefficient_trace p.x p.y p.x_unit p.y_unit
  have i0 : Fin n := ⟨0, by omega⟩
  constructor
  · by_contra h
    push Not at h
    have hpos (i : Fin n) : 0 < rayleighCoefficient p.x p.y i i := by
      rcases lt_or_gt_of_ne (hne i i) with hl | hl
      · exact ((h i) ((hiff i).mpr hl)).elim
      · exact hl
    have := Finset.sum_pos (fun i _ => hpos i) (Finset.univ_nonempty_iff.mpr ⟨i0⟩)
    linarith
  · by_contra h
    push Not at h
    have hneg (i : Fin n) : rayleighCoefficient p.x p.y i i < 0 := by
      rcases (maximizer_entries_endpoints hn a ⟨ha.1.le, ha.2⟩ A hA hbox hmax) i i with hl | hl
      · exact (hiff i).mp hl
      · exact ((h i) hl).elim
    have := Finset.sum_neg (fun i _ => hneg i) (Finset.univ_nonempty_iff.mpr ⟨i0⟩)
    linarith

/-- A nontrivial cut whose entries are all `a` is forbidden for a maximizer. -/
lemma maximizer_no_low_cut {n : ℕ} (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (S : Finset (Fin n)) (i0 j0 : Fin n) (hi0 : i0 ∈ S) (hj0 : j0 ∉ S)
    (hlow : ∀ i ∈ S, ∀ j ∉ S, A i j = a) : False := by
  have hS' : S ≠ Finset.univ := by
    rintro rfl
    exact hj0 (Finset.mem_univ j0)
  obtain ⟨i, hi, j, hj, h⟩ := nontrivial_cut_has_upper_entry a ha A hA hbox hmax p S ⟨i0, hi0⟩ hS'
  have := hlow i hi j hj
  linarith [ha.2]

/-- Labels for two looped classes and the unlooped vertices. -/
noncomputable def signCell {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    Fin n → Fin 3 := fun i => if A i i = a then (if 0 < s i then 0 else 1) else 2

def swapCell : Fin 3 → Fin 3 := ![1, 0, 2]

lemma twoClique_swap (a : ℝ) (i j : Fin 3) :
    twoCliqueArray a (swapCell i) (swapCell j) = twoCliqueArray a i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma cellSize_swap {n : ℕ} (c : Fin n → Fin 3) :
    cellSize (swapCell ∘ c) 0 = cellSize c 1 ∧ cellSize (swapCell ∘ c) 1 = cellSize c 0 := by
  constructor
  · unfold cellSize
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [Function.comp_apply]
    generalize c i = t
    fin_cases t <;> simp [swapCell]
  · unfold cellSize
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [Function.comp_apply]
    generalize c i = t
    fin_cases t <;> simp [swapCell]

/-- Two cliques and isolates: the strict comparison or the target form, in either order. -/
lemma two_classes_bound {n : ℕ} (a : ℝ) (ha : -1 < a ∧ a < 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (c : Fin n → Fin 3) (hc : A = repeatedArray c (twoCliqueArray a))
    (hloop : ∃ i, c i ≠ 2) (hfree : ∃ j, c j = 2) : spread A hA ^ 2 ≤ maxSpreadSq n a := by
  have hT := twoCliqueArray_isHermitian a
  have key : ∀ c' : Fin n → Fin 3, A = repeatedArray c' (twoCliqueArray a) →
      cellSize c' 1 ≤ cellSize c' 0 → (∃ i, c' i ≠ 2) → (∃ j, c' j = 2) →
      spread A hA ^ 2 ≤ maxSpreadSq n a := by
    intro c' hc' hle ⟨i, hi⟩ ⟨j, hj⟩
    rw [spread_matrix_congr _ _ hA (repeatedArray_isHermitian c' _ hT) hc']
    have hsum := cellSize_three_sum c'
    have h2 : 0 < cellSize c' 2 :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hi' : 0 < cellSize c' 0 ∨ 0 < cellSize c' 1 := by
      have hci : c' i = 0 ∨ c' i = 1 := by
        generalize c' i = t at hi
        fin_cases t <;> simp_all
      rcases hci with h | h
      · exact Or.inl (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
      · exact Or.inr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
    by_cases h1 : cellSize c' 1 = 0
    · exact clique_isolates_bound a ha c' h1 (by omega) (by omega)
    · exact (repeated_two_cliques_strict c' a ha (by omega) (by omega) hle).le
  by_cases hle : cellSize c 1 ≤ cellSize c 0
  · exact key c hc hle hloop hfree
  · have hs := cellSize_swap c
    apply key (swapCell ∘ c) _ (by omega)
    · obtain ⟨i, hi⟩ := hloop
      refine ⟨i, ?_⟩
      change swapCell (c i) ≠ 2
      generalize c i = t at hi
      fin_cases t <;> simp_all [swapCell]
    · obtain ⟨j, hj⟩ := hfree
      exact ⟨j, by simp [swapCell, hj]⟩
    · rw [hc]
      ext i j
      simp only [repeatedArray, submatrix_apply, Function.comp_apply, twoClique_swap]

/-- Step 3: if all unlooped rows agree, a maximizer is in the target block form, or one of the
two strict block comparisons of §2 or a forbidden cut gives a contradiction. -/
lemma maximizer_uniform_rows_bound {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hS : SignClasses a A p.y)
    (hiff : ∀ i, A i i = a ↔ rayleighCoefficient p.x p.y i i < 0)
    (hrows : ∀ f g l, A f f = 1 → A g g = 1 → A l l = a → A f l = A g l) :
    spread A hA ^ 2 ≤ maxSpreadSq n a := by
  have ha' : -1 < a ∧ a < 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hne : a ≠ 1 := ha'.2.ne
  set s := p.y with hsdef
  have hsym := hermitian_entry_symm hA
  obtain ⟨⟨l1, hl1⟩, ⟨f1, hf1⟩⟩ := maximizer_has_both_kinds hn a ha' A hA hbox hmax p hiff
  have kind (i : Fin n) : A i i = a ∨ A i i = 1 := hS.ends i i
  by_cases hedge : ∃ f l, A f f = 1 ∧ A l l = a ∧ A f l = a
  · obtain ⟨f0, l0, hf0, hl0, hfl0⟩ := hedge
    have hs0 := hS.looped_ne l0 hl0
    -- every unlooped vertex meets `l0`
    have hcol (f : Fin n) (hf : A f f = 1) : A f l0 = a := (hrows f f0 l0 hf hf0 hl0).trans hfl0
    by_cases hother : ∃ w, A w w = a ∧ s l0 * s w < 0
    · obtain ⟨w, hw, hlw⟩ := hother
      -- incidence is uniform on the class of `l0`
      have huni (f l : Fin n) (hf : A f f = 1) (hl : A l l = a) (hpos : 0 < s l0 * s l) :
          A f l = a :=
        (maximizer_uniform_incidence hn a ha A hA hmax s hS l l0 w f hl hl0
          (by linarith [mul_comm (s l0) (s l)]) hw
          (sign_prod_neg_of_mixed s l0 l w hs0 hpos hlw) hf).trans (hcol f hf)
      by_cases hboth : ∃ f w', A f f = 1 ∧ A w' w' = a ∧ s l0 * s w' < 0 ∧ A f w' = a
      · obtain ⟨f2, w2, hf2, hw2, hlw2, hfw2⟩ := hboth
        have huni2 (f l : Fin n) (hf : A f f = 1) (hl : A l l = a) (hneg : s l0 * s l < 0) :
            A f l = a := by
          have hpos := sign_prod_pos_of_opposite s l0 l w2 hs0 hneg hlw2
          have hlneg : s l * s l0 < 0 := by linarith [mul_comm (s l0) (s l)]
          exact (maximizer_uniform_incidence hn a ha A hA hmax s hS l w2 l0 f hl hw2 hpos hl0
            hlneg hf).trans ((hrows f f2 w2 hf hf2 hw2).trans hfw2)
        exfalso
        apply maximizer_no_low_cut a ha' A hA hbox hmax p (Finset.univ.filter (fun i => A i i = 1))
          f0 l0 (by simp [hf0]) (by simp [hl0, hne])
        intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have hj' : A j j = a := (kind j).resolve_right hj
        rcases sign_prod_trichotomy s l0 j hs0 (hS.looped_ne j hj') with h | h
        · exact huni i j hi hj' h
        · exact huni2 i j hi hj' h
      · push Not at hboth
        let c : Fin n → Fin 3 := fun i =>
          if A i i = 1 then 0 else if s l0 * s i < 0 then 1 else 2
        have hcell0 (i : Fin n) (h : A i i = 1) : c i = 0 := by simp [c, h]
        have hcell1 (i : Fin n) (h : A i i = a) (h' : s l0 * s i < 0) : c i = 1 := by
          simp [c, h, h', hne]
        have hcell2 (i : Fin n) (h : A i i = a) (h' : 0 < s l0 * s i) : c i = 2 := by
          simp [c, h, not_lt.mpr h'.le, hne]
        have hclass (i : Fin n) : (A i i = 1 ∧ c i = 0) ∨ (A i i = a ∧ s l0 * s i < 0 ∧ c i = 1) ∨
            (A i i = a ∧ 0 < s l0 * s i ∧ c i = 2) := by
          rcases kind i with h | h
          · rcases sign_prod_trichotomy s l0 i hs0 (hS.looped_ne i h) with h' | h'
            · exact Or.inr (Or.inr ⟨h, h', hcell2 i h h'⟩)
            · exact Or.inr (Or.inl ⟨h, h', hcell1 i h h'⟩)
          · exact Or.inl ⟨h, hcell0 i h⟩
        have hfw (f w' : Fin n) (hf : A f f = 1) (hw' : A w' w' = a) (h' : s l0 * s w' < 0) :
            A f w' = 1 := (hS.ends f w').resolve_left (hboth f w' hf hw' h')
        have hcA : A = repeatedArray c (cliqueJoinArray a) := by
          ext i j
          simp only [repeatedArray, submatrix_apply]
          rcases hclass i with ⟨hi, ci⟩ | ⟨hi, hi', ci⟩ | ⟨hi, hi', ci⟩ <;>
            rcases hclass j with ⟨hj, cj⟩ | ⟨hj, hj', cj⟩ | ⟨hj, hj', cj⟩ <;>
            rw [ci, cj] <;> simp only [cliqueJoinArray, of_apply, cons_val', cons_val_zero,
              cons_val_one, cons_val_two, empty_val', cons_val_fin_one]
          · exact hS.unlooped i j hi hj
          · exact hfw i j hi hj hj'
          · exact huni i j hi hj hj'
          · exact (hsym j i).trans (hfw j i hj hi hi')
          · exact hS.same i j hi hj (sign_prod_pos_of_opposite s l0 i j hs0 hi' hj')
          · exact hS.opposite i j hi hj (sign_prod_neg_of_mixed s l0 j i hs0 hj' hi' |>
              fun h => by linarith [mul_comm (s i) (s j)])
          · exact (hsym j i).trans (huni j i hj hi hi')
          · exact hS.opposite i j hi hj (sign_prod_neg_of_mixed s l0 i j hs0 hi' hj')
          · exact hS.same i j hi hj (sign_prod_pos_of_common s l0 i j hs0 hi' hj')
        have hsz (i : Fin n) (t : Fin 3) (h : c i = t) : 0 < cellSize c t :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        rw [spread_matrix_congr _ _ hA (repeatedArray_isHermitian c _
          (cliqueJoinArray_isHermitian a)) hcA]
        exact (repeated_clique_join_strict c a ha (hsz f0 0 (hcell0 f0 hf0))
          (hsz w 1 (hcell1 w hw hlw)) (hsz l0 2 (hcell2 l0 hl0 (mul_self_pos.mpr hs0)))).le
    · -- `l0` is universal in `H`: the singleton cut is forbidden
      push Not at hother
      exfalso
      apply maximizer_no_low_cut a ha' A hA hbox hmax p {l0} l0 f0 (Finset.mem_singleton_self l0)
        (by
          rw [Finset.mem_singleton]
          rintro rfl
          exact hne (hl0.symm.trans hf0))
      intro i hi j _
      rw [Finset.mem_singleton] at hi
      subst hi
      rcases kind j with hj | hj
      · have hpos : 0 < s i * s j := by
          rcases sign_prod_trichotomy s i j hs0 (hS.looped_ne j hj) with h | h
          · exact h
          · exact absurd (hother j hj) (not_le.mpr h)
        exact hS.same i j hl0 hj hpos
      · exact (hsym j i).trans (hcol j hj)
  · -- no edge between the unlooped vertices and the looped classes: two cliques and isolates
    push Not at hedge
    have hc : A = repeatedArray (signCell a A s) (twoCliqueArray a) := by
      ext i j
      simp only [repeatedArray, submatrix_apply, signCell]
      rcases kind i with hi | hi <;> rcases kind j with hj | hj
      · have hsi := hS.looped_ne i hi
        have hsj := hS.looped_ne j hj
        by_cases hpi : 0 < s i <;> by_cases hpj : 0 < s j <;>
          simp only [hi, hj, hpi, hpj, ite_true, ite_false, twoCliqueArray, of_apply, cons_val',
            cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
        · exact hS.same i j hi hj (mul_pos hpi hpj)
        · exact hS.opposite i j hi hj (mul_neg_of_pos_of_neg hpi
            (lt_of_le_of_ne (not_lt.mp hpj) hsj))
        · exact hS.opposite i j hi hj (mul_neg_of_neg_of_pos
            (lt_of_le_of_ne (not_lt.mp hpi) hsi) hpj)
        · exact hS.same i j hi hj (mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hpi) hsi)
            (lt_of_le_of_ne (not_lt.mp hpj) hsj))
      · have hji : A j i = 1 := (hS.ends j i).resolve_left (hedge j i hj hi)
        by_cases hpi : 0 < s i <;>
          simp [hi, hj, hpi, hne.symm, twoCliqueArray, (hsym i j).symm.trans hji]
      · have hij : A i j = 1 := (hS.ends i j).resolve_left (hedge i j hi hj)
        by_cases hpj : 0 < s j <;> simp [hi, hj, hpj, hne.symm, twoCliqueArray, hij]
      · simp [hi, hj, hne.symm, twoCliqueArray, hS.unlooped i j hi hj]
    apply two_classes_bound a ha' A hA (signCell a A s) hc
    · exact ⟨l1, by by_cases h : 0 < s l1 <;> simp [signCell, hl1, h]⟩
    · exact ⟨f1, by simp [signCell, hf1, hne.symm]⟩

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstComponentCases

/-! The second component at a maximizer (§10.2): the negative side is the positive side of the
flipped bottom vector `-y`, so every input of §9.1 holds for it as well. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The negative side of `z` is the positive side of `-z`. -/
lemma negativeMask_eq_positiveMask_neg {n : ℕ} (z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    negativeMask z H = positiveMask (-z) H := by
  ext i j
  simp only [negativeMask, positiveMask, Pi.neg_apply, neg_pos]

/-- The top root depends only on the matrix, not on the proof that it is Hermitian. -/
lemma top_root_congr {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℝ} (h : M = M')
    (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
    sSup (Set.range hM.eigenvalues) = sSup (Set.range hM'.eigenvalues) := by
  subst h
  rfl

/-- An extreme pair with the bottom vector flipped. -/
def ExtremePair.flipBottom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsHermitian}
    (p : ExtremePair A hA) : ExtremePair A hA where
  x := p.x
  y := -p.y
  x_unit := p.x_unit
  y_unit := by rw [neg_dotProduct, dotProduct_neg, neg_neg]; exact p.y_unit
  perpendicular := by rw [dotProduct_neg, p.perpendicular, neg_zero]
  top_eigen := p.top_eigen
  bottom_eigen := by rw [Matrix.mulVec_neg, p.bottom_eigen, smul_neg]

/-- **The inputs of §9.1 for the second component** (§10.2): with `C` the negative side of the
deficit pattern at a maximizer, `S` its active vertices and `Q` its top root, `R_* ≥ |S| - Q`;
`R_* ≥ 15/16` or `C` is `J` with one missing loop on `S` and `Q^2 = (|S|-1)(Q+1)`;
`R_* ≥ 5/8` when `|S| ≥ 4`; and `R_* > 1/2` when `|S| ≥ 3`. -/
lemma maximizer_second_component_inputs {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (z : Fin n → ℝ)
    (hz : ∀ i, z i < 0 ↔ p.y i < 0) (S : Finset (Fin n))
    (hS : ∀ i, i ∈ S ↔ ∃ j, negativeMask z (endpointDeficit a A) i j = 1)
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : w ⬝ᵥ w = 1)
    (heig : negativeMask z (endpointDeficit a A) *ᵥ w =
      sSup (Set.range (negativeMask_isHermitian z _
        (endpointDeficit_isHermitian a A hA)).eigenvalues) • w)
    (hnon : ∃ i ∈ S, ∃ j ∈ S, negativeMask z (endpointDeficit a A) i j = 0) :
    let C := negativeMask z (endpointDeficit a A)
    let Q := sSup (Set.range (negativeMask_isHermitian z _
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    (S.card : ℝ) - Q ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 ∧
      (15 / 16 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 ∨
        ∃ u ∈ S, (∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) ∧
          Q ^ 2 = ((S.card : ℝ) - 1) * (Q + 1)) ∧
      (4 ≤ S.card → 5 / 8 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2) ∧
      (3 ≤ S.card → 1 / 2 < ∑ i, ∑ j, C i j ^ 2 - Q ^ 2) := by
  intro C Q
  have hCeq : C = positiveMask (-z) (endpointDeficit a A) :=
    negativeMask_eq_positiveMask_neg z _
  have hQeq : Q = sSup (Set.range (positiveMask_isHermitian (-z) _
      (endpointDeficit_isHermitian a A hA)).eigenvalues) :=
    top_root_congr hCeq _ _
  have hz' : ∀ i, 0 < (-z) i ↔ 0 < p.flipBottom.y i := fun i => by
    change 0 < -z i ↔ 0 < -p.y i
    rw [neg_pos, neg_pos]
    exact hz i
  have hS' : ∀ i, i ∈ S ↔ ∃ j, positiveMask (-z) (endpointDeficit a A) i j = 1 := by
    intro i
    rw [hS i]
    simp only [← hCeq]
    rfl
  have heig' : positiveMask (-z) (endpointDeficit a A) *ᵥ w =
      sSup (Set.range (positiveMask_isHermitian (-z) _
        (endpointDeficit_isHermitian a A hA)).eigenvalues) • w := by
    rw [← hQeq, ← hCeq]
    exact heig
  have hnon' : ∃ i ∈ S, ∃ j ∈ S, positiveMask (-z) (endpointDeficit a A) i j = 0 := by
    rw [← hCeq]
    exact hnon
  have h := maximizer_first_component_inputs hn a ha A hA hbox hmax p.flipBottom hx (-z) hz' S
    hS' w hw0 hw heig' hnon'
  simp only at h
  rw [← hQeq, ← hCeq] at h
  exact h

/-- §9.6: a threshold pattern on at most two active vertices that is not a clique is the
exceptional pair, a looped vertex `v` joined to an unlooped vertex `u`. -/
lemma small_nonclique_pair {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (t : Fin n → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i) (hthr : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j)
    (hbin : ∀ i j, C i j = 0 ∨ C i j = 1) (hact : ∀ i ∈ S, ∃ j ∈ S, C i j = 1)
    (hnon : ∃ i ∈ S, ∃ j ∈ S, C i j = 0) (hcard : S.card ≤ 2) :
    S.card = 2 ∧ ∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
      ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1 := by
  obtain ⟨i, hi, j, hj, hij⟩ := hnon
  have hzero : ∀ k ∈ S, ∀ l ∈ S, t k * t l ≤ 1 → C k l = 0 := fun k hk l hl h => by
    rcases hbin k l with h0 | h1
    · exact h0
    · have := (hthr k hk l hl).mp h1
      linarith
  have key : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → S = {x, y} → t y ≤ t x →
      ∀ a ∈ S, ∀ b ∈ S, C a b = if a = y ∧ b = y then 0 else 1 := by
    intro x hx y hy hxy hS hle
    have hmem : ∀ c ∈ S, c = x ∨ c = y := fun c hc => by
      rw [hS] at hc
      simpa using hc
    have hge : ∀ c ∈ S, t y ≤ t c := fun c hc => by
      rcases hmem c hc with h | h
      · rw [h]; exact hle
      · rw [h]
    have hty : t y * t y ≤ 1 := by
      by_contra h
      push Not at h
      have h1 : t y * t y ≤ t i * t j :=
        mul_le_mul (hge i hi) (hge j hj) (ht y hy) (ht i hi)
      have := (hthr i hi j hj).mpr (by linarith)
      rw [hij] at this
      norm_num at this
    obtain ⟨k, hk, hyk⟩ := hact y hy
    have hxy1 : 1 < t x * t y := by
      have h1 := (hthr y hy k hk).mp hyk
      rcases hmem k hk with h | h
      · rw [h] at h1
        linarith [mul_comm (t y) (t x)]
      · rw [h] at h1
        linarith
    intro a ha b hb
    by_cases hab : a = y ∧ b = y
    · rw [ite_eq_left hab, hab.1, hab.2]
      exact hzero y hy y hy hty
    · rw [ite_eq_right hab]
      apply (hthr a ha b hb).mpr
      have hor : a = x ∨ b = x := by
        rcases hmem a ha with h | h
        · exact Or.inl h
        · rcases hmem b hb with h' | h'
          · exact Or.inr h'
          · exact absurd ⟨h, h'⟩ hab
      rcases hor with h | h
      · rw [h]
        have := mul_le_mul_of_nonneg_left (hge b hb) (ht x hx)
        linarith
      · rw [h]
        have := mul_le_mul_of_nonneg_right (hge a ha) (ht x hx)
        linarith [mul_comm (t y) (t x)]
  have h2 : S.card = 2 := by
    by_contra hne
    have h1 : S.card ≤ 1 := by omega
    obtain ⟨k, hk, hik⟩ := hact i hi
    have hji : j = i := Finset.card_le_one.mp h1 j hj i hi
    have hki : k = i := Finset.card_le_one.mp h1 k hk i hi
    rw [hji] at hij
    rw [hki] at hik
    rw [hij] at hik
    norm_num at hik
  refine ⟨h2, ?_⟩
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
  have hx : x ∈ S := by rw [hS]; simp
  have hy : y ∈ S := by rw [hS]; simp
  rcases le_total (t y) (t x) with hle | hle
  · exact ⟨y, hy, x, hx, hxy, hS, key x hx y hy hxy hS hle⟩
  · refine ⟨x, hx, y, hy, hxy.symm, by rw [hS, Finset.pair_comm], ?_⟩
    exact key y hy x hx hxy.symm (by rw [hS, Finset.pair_comm]) hle

/-- **The exceptional pair at a maximizer** (§9.6): a nonclique active part `S` of the positive
side with at most two vertices is the pair, a looped vertex joined to an unlooped one, with top
root `Q^2 = Q + 1` (so `Q = phi`) and `R_* = 2 - Q`. -/
lemma maximizer_exceptional_pair {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < z i ↔ 0 < p.y i) (S : Finset (Fin n))
    (hS : ∀ i, i ∈ S ↔ ∃ j, positiveMask z (endpointDeficit a A) i j = 1)
    (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1)
    (heig : positiveMask z (endpointDeficit a A) *ᵥ w =
      sSup (Set.range (positiveMask_isHermitian z _
        (endpointDeficit_isHermitian a A hA)).eigenvalues) • w)
    (hnon : ∃ i ∈ S, ∃ j ∈ S, positiveMask z (endpointDeficit a A) i j = 0)
    (hcard : S.card ≤ 2) :
    let C := positiveMask z (endpointDeficit a A)
    let Q := sSup (Set.range (positiveMask_isHermitian z _
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    S.card = 2 ∧ (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
      ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) ∧
      Q ^ 2 = Q + 1 ∧ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 = 2 - Q := by
  intro C Q
  obtain ⟨hbin, hsymm, hpos, hthr⟩ : (∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∀ i j, C i j = C j i) ∧
      (∀ i j, C i j ≠ 0 → 0 < z i ∧ 0 < z j) ∧
      ∀ i j, 0 < z i → 0 < z j → (C i j = 1 ↔ 1 < (|p.y i| / p.x i) * (|p.y j| / p.x j)) :=
    maximizer_positive_side_threshold hn a ha A hA hbox hmax p hx z hz
  have hS' : ∀ i, i ∈ S ↔ ∃ j, C i j = 1 := hS
  have heig' : C *ᵥ w = Q • w := heig
  have hnon' : ∃ i ∈ S, ∃ j ∈ S, C i j = 0 := hnon
  clear hS heig hnon
  obtain ⟨hact, hsupp, -⟩ := active_set_facts C hsymm hbin S hS'
  have hSpos : ∀ i ∈ S, 0 < z i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS' i).mp hi
    exact (hpos i j (by rw [hj]; norm_num)).1
  set t : Fin n → ℝ := fun i => |p.y i| / p.x i with htdef
  have ht : ∀ i ∈ S, 0 ≤ t i := fun i _ => div_nonneg (abs_nonneg _) (hx i).le
  have hthrS : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j :=
    fun i hi j hj => hthr i j (hSpos i hi) (hSpos j hj)
  obtain ⟨h2, u, hu, v, hv, hvu, hSeq, hpat⟩ :=
    small_nonclique_pair C S t ht hthrS hbin hact hnon' hcard
  have hvv : C v v = 1 := by rw [hpat v hv v hv, ite_eq_right (fun h => hvu h.1)]
  have hC := positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA)
  have hQ1 : 1 ≤ Q := one_le_top_of_loop C hC v hvv
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  have hroot := missing_loop_root C S u hu hpat hsupp w hw0 Q (by linarith) heig'
  rw [h2] at hroot
  have hroot' : Q ^ 2 = Q + 1 := by rw [hroot]; norm_num
  have hsq : ∑ i, ∑ j, C i j ^ 2 = 3 := by
    have hrow : ∀ i, ∑ j, C i j ^ 2 = ∑ j ∈ S, C i j ^ 2 := fun i =>
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
        have : C i j = 0 := by
          by_contra h0
          exact hj (hsupp i j h0).2
        rw [this]
        norm_num).symm
    have hcol : ∑ i, ∑ j ∈ S, C i j ^ 2 = ∑ i ∈ S, ∑ j ∈ S, C i j ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
        Finset.sum_eq_zero fun j _ => by
          have : C i j = 0 := by
            by_contra h0
            exact hi (hsupp i j h0).1
          rw [this]
          norm_num).symm
    rw [Finset.sum_congr rfl fun i _ => hrow i, hcol, hSeq, Finset.sum_pair hvu,
      Finset.sum_pair hvu, Finset.sum_pair hvu]
    have hv' : v ∈ S := hv
    have hu' : u ∈ S := hu
    rw [hpat v hv' v hv', hpat v hv' u hu', hpat u hu' v hv', hpat u hu' u hu',
      ite_eq_right (fun h => hvu h.1), ite_eq_right (fun h => hvu h.1),
      ite_eq_right (fun h => hvu h.2), ite_eq_left ⟨rfl, rfl⟩]
    norm_num
  refine ⟨h2, ⟨u, hu, v, hv, hvu, hSeq, hpat⟩, hroot', ?_⟩
  rw [hsq, hroot']
  ring

/-- **The exceptional pair for the second component** (§10.10): a nonclique active part `S` of
the negative side with at most two vertices is the pair, with `Q^2 = Q + 1` and `R_* = 2 - Q`. -/
lemma maximizer_second_exceptional_pair {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (z : Fin n → ℝ)
    (hz : ∀ i, z i < 0 ↔ p.y i < 0) (S : Finset (Fin n))
    (hS : ∀ i, i ∈ S ↔ ∃ j, negativeMask z (endpointDeficit a A) i j = 1)
    (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1)
    (heig : negativeMask z (endpointDeficit a A) *ᵥ w =
      sSup (Set.range (negativeMask_isHermitian z _
        (endpointDeficit_isHermitian a A hA)).eigenvalues) • w)
    (hnon : ∃ i ∈ S, ∃ j ∈ S, negativeMask z (endpointDeficit a A) i j = 0)
    (hcard : S.card ≤ 2) :
    let C := negativeMask z (endpointDeficit a A)
    let Q := sSup (Set.range (negativeMask_isHermitian z _
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    S.card = 2 ∧ (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
      ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) ∧
      Q ^ 2 = Q + 1 ∧ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 = 2 - Q := by
  intro C Q
  have hCeq : C = positiveMask (-z) (endpointDeficit a A) :=
    negativeMask_eq_positiveMask_neg z _
  have hQeq : Q = sSup (Set.range (positiveMask_isHermitian (-z) _
      (endpointDeficit_isHermitian a A hA)).eigenvalues) :=
    top_root_congr hCeq _ _
  have hz' : ∀ i, 0 < (-z) i ↔ 0 < p.flipBottom.y i := fun i => by
    change 0 < -z i ↔ 0 < -p.y i
    rw [neg_pos, neg_pos]
    exact hz i
  have hS' : ∀ i, i ∈ S ↔ ∃ j, positiveMask (-z) (endpointDeficit a A) i j = 1 := by
    intro i
    rw [hS i]
    simp only [← hCeq]
    rfl
  have heig' : positiveMask (-z) (endpointDeficit a A) *ᵥ w =
      sSup (Set.range (positiveMask_isHermitian (-z) _
        (endpointDeficit_isHermitian a A hA)).eigenvalues) • w := by
    rw [← hQeq, ← hCeq]
    exact heig
  have hnon' : ∃ i ∈ S, ∃ j ∈ S, positiveMask (-z) (endpointDeficit a A) i j = 0 := by
    rw [← hCeq]
    exact hnon
  have h := maximizer_exceptional_pair hn a ha A hA hbox hmax p.flipBottom hx (-z) hz' S hS' w
    hw heig' hnon' hcard
  simp only at h
  rw [← hQeq, ← hCeq] at h
  exact h

/-- The missing-loop pattern on `S`, supported on `S × S`, has squared mass `|S|^2 - 1`. -/
lemma missing_loop_mass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ S) (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1)
    (hsupp : ∀ i j, C i j ≠ 0 → i ∈ S ∧ j ∈ S) :
    ∑ i, ∑ j, C i j ^ 2 = (S.card : ℝ) ^ 2 - 1 := by
  have hrow : ∀ i, ∑ j, C i j ^ 2 = ∑ j ∈ S, C i j ^ 2 := fun i =>
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      have : C i j = 0 := by
        by_contra h0
        exact hj (hsupp i j h0).2
      rw [this]
      norm_num).symm
  have hcol : ∑ i, ∑ j ∈ S, C i j ^ 2 = ∑ i ∈ S, ∑ j ∈ S, C i j ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by
        have : C i j = 0 := by
          by_contra h0
          exact hi (hsupp i j h0).1
        rw [this]
        norm_num).symm
  rw [Finset.sum_congr rfl fun i _ => hrow i, hcol]
  have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  have herase : ((S.erase u).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hu, Nat.cast_sub hcard1]
    norm_num
  have hone : ∀ i ∈ S, ∀ j ∈ S, ¬(i = u ∧ j = u) → C i j ^ 2 = 1 := fun i hi j hj h => by
    rw [hS i hi j hj, ite_eq_right h]
    norm_num
  have hinner : ∀ i ∈ S, ∑ j ∈ S, C i j ^ 2 = if i = u then (S.card : ℝ) - 1 else S.card := by
    intro i hi
    split_ifs with hiu
    · rw [← Finset.add_sum_erase S _ hu, hS i hi u hu, ite_eq_left ⟨hiu, rfl⟩,
        Finset.sum_congr rfl fun j hj => hone i hi j (Finset.mem_of_mem_erase hj)
          (fun h => Finset.ne_of_mem_erase hj h.2)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [herase]
      norm_num
    · rw [Finset.sum_congr rfl fun j hj => hone i hi j hj (fun h => hiu h.1)]
      simp
  rw [Finset.sum_congr rfl hinner, ← Finset.add_sum_erase S _ hu, ite_eq_left rfl,
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [herase]
  ring

/-- §10.11: on the missing-loop pattern on three vertices, `Q^2 = 2(Q + 1)` and
`R_* = 8 - Q^2` give `Q^2 R_* = 4`, so `(Q/r)^2 R_* = 4/r^2`. -/
lemma missing_loop_three_error_product (Q R r : ℝ) (hQ : Q ^ 2 = 2 * (Q + 1))
    (hR : R = 8 - Q ^ 2) : Q ^ 2 * R = 4 ∧ (Q / r) ^ 2 * R = 4 / r ^ 2 := by
  have h1 : Q ^ 2 * R = 4 := by
    rw [hR]
    linear_combination (-(Q ^ 2 + 2 * Q - 2)) * hQ
  refine ⟨h1, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, h1]

/-- **§10.11 at a maximizer**: when the second component (the negative side) is the
missing-loop graph on three vertices, `(Q_*/r)^2 R_* = 4/r^2` for every `r`. -/
lemma maximizer_second_missing_loop_three {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (z : Fin n → ℝ) (S : Finset (Fin n))
    (hS : ∀ i, i ∈ S ↔ ∃ j, negativeMask z (endpointDeficit a A) i j = 1) (hcard : S.card = 3)
    (u : Fin n) (hu : u ∈ S)
    (hpat : ∀ i ∈ S, ∀ j ∈ S,
      negativeMask z (endpointDeficit a A) i j = if i = u ∧ j = u then 0 else 1)
    (r : ℝ) :
    let C := negativeMask z (endpointDeficit a A)
    let Q := sSup (Set.range (negativeMask_isHermitian z _
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    Q ^ 2 = ((S.card : ℝ) - 1) * (Q + 1) →
    (Q / r) ^ 2 * (∑ i, ∑ j, C i j ^ 2 - Q ^ 2) = 4 / r ^ 2 := by
  intro C Q hQ
  have hends := maximizer_entries_endpoints hn a ha A hA hbox hmax
  have hbinH : ∀ i j, endpointDeficit a A i j = 0 ∨ endpointDeficit a A i j = 1 :=
    endpointDeficit_binary a ha.2 A hends
  have hbin : ∀ i j, C i j = 0 ∨ C i j = 1 := by
    intro i j
    simp only [C, negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hCH := negativeMask_isHermitian z _ (endpointDeficit_isHermitian a A hA)
  have hsymm : ∀ i j, C i j = C j i := fun i j => (hermitian_entry_symm hCH i j).symm
  obtain ⟨-, hsupp, -⟩ := active_set_facts C hsymm hbin S hS
  have hmass := missing_loop_mass C S u hu hpat hsupp
  rw [hcard] at hmass hQ
  have hQ' : Q ^ 2 = 2 * (Q + 1) := by rw [hQ]; norm_num
  exact (missing_loop_three_error_product Q _ r hQ' (by rw [hmass]; norm_num)).2

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PatternSplit

/-! The first component at a positive-branch maximizer (§§9.1, 9.4): the positive side of the
deficit graph is a threshold graph in the ratios `t_i = |y_i|/x_i`; its active vertices `S` carry
every edge; the degree bound `R_* ≥ |S| - Q_*` and the missing-loop root equation hold; and the
pattern split of §9.1 applies to it. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- §9.4 for a kernel supported on a vertex set `S`: if `C` is symmetric with `0/1` entries, every
nonzero entry lies in rows of `S`, every vertex of `S` has degree at least one, and `w ≥ 0`,
`∑ w > 0`, `C w = Q w`, then `|S| - Q ≤ ∑ C_ij^2 - Q^2`. -/
lemma active_support_perron_trace {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, C i j = C j i) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (S : Finset (Fin n)) (hsupp : ∀ i j, C i j ≠ 0 → i ∈ S)
    (hdeg : ∀ i ∈ S, 1 ≤ ∑ j, C i j) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < ∑ i, w i) (Q : ℝ) (heig : C *ᵥ w = Q • w) :
    (S.card : ℝ) - Q ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 := by
  set deg : Fin n → ℝ := fun i => ∑ j, C i j with hdegdef
  have hsq : ∀ i j, C i j ^ 2 = C i j := by
    intro i j
    rcases hbin i j with h | h <;> simp [h]
  have hC01 : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1 := by
    intro i j
    rcases hbin i j with h | h <;> simp [h]
  have htot : ∑ i, ∑ j, C i j ^ 2 = ∑ i, deg i := by
    simp only [hsq, hdegdef]
  have hzero : ∀ i j, i ∉ S → C i j = 0 := fun i j hi => by
    by_contra h
    exact hi (hsupp i j h)
  have hdeg0 : ∀ j, j ∉ S → deg j = 0 := by
    intro j hj
    simp only [hdegdef]
    exact Finset.sum_eq_zero fun k _ => hzero j k hj
  have he : ∀ i, ∑ j, C i j * w j = Q * w i := by
    intro i
    have := congrFun heig i
    simpa [Matrix.mulVec, dotProduct] using this
  have hcol : ∀ v : Fin n → ℝ, ∑ k, ∑ j, C j k * v j = ∑ k, ∑ j, C k j * v j := by
    intro v
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j k]
  have hwd : ∑ j, w j * deg j = Q * ∑ i, w i := by
    calc ∑ j, w j * deg j = ∑ j, ∑ k, C j k * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hdegdef, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ j, C j k * w j := Finset.sum_comm
      _ = ∑ k, ∑ j, C k j * w j := hcol w
      _ = ∑ k, Q * w k := Finset.sum_congr rfl fun k _ => he k
      _ = Q * ∑ k, w k := (Finset.mul_sum _ _ _).symm
  have hdd : ∑ k, w k * ∑ j, C k j * deg j = Q * ∑ j, w j * deg j := by
    calc ∑ k, w k * ∑ j, C k j * deg j = ∑ j, ∑ k, C j k * w k * deg j := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hsymm j k]
          ring
      _ = ∑ j, (∑ k, C j k * w k) * deg j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ j, Q * w j * deg j := Finset.sum_congr rfl fun j _ => by rw [he j]
      _ = Q * ∑ j, w j * deg j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∑ k, w k * ∑ j, C k j * (deg j - 1) = (Q ^ 2 - Q) * ∑ i, w i := by
    have hsplit : ∀ k, w k * ∑ j, C k j * (deg j - 1) =
        w k * ∑ j, C k j * deg j - w k * deg k := by
      intro k
      rw [hdegdef]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_sub_distrib, hdd, hwd]
    ring
  have hrow : ∀ k, ∑ j, C k j * (deg j - 1) ≤ ∑ j ∈ S, (deg j - 1) := by
    intro k
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
      rw [hsymm k j, hzero j k hj, zero_mul])]
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 : 0 ≤ deg j - 1 := by
      have := hdeg j hj
      simp only [hdegdef]
      linarith
    nlinarith [hC01 k j]
  have hB : ∑ k, w k * ∑ j, C k j * (deg j - 1) ≤ (∑ i, w i) * ∑ j ∈ S, (deg j - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (hw k)
  have hsum1 : ∑ j ∈ S, (deg j - 1) = ∑ i, ∑ j, C i j ^ 2 - S.card := by
    rw [Finset.sum_sub_distrib, htot, Finset.sum_subset (Finset.subset_univ S)
      (fun j _ hj => hdeg0 j hj)]
    simp
  rw [hA, hsum1] at hB
  have : (Q ^ 2 - Q) * ∑ i, w i ≤ (∑ i, ∑ j, C i j ^ 2 - S.card) * ∑ i, w i := by linarith
  have := le_of_mul_le_mul_right this hpos
  linarith

/-- §9.1: the root of `J` with one missing loop on `S`. If `C` agrees with that pattern on `S`,
vanishes off `S × S`, and `C w = Q w` with `w ≠ 0`, `Q > 0`, then `Q^2 = (|S| - 1)(Q + 1)`. -/
lemma missing_loop_root {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ S) (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1)
    (hsupp : ∀ i j, C i j ≠ 0 → i ∈ S ∧ j ∈ S) (w : Fin n → ℝ) (hw : w ≠ 0) (Q : ℝ)
    (hQ : 0 < Q) (heig : C *ᵥ w = Q • w) : Q ^ 2 = ((S.card : ℝ) - 1) * (Q + 1) := by
  have he : ∀ i, ∑ j, C i j * w j = Q * w i := by
    intro i
    have := congrFun heig i
    simpa [Matrix.mulVec, dotProduct] using this
  have hrowS : ∀ i, ∑ j, C i j * w j = ∑ j ∈ S, C i j * w j := by
    intro i
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    have : C i j = 0 := by
      by_contra h
      exact hj (hsupp i j h).2
    rw [this, zero_mul]
  have hout : ∀ i, i ∉ S → w i = 0 := by
    intro i hi
    have h := he i
    have hz : ∀ j, C i j * w j = 0 := fun j => by
      have : C i j = 0 := by
        by_contra h'
        exact hi (hsupp i j h').1
      rw [this, zero_mul]
    rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_const_zero] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact absurd h1 hQ.ne'
    · exact h1
  set E := ∑ i ∈ S.erase u, w i with hEdef
  have hother : ∀ i ∈ S.erase u, Q * w i = w u + E := by
    intro i hi
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    have hiS := Finset.mem_of_mem_erase hi
    rw [← he i, hrowS i, ← Finset.add_sum_erase S _ hu, hS i hiS u hu,
      ite_eq_right (fun h => hiu h.1), one_mul, hEdef]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hS i hiS j (Finset.mem_of_mem_erase hj), ite_eq_right (fun h => hiu h.1), one_mul]
  have hu' : Q * w u = E := by
    rw [← he u, hrowS u, ← Finset.add_sum_erase S _ hu, hS u hu u hu]
    simp only [and_self, ite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hju : j ≠ u := Finset.ne_of_mem_erase hj
    rw [hS u hu j (Finset.mem_of_mem_erase hj), ite_eq_right (fun h => hju h.2), one_mul]
  have hcard : ((S.erase u).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩)]
    simp
  have hE1 : Q * E = ((S.card : ℝ) - 1) * (w u + E) := by
    rw [hEdef, Finset.mul_sum, Finset.sum_congr rfl hother, Finset.sum_const, nsmul_eq_mul, hcard]
  have hE0 : E ≠ 0 := by
    intro hE
    have hwu : w u = 0 := by
      rw [hE] at hu'
      rcases mul_eq_zero.mp hu' with h | h
      · exact absurd h hQ.ne'
      · exact h
    apply hw
    funext i
    by_cases hi : i ∈ S
    · by_cases hiu : i = u
      · rw [hiu, hwu]
        rfl
      · have h := hother i (Finset.mem_erase.mpr ⟨hiu, hi⟩)
        rw [hwu, hE, add_zero] at h
        rcases mul_eq_zero.mp h with h1 | h1
        · exact absurd h1 hQ.ne'
        · exact h1
    · exact hout i hi
  have key : Q ^ 2 * E = ((S.card : ℝ) - 1) * (Q + 1) * E := by
    calc Q ^ 2 * E = Q * (Q * E) := by ring
      _ = Q * (((S.card : ℝ) - 1) * (w u + E)) := by rw [hE1]
      _ = ((S.card : ℝ) - 1) * (Q * w u + Q * E) := by ring
      _ = ((S.card : ℝ) - 1) * (E + Q * E) := by rw [hu']
      _ = ((S.card : ℝ) - 1) * (Q + 1) * E := by ring
  exact mul_right_cancel₀ hE0 key

/-- §§6.2, 9.1 at a maximizer with `x > 0`: on the positive side of the bottom vector (`z` has the
signs of `y`), the masked deficit graph `C` is symmetric with `0/1` entries, and between positive
vertices `C_ij = 1 ↔ 1 < t_i t_j` for `t_i = |y_i|/x_i`. -/
lemma maximizer_positive_side_threshold {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < z i ↔ 0 < p.y i) :
    (∀ i j, positiveMask z (endpointDeficit a A) i j = 0 ∨
      positiveMask z (endpointDeficit a A) i j = 1) ∧
    (∀ i j, positiveMask z (endpointDeficit a A) i j = positiveMask z (endpointDeficit a A) j i) ∧
    (∀ i j, positiveMask z (endpointDeficit a A) i j ≠ 0 → 0 < z i ∧ 0 < z j) ∧
    ∀ i j, 0 < z i → 0 < z j → (positiveMask z (endpointDeficit a A) i j = 1 ↔
      1 < (|p.y i| / p.x i) * (|p.y j| / p.x j)) := by
  have hends := maximizer_entries_endpoints hn a ha A hA hbox hmax
  have hbin := endpointDeficit_binary a ha.2 A hends
  have hH := endpointDeficit_isHermitian a A hA
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i j hi hj => ?_⟩
  · simp only [positiveMask]
    split_ifs
    · exact hbin i j
    · exact Or.inl rfl
  · exact (hermitian_entry_symm (positiveMask_isHermitian z _ hH) i j).symm
  · simp only [positiveMask] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h
  · simp only [positiveMask, hi, hj, and_self, ite_true]
    have hy : 0 < p.y i * p.y j := mul_pos ((hz i).mp hi) ((hz j).mp hj)
    rw [ratio_threshold_iff _ _ _ _ (hx i) (hx j) hy,
      ← maximizer_lower_endpoint_iff a ha.2 A hA hbox hmax p i j]
    constructor
    · intro h
      rcases hends i j with h' | h'
      · exact h'
      · rw [endpointDeficit_of_high h'] at h
        norm_num at h
    · intro h
      exact endpointDeficit_of_low ha.2 h

/-- The active set `S` of a symmetric `0/1` kernel: the vertices with a neighbour. Every vertex of
it has a neighbour in it, has degree at least one, and every nonzero entry lies in `S × S`. -/
lemma active_set_facts {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, C i j = C j i) (hbin : ∀ i j, C i j = 0 ∨ C i j = 1)
    (S : Finset (Fin n)) (hS : ∀ i, i ∈ S ↔ ∃ j, C i j = 1) :
    (∀ i ∈ S, ∃ j ∈ S, C i j = 1) ∧ (∀ i j, C i j ≠ 0 → i ∈ S ∧ j ∈ S) ∧
      (∀ i ∈ S, 1 ≤ ∑ j, C i j) := by
  have hnn : ∀ i j, 0 ≤ C i j := fun i j => by rcases hbin i j with h | h <;> simp [h]
  refine ⟨fun i hi => ?_, fun i j h => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj⟩ := (hS i).mp hi
    exact ⟨j, (hS j).mpr ⟨i, by rw [hsymm]; exact hj⟩, hj⟩
  · have h1 : C i j = 1 := (hbin i j).resolve_left h
    exact ⟨(hS i).mpr ⟨j, h1⟩, (hS j).mpr ⟨i, by rw [hsymm]; exact h1⟩⟩
  · obtain ⟨j, hj⟩ := (hS i).mp hi
    rw [← hj]
    exact Finset.single_le_sum (fun k _ => hnn i k) (Finset.mem_univ j)

/-- A looped vertex makes the top eigenvalue at least one. -/
lemma one_le_top_of_loop {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsHermitian) (v : Fin n)
    (hv : C v v = 1) : 1 ≤ sSup (Set.range hC.eigenvalues) := by
  have h := quadratic_le_of_eigenvalues_le C hC (sSup (Set.range hC.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) (Pi.single v 1)
  have hq : Pi.single v (1 : ℝ) ⬝ᵥ (C *ᵥ Pi.single v 1) = C v v := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hn : Pi.single v (1 : ℝ) ⬝ᵥ Pi.single v 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [hq, hn, hv, mul_one] at h
  exact h

/-- **The §9.1 inputs at a maximizer.** Let `C` be the positive side of the deficit graph
(`z` has the signs of `y`, `x > 0`), `S` its active vertices, `w ≥ 0` a unit top eigenvector with
root `Q`, and `R_* = ∑ C_ij^2 - Q^2`. If `C` is not a clique on `S`, then `R_* ≥ |S| - Q`
(§9.4); `R_* ≥ 15/16` or `C` is `J` with one missing loop on `S` and `Q^2 = (|S|-1)(Q+1)`
(§9.1); `R_* ≥ 5/8` when `|S| ≥ 4`; and `R_* > 1/2` when `|S| ≥ 3`. -/
lemma maximizer_first_component_inputs {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < z i ↔ 0 < p.y i) (S : Finset (Fin n))
    (hS : ∀ i, i ∈ S ↔ ∃ j, positiveMask z (endpointDeficit a A) i j = 1)
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : w ⬝ᵥ w = 1)
    (heig : positiveMask z (endpointDeficit a A) *ᵥ w =
      sSup (Set.range (positiveMask_isHermitian z _
        (endpointDeficit_isHermitian a A hA)).eigenvalues) • w)
    (hnon : ∃ i ∈ S, ∃ j ∈ S, positiveMask z (endpointDeficit a A) i j = 0) :
    let C := positiveMask z (endpointDeficit a A)
    let Q := sSup (Set.range (positiveMask_isHermitian z _
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    (S.card : ℝ) - Q ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 ∧
      (15 / 16 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2 ∨
        ∃ u ∈ S, (∀ i ∈ S, ∀ j ∈ S, C i j = if i = u ∧ j = u then 0 else 1) ∧
          Q ^ 2 = ((S.card : ℝ) - 1) * (Q + 1)) ∧
      (4 ≤ S.card → 5 / 8 ≤ ∑ i, ∑ j, C i j ^ 2 - Q ^ 2) ∧
      (3 ≤ S.card → 1 / 2 < ∑ i, ∑ j, C i j ^ 2 - Q ^ 2) := by
  intro C Q
  obtain ⟨hbin, hsymm, hpos, hthr⟩ : (∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∀ i j, C i j = C j i) ∧
      (∀ i j, C i j ≠ 0 → 0 < z i ∧ 0 < z j) ∧
      ∀ i j, 0 < z i → 0 < z j → (C i j = 1 ↔ 1 < (|p.y i| / p.x i) * (|p.y j| / p.x j)) :=
    maximizer_positive_side_threshold hn a ha A hA hbox hmax p hx z hz
  have hS' : ∀ i, i ∈ S ↔ ∃ j, C i j = 1 := hS
  have heig' : C *ᵥ w = Q • w := heig
  have hnon' : ∃ i ∈ S, ∃ j ∈ S, C i j = 0 := hnon
  clear hS heig hnon
  obtain ⟨hact, hsupp, hdeg⟩ := active_set_facts C hsymm hbin S hS'
  have hnn : ∀ i j, 0 ≤ C i j := fun i j => by
    rcases hbin i j with h | h <;> linarith
  have hSpos : ∀ i ∈ S, 0 < z i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS' i).mp hi
    exact (hpos i j (by rw [hj]; norm_num)).1
  set t : Fin n → ℝ := fun i => |p.y i| / p.x i with htdef
  have ht : ∀ i ∈ S, 0 ≤ t i := fun i _ => div_nonneg (abs_nonneg _) (hx i).le
  have hthrS : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j :=
    fun i hi j hj => hthr i j (hSpos i hi) (hSpos j hj)
  have hwsum : 0 < ∑ i, w i := by
    have hle : ∀ i, w i ^ 2 ≤ w i := by
      intro i
      have h1 : w i ^ 2 ≤ 1 := by
        rw [← hw]
        simp only [dotProduct, ← sq]
        exact Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      nlinarith [hw0 i]
    have h1 : ∑ i, w i ^ 2 = 1 := by rw [← hw]; simp [dotProduct, sq]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
    linarith
  have hdegb := active_support_perron_trace C (fun i j => hsymm i j) hbin S
    (fun i j h => (hsupp i j h).1) hdeg w hw0 hwsum Q heig'
  refine ⟨hdegb, ?_,
    fun h4 => nonclique_error_four C hnn hbin w hw Q heig' S t ht hthrS hact hnon' h4,
    fun h3 => nonclique_error_three C hnn hbin w hw Q heig' S t ht hthrS hact hnon' h3⟩
  rcases nonclique_pattern_split C hnn hbin w hw Q heig' S t ht hthrS hact hnon' with
    h | ⟨u, hu, hpat⟩
  · exact Or.inl h
  · right
    refine ⟨u, hu, hpat, ?_⟩
    -- a looped vertex exists: `u` has a neighbour `v ≠ u`, and `v` is looped
    obtain ⟨v, hv, hv1⟩ := hact u hu
    have hvu : v ≠ u := by
      intro h
      rw [h, hpat u hu u hu] at hv1
      simp at hv1
    have hvv : C v v = 1 := by rw [hpat v hv v hv, ite_eq_right (fun h => hvu h.1)]
    have hQ1 := one_le_top_of_loop C (positiveMask_isHermitian z _
      (endpointDeficit_isHermitian a A hA)) v hvv
    have hwne : w ≠ 0 := by
      intro h
      rw [h] at hw
      simp at hw
    exact missing_loop_root C S u hu hpat hsupp w hwne Q (by linarith) heig'

end NLA.SP08.Proof

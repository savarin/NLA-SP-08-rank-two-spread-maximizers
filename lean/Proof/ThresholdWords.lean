/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordExchange

/-! A finite isolated/universal word for a nonnegative product-threshold graph (§6.2). -/

@[expose] public section

namespace NLA.SP08.Proof

lemma threshold_extreme_vertex {n : ℕ} (r : Fin n → ℝ) (s : Finset (Fin n))
    (hs : s.Nonempty) (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∃ v ∈ s, (∀ j ∈ s, r v * r j ≤ 1) ∨ (∀ j ∈ s, 1 < r v * r j) := by
  obtain ⟨imin, hmin, hlo⟩ := Finset.exists_min_image s r hs
  obtain ⟨imax, hmax, hhi⟩ := Finset.exists_max_image s r hs
  by_cases hprod : r imin * r imax ≤ 1
  · refine ⟨imin, hmin, Or.inl ?_⟩
    intro j hj
    exact le_trans (mul_le_mul_of_nonneg_left (hhi j hj) (hr imin hmin)) hprod
  · refine ⟨imax, hmax, Or.inr ?_⟩
    intro j hj
    have h := mul_le_mul_of_nonneg_left (hlo j hj) (hr imax hmax)
    nlinarith [lt_of_not_ge hprod]

/-- The head is the last vertex added; it is universal or isolated against all earlier vertices. -/
def wordEdge {n : ℕ} : List (Fin n × RunKind) → Fin n → Fin n → Prop
  | [], _, _ => False
  | (v, kind) :: rest, i, j =>
      if i = v ∨ j = v then kind = .universal else wordEdge rest i j

def RealizesThresholdWord {n : ℕ} (r : Fin n → ℝ) (s : Finset (Fin n))
    (word : List (Fin n × RunKind)) : Prop :=
  (word.map Prod.fst).Nodup ∧
    (∀ i, i ∈ word.map Prod.fst ↔ i ∈ s) ∧
    ∀ i ∈ s, ∀ j ∈ s, wordEdge word i j ↔ 1 < r i * r j

lemma threshold_word_prepend {n : ℕ} (r : Fin n → ℝ) (s : Finset (Fin n))
    (v : Fin n) (hv : v ∈ s) (kind : RunKind) (word : List (Fin n × RunKind))
    (hword : RealizesThresholdWord r (s.erase v) word)
    (huniform : ∀ j ∈ s, (kind = .universal ↔ 1 < r v * r j)) :
    RealizesThresholdWord r s ((v, kind) :: word) := by
  rcases hword with ⟨hnd, hmem, hedge⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨by rw [hmem]; exact Finset.notMem_erase v s, hnd⟩
  · intro i
    simp only [List.map_cons, List.mem_cons, hmem, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hi⟩)
      · exact hv
      · exact hi
    · intro hi
      by_cases hiv : i = v
      · exact Or.inl hiv
      · exact Or.inr ⟨hiv, hi⟩
  · intro i hi j hj
    change (if i = v ∨ j = v then kind = .universal else wordEdge word i j) ↔ _
    by_cases hiv : i = v
    · subst i
      simp only [true_or, ite_true]
      exact huniform j hj
    · by_cases hjv : j = v
      · subst j
        simp only [or_true, ite_true]
        simpa only [mul_comm] using huniform i hi
      · simp only [hiv, hjv, or_self, ite_false]
        exact hedge i (Finset.mem_erase.mpr ⟨hiv, hi⟩) j (Finset.mem_erase.mpr ⟨hjv, hj⟩)

lemma threshold_word_representation {n : ℕ} (r : Fin n → ℝ) (s : Finset (Fin n))
    (hr : ∀ i ∈ s, 0 ≤ r i) : ∃ word, RealizesThresholdWord r s word := by
  revert hr
  refine Finset.strongInductionOn s ?_
  intro s ih hr
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv, hvkind⟩ := threshold_extreme_vertex r s hs hr
    obtain ⟨word, hword⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
      (fun i hi => hr i (Finset.mem_of_mem_erase hi))
    rcases hvkind with hiso | huni
    · refine ⟨(v, .isolate) :: word, threshold_word_prepend r s v hv .isolate word hword ?_⟩
      intro j hj
      constructor
      · intro h
        cases h
      · intro h
        exact False.elim ((not_lt_of_ge (hiso j hj)) h)
    · refine ⟨(v, .universal) :: word, threshold_word_prepend r s v hv .universal word hword ?_⟩
      intro j hj
      exact iff_of_true rfl (huni j hj)
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    exact ⟨[], by simp [RealizesThresholdWord]⟩

end NLA.SP08.Proof

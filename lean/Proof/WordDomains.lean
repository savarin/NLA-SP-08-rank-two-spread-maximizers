/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordExchange

/-! Feasibility and positivity through finite run suffixes (§7.1). -/

@[expose] public section

namespace NLA.SP08.Proof

noncomputable def wordMass (runs : List (RunKind × ℝ)) : ℝ := (runs.map Prod.snd).sum

lemma wordMass_nonneg (runs : List (RunKind × ℝ)) (ht : ∀ r ∈ runs, 0 ≤ r.2) :
    0 ≤ wordMass runs := by
  apply List.sum_nonneg
  intro t hmem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
  exact ht r hr

lemma word_feasible_lower (runs : List (RunKind × ℝ)) (ht : ∀ r ∈ runs, 0 ≤ r.2)
    (z x y : ℝ) (hz : 0 ≤ z) (hxy : x ≤ y) (hy : WordFeasible runs z y) :
    WordFeasible runs z x ∧ wordValue runs z x ≤ wordValue runs z y := by
  induction runs generalizing x y with
  | nil => exact ⟨trivial, hxy⟩
  | cons r runs ih =>
      rcases r with ⟨kind, t⟩
      have ht0 := ht (kind, t) (by simp)
      have hx : RunFeasible kind t z x := by
        cases kind with
        | isolate => exact Or.inl rfl
        | universal =>
            apply Or.inr
            have hden := hy.1.resolve_left (by decide)
            have hm := mul_le_mul_of_nonneg_left hxy (mul_nonneg hz ht0)
            linarith
      have hmono := runValue_mono kind t z x y hxy hx hy.1
      have htail := ih (fun q hq => ht q (by simp [hq]))
        (runValue kind t z x) (runValue kind t z y) hmono hy.2
      exact ⟨⟨hx, htail.1⟩, htail.2⟩

lemma negative_run_bounds (kind : RunKind) (eta t x : ℝ) (heta : 0 ≤ eta)
    (ht : 0 ≤ t) (hx : 0 < x ∧ x ≤ 1) :
    RunFeasible kind t (-eta) x ∧ x - eta * t ≤ runValue kind t (-eta) x ∧
      runValue kind t (-eta) x ≤ x := by
  cases kind with
  | isolate =>
      exact ⟨Or.inl rfl, by dsimp [runValue]; linarith, by dsimp [runValue]; nlinarith⟩
  | universal =>
      have hcoef := mul_nonneg heta ht
      have hden : 0 < 1 - -eta * t * x := by nlinarith
      refine ⟨Or.inr hden, ?_, ?_⟩
      · change x - eta * t ≤ x / (1 - -eta * t * x)
        apply (le_div_iff₀ hden).mpr
        have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
        have h1 := mul_nonneg hcoef (sub_nonneg.mpr hsq)
        have h2 := mul_nonneg (sq_nonneg (eta * t)) hx.1.le
        nlinarith
      · change x / (1 - -eta * t * x) ≤ x
        apply (div_le_iff₀ hden).mpr
        nlinarith [mul_nonneg hcoef (sq_nonneg x)]

lemma word_negative_domain (runs : List (RunKind × ℝ)) (ht : ∀ r ∈ runs, 0 ≤ r.2)
    (eta x : ℝ) (heta : 0 ≤ eta) (hx : x ≤ 1) (hbudget : eta * wordMass runs < x) :
    WordFeasible runs (-eta) x ∧
      x - eta * wordMass runs ≤ wordValue runs (-eta) x ∧ wordValue runs (-eta) x ≤ x := by
  induction runs generalizing x with
  | nil =>
      simp only [wordMass, List.map_nil, List.sum_nil, mul_zero] at hbudget ⊢
      exact ⟨trivial, by simp [wordValue], le_rfl⟩
  | cons r runs ih =>
      rcases r with ⟨kind, t⟩
      have ht0 := ht (kind, t) (by simp)
      have httail : ∀ q ∈ runs, 0 ≤ q.2 := fun q hq => ht q (by simp [hq])
      have hmass : wordMass ((kind, t) :: runs) = t + wordMass runs := rfl
      have hm := wordMass_nonneg runs httail
      have hxpos : 0 < x := by
        have hnonneg := mul_nonneg heta (wordMass_nonneg ((kind, t) :: runs) ht)
        linarith
      have hrun := negative_run_bounds kind eta t x heta ht0 ⟨hxpos, hx⟩
      have hnextbudget : eta * wordMass runs < runValue kind t (-eta) x := by
        rw [hmass] at hbudget
        nlinarith [hrun.2.1]
      have htail := ih httail (runValue kind t (-eta) x) (hrun.2.2.trans hx) hnextbudget
      refine ⟨⟨hrun.1, htail.1⟩, ?_, htail.2.2.trans hrun.2.2⟩
      rw [hmass]
      change x - eta * (t + wordMass runs) ≤ wordValue runs (-eta) (runValue kind t (-eta) x)
      linarith [hrun.2.1, htail.2.1]

lemma word_negative_value_pos (runs : List (RunKind × ℝ)) (ht : ∀ r ∈ runs, 0 ≤ r.2)
    (eta : ℝ) (heta : 0 ≤ eta) (hbudget : eta * wordMass runs < 1) :
    WordFeasible runs (-eta) 1 ∧ 0 < wordValue runs (-eta) 1 ∧ wordValue runs (-eta) 1 ≤ 1 := by
  have h := word_negative_domain runs ht eta 1 heta le_rfl hbudget
  exact ⟨h.1, by linarith [h.2.1], h.2.2⟩

end NLA.SP08.Proof

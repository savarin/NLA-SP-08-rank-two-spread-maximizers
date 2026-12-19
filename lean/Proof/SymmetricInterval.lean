/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignConjugation
public import Proof.ThreeVertexLoss
public import Proof.RankTwoTrace
public import Proof.Main

/-! The symmetric interval in expanded review §1.4. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma symmetric_obstruction_impossible {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval (-1) A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B → spread B hB ≤ spread A hA)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : A i i = 1) (hj : A j j = 1) (heij : A i j = 1) (heik : A i k = 1)
    (hejk : A j k = -1) (hk : A k k = 1 ∨ A k k = -1) : False := by
  have hspread := maximizer_spread_gt_order hn (-1) (by norm_num) A hA hmax
  have hpos : 0 < spread A hA := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  obtain ⟨p⟩ := extremePair_exists (by omega : 0 < n) A hA hpos
  have hsign := maximizer_extreme_signs hn (-1) (by norm_num) A hA hbox hmax p
  have hloss := obstruction_spread_loss A hA p hsign.1.le i j k hij hik hjk
    hi hj heij heik hejk hk
  have hnorm := frobeniusSq_le_order_sq A hbox
  have hbench := symmetric_maximizer_benchmark hn A hA hmax
  nlinarith

lemma symmetric_rows_proportional {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval (-1) A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B → spread B hB ≤ spread A hA)
    (i j : Fin n) (hdiag : A i i = A j j) : ∀ k, A j k = A i i * A i j * A i k := by
  classical
  have hsign := maximizer_entries_endpoints hn (-1) (by norm_num) A hA hbox hmax
  have hsym (p q : Fin n) : A q p = A p q := by
    have h := congrFun (congrFun hA.eq p) q
    simpa [Matrix.conjTranspose_apply] using h
  intro k
  by_contra hne
  have hij : i ≠ j := by
    intro heq
    subst j
    rcases hsign i i with h | h <;> simp [h] at hne
  have hik : i ≠ k := by
    intro heq
    subst k
    rw [hsym i j] at hne
    rcases hsign i i with h | h <;> simp [h] at hne
  have hjk : j ≠ k := by
    intro heq
    subst k
    rw [← hdiag] at hne
    rcases hsign i j with h | h <;> simp [h] at hne
  let d : Fin n → ℝ := fun p =>
    if p = i then 1 else if p = j then A i i * A i j
    else if p = k then A i i * A i k else 1
  have hs : A i i = 1 ∨ A i i = -1 := (hsign i i).symm
  have hd (p : Fin n) : d p = 1 ∨ d p = -1 := by
    dsimp [d]
    split_ifs
    · exact Or.inl rfl
    · rcases hs with hs | hs <;> rcases hsign i j with he | he <;> simp [hs, he]
    · rcases hs with hs | hs <;> rcases hsign i k with he | he <;> simp [hs, he]
    · exact Or.inl rfl
  have hspread := maximizer_spread_gt_order hn (-1) (by norm_num) A hA hmax
  have hpos : 0 < spread A hA := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  obtain ⟨p⟩ := extremePair_exists (by omega : 0 < n) A hA hpos
  let C := signConjugate A (A i i) d
  obtain ⟨hC, hCbox, _, hCmax⟩ := signConjugate_maximizer A hA hbox hmax p (A i i) hs d hd
  have hdi : d i = 1 := by simp [d]
  have hdj : d j = A i i * A i j := by simp [d, Ne.symm hij]
  have hdk : d k = A i i * A i k := by simp [d, Ne.symm hik, Ne.symm hjk]
  have hpattern : C i i = 1 ∧ C j j = 1 ∧ C i j = 1 ∧ C i k = 1 ∧ C j k = -1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change A i i * d i * d i * A i i = 1
      rw [hdi]
      rcases hsign i i with h | h <;> norm_num [h]
    · change A i i * d j * d j * A j j = 1
      rw [hdj, ← hdiag]
      rcases hsign i i with hs | hs <;> rcases hsign i j with ht | ht <;> norm_num [hs, ht]
    · change A i i * d i * d j * A i j = 1
      rw [hdi, hdj]
      rcases hsign i i with hs | hs <;> rcases hsign i j with ht | ht <;> norm_num [hs, ht]
    · change A i i * d i * d k * A i k = 1
      rw [hdi, hdk]
      rcases hsign i i with hs | hs <;> rcases hsign i k with hu | hu <;> norm_num [hs, hu]
    · change A i i * d j * d k * A j k = -1
      rw [hdj, hdk]
      rcases hsign i i with hs | hs <;> rcases hsign i j with ht | ht <;>
        rcases hsign i k with hu | hu <;> rcases hsign j k with hv | hv <;>
        (first
          | (exfalso; apply hne; norm_num [hs, ht, hu, hv]; done)
          | norm_num [hs, ht, hu, hv])
  have hk : C k k = 1 ∨ C k k = -1 :=
    (maximizer_entries_endpoints hn (-1) (by norm_num) C hC hCbox hCmax k k).symm
  exact symmetric_obstruction_impossible hn C hC hCbox hCmax i j k hij hik hjk
    hpattern.1 hpattern.2.1 hpattern.2.2.1 hpattern.2.2.2.1 hpattern.2.2.2.2 hk

lemma symmetric_maximizer_rank_le_two {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval (-1) A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B → spread B hB ≤ spread A hA) : A.rank ≤ 2 := by
  have hsign := maximizer_entries_endpoints hn (-1) (by norm_num) A hA hbox hmax
  exact sign_rows_rank_le_two (by omega : 0 < n) A (fun i => hsign i i)
    (symmetric_rows_proportional hn A hA hbox hmax)

lemma symmetric_maximizer_upper_bound {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval (-1) A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B → spread B hB ≤ spread A hA) :
    spread A hA ^ 2 ≤ maxSpreadSq n (-1) := by
  have hspread := maximizer_spread_gt_order hn (-1) (by norm_num) A hA hmax
  have hpos : 0 < spread A hA := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  obtain ⟨p⟩ := extremePair_exists (by omega : 0 < n) A hA hpos
  have hsign := maximizer_entries_endpoints hn (-1) (by norm_num) A hA hbox hmax
  have hrank := symmetric_maximizer_rank_le_two hn A hA hbox hmax
  obtain ⟨hl, hu⟩ := maximizer_extreme_signs hn (-1) (by norm_num) A hA hbox hmax p
  have htrace := sign_trace_rounding_loss A (fun i => hsign i i)
  have hsp := spread_sq_le_trace_loss (by omega : 0 < n) A hA p hrank hl hu
  have hnorm := frobeniusSq_le_order_sq A hbox
  norm_num [maxSpreadSq]
  nlinarith

lemma symmetric_interval_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval (-1) A) :
    spread A hA ^ 2 ≤ maxSpreadSq n (-1) := by
  obtain ⟨B, hB, hBbox, _, hmax⟩ :=
    endpoint_maximizer_exists n (by omega) (-1) (by norm_num)
  have hBbound := symmetric_maximizer_upper_bound hn B hB hBbox hmax
  have hle := hmax A hA hbox
  have hA0 := spread_nonneg (by omega : 0 < n) A hA
  have hB0 := spread_nonneg (by omega : 0 < n) B hB
  nlinarith

lemma symmetric_rank_two_maximizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval (-1) B ∧ B.rank = 2 ∧
      (∀ i j, B i j = -1 ∨ B i j = 1) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
        EntriesInInterval (-1) A → spread A hA ≤ spread B hB := by
  exact rank_two_maximizer_of_upper_bound n hn (-1) (by norm_num) (symmetric_interval_bound n hn)

end NLA.SP08.Proof

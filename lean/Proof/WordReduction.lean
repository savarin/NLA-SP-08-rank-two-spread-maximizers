/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordExchangeStep
public import Proof.WordDomains
public import Proof.CliquePressure

/-! The finite run induction of the word lemma (§7.1): every feasible word reduces to at most
two runs with the same mass, the same value at `z = 1` and no larger value at `z = -eta`. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma runValue_zero (k : RunKind) (z y : ℝ) : runValue k 0 z y = y := by
  cases k <;> simp [runValue]

lemma runFeasible_zero (k : RunKind) (z y : ℝ) : RunFeasible k 0 z y := by
  cases k
  · exact Or.inl rfl
  · exact Or.inr (by simp)

lemma runValue_merge (k : RunKind) (s t z y : ℝ) (h : k = .isolate ∨ 0 < 1 - z * s * y) :
    runValue k t z (runValue k s z y) = runValue k (s + t) z y := by
  cases k with
  | isolate => simp only [runValue]; ring
  | universal =>
      have h' : 0 < 1 - z * s * y := h.resolve_left (by decide)
      simp only [runValue]
      have hne : 1 - z * s * y ≠ 0 := h'.ne'
      have e : 1 - z * t * (y / (1 - z * s * y)) = (1 - z * (s + t) * y) / (1 - z * s * y) := by
        rw [eq_div_iff hne]
        have hc := div_mul_cancel₀ y hne
        linear_combination (-(z * t)) * hc
      rw [e, div_div_div_cancel_right₀ hne]

lemma runFeasible_merge (k : RunKind) (s t z y : ℝ) (hs : RunFeasible k s z y)
    (ht : RunFeasible k t z (runValue k s z y)) :
    RunFeasible k (s + t) z y ∧ (k = .isolate ∨ 0 < 1 - z * s * y) := by
  cases k with
  | isolate => exact ⟨Or.inl rfl, Or.inl rfl⟩
  | universal =>
      have hs' : 0 < 1 - z * s * y := hs.resolve_left (by decide)
      have ht' : 0 < 1 - z * t * (y / (1 - z * s * y)) := ht.resolve_left (by decide)
      refine ⟨Or.inr ?_, Or.inr hs'⟩
      have e : 1 - z * (s + t) * y = (1 - z * s * y) * (1 - z * t * (y / (1 - z * s * y))) := by
        field_simp; ring
      rw [e]; exact mul_pos hs' ht'

lemma wordMass_cons (r : RunKind × ℝ) (rest : List (RunKind × ℝ)) :
    wordMass (r :: rest) = r.2 + wordMass rest := by
  simp [wordMass]

lemma wordValue_append (P Q : List (RunKind × ℝ)) (z y : ℝ) :
    wordValue (P ++ Q) z y = wordValue Q z (wordValue P z y) := by
  induction P generalizing y with
  | nil => rfl
  | cons r P ih =>
      rcases r with ⟨k, t⟩
      exact ih _

lemma wordFeasible_append (P Q : List (RunKind × ℝ)) (z y : ℝ) :
    WordFeasible (P ++ Q) z y ↔ WordFeasible P z y ∧ WordFeasible Q z (wordValue P z y) := by
  induction P generalizing y with
  | nil => simp [WordFeasible, wordValue]
  | cons r P ih =>
      rcases r with ⟨k, t⟩
      change RunFeasible k t z y ∧ WordFeasible (P ++ Q) z (runValue k t z y) ↔
        (RunFeasible k t z y ∧ WordFeasible P z (runValue k t z y)) ∧
          WordFeasible Q z (wordValue P z (runValue k t z y))
      rw [ih]
      tauto

lemma wordMass_append (P Q : List (RunKind × ℝ)) :
    wordMass (P ++ Q) = wordMass P + wordMass Q := by
  simp [wordMass]

/-- Replacing a prefix by one of the same mass, the same value at `z = 1` and no larger value at
`z = -eta` keeps every hypothesis of the reduction and does not raise the value at `z = -eta`. -/
lemma replace_prefix (eta : ℝ) (heta : 0 ≤ eta) (P P' rest : List (RunKind × ℝ))
    (hPnn : ∀ r ∈ P, 0 ≤ r.2) (hP'nn : ∀ r ∈ P', 0 ≤ r.2) (hrnn : ∀ r ∈ rest, 0 ≤ r.2)
    (hmass : wordMass P' = wordMass P) (hf : WordFeasible (P ++ rest) 1 1)
    (hb : eta * wordMass (P ++ rest) < 1) (hf' : WordFeasible P' 1 1)
    (h1 : wordValue P' 1 1 = wordValue P 1 1)
    (heta' : wordValue P' (-eta) 1 ≤ wordValue P (-eta) 1) :
    (∀ r ∈ P' ++ rest, 0 ≤ r.2) ∧ wordMass (P' ++ rest) = wordMass (P ++ rest) ∧
      WordFeasible (P' ++ rest) 1 1 ∧ wordValue (P' ++ rest) 1 1 = wordValue (P ++ rest) 1 1 ∧
      wordValue (P' ++ rest) (-eta) 1 ≤ wordValue (P ++ rest) (-eta) 1 := by
  have hm := wordMass_nonneg rest hrnn
  have hmP := wordMass_nonneg P hPnn
  rw [wordMass_append] at hb
  refine ⟨?_, by rw [wordMass_append, wordMass_append, hmass], ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hP'nn r h
    · exact hrnn r h
  · rw [wordFeasible_append] at hf ⊢
    exact ⟨hf', by rw [h1]; exact hf.2⟩
  · rw [wordValue_append, wordValue_append, h1]
  · rw [wordValue_append, wordValue_append]
    have hbP : eta * wordMass P < 1 := by nlinarith
    have hbP' : eta * wordMass P' < 1 := by rw [hmass]; exact hbP
    obtain ⟨-, hlo, hhi⟩ := word_negative_domain P hPnn eta 1 heta le_rfl hbP
    obtain ⟨-, hlo', hhi'⟩ := word_negative_domain P' hP'nn eta 1 heta le_rfl hbP'
    rw [hmass] at hlo'
    have hx : eta * wordMass rest < wordValue P (-eta) 1 := by nlinarith
    have hx' : eta * wordMass rest < wordValue P' (-eta) 1 := by nlinarith
    exact wordValue_mono rest (-eta) _ _ heta'
      (word_negative_domain rest hrnn eta _ heta hhi' hx').1
      (word_negative_domain rest hrnn eta _ heta hhi hx).1

/-- A zero run or two equal neighbours among the first three runs can be removed without changing
the mass, feasibility, or the values at `z = 1` and `z = -eta`. -/
lemma word_shorten (eta : ℝ) (heta : 0 ≤ eta) (k1 k2 k3 : RunKind) (t1 t2 t3 : ℝ)
    (rest : List (RunKind × ℝ))
    (hnn : ∀ r ∈ (k1, t1) :: (k2, t2) :: (k3, t3) :: rest, 0 ≤ r.2)
    (hf : WordFeasible ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) 1 1)
    (hb : eta * wordMass ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) < 1)
    (hred : t1 = 0 ∨ t2 = 0 ∨ t3 = 0 ∨ k1 = k2 ∨ k2 = k3) :
    ∃ L : List (RunKind × ℝ), L.length ≤ rest.length + 2 ∧ (∀ r ∈ L, 0 ≤ r.2) ∧
      wordMass L = wordMass ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) ∧ WordFeasible L 1 1 ∧
      wordValue L 1 1 = wordValue ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) 1 1 ∧
      wordValue L (-eta) 1 = wordValue ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) (-eta) 1 := by
  have h1 := hnn (k1, t1) (by simp)
  have h2 := hnn (k2, t2) (by simp)
  have h3 := hnn (k3, t3) (by simp)
  have hrest : ∀ r ∈ rest, 0 ≤ r.2 := fun r hr => hnn r (by simp [hr])
  have hmr := wordMass_nonneg rest hrest
  simp only [wordMass_cons] at hb
  rcases hred with h | h | h | h | h
  · subst h
    refine ⟨(k2, t2) :: (k3, t3) :: rest, by simp, ?_, by simp [wordMass_cons], ?_, ?_, ?_⟩
    · intro r hr; exact hnn r (List.mem_cons_of_mem _ hr)
    · simp only [WordFeasible, runValue_zero] at hf ⊢; exact hf.2
    · simp only [wordValue, runValue_zero]
    · simp only [wordValue, runValue_zero]
  · subst h
    refine ⟨(k1, t1) :: (k3, t3) :: rest, by simp, ?_, by simp [wordMass_cons], ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact h1
      · exact hnn r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · simp only [WordFeasible, runValue_zero] at hf ⊢; exact ⟨hf.1, hf.2.2⟩
    · simp only [wordValue, runValue_zero]
    · simp only [wordValue, runValue_zero]
  · subst h
    refine ⟨(k1, t1) :: (k2, t2) :: rest, by simp, ?_, by simp [wordMass_cons], ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact h1
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact h2
      · exact hrest r h
    · simp only [WordFeasible, runValue_zero] at hf ⊢; exact ⟨hf.1, hf.2.1, hf.2.2.2⟩
    · simp only [wordValue, runValue_zero]
    · simp only [wordValue, runValue_zero]
  · subst h
    obtain ⟨hfm, hc⟩ := runFeasible_merge k1 t1 t2 1 1 hf.1 hf.2.1
    have hc' : k1 = .isolate ∨ 0 < 1 - -eta * t1 * 1 := Or.inr (by nlinarith)
    refine ⟨(k1, t1 + t2) :: (k3, t3) :: rest, by simp, ?_, by simp [wordMass_cons]; ring, ?_, ?_,
      ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; change 0 ≤ t1 + t2; linarith
      · exact hnn r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · have h22 := hf.2.2
      rw [runValue_merge k1 t1 t2 1 1 hc] at h22
      exact ⟨hfm, h22⟩
    · simp only [wordValue]; rw [runValue_merge k1 t1 t2 1 1 hc]
    · simp only [wordValue]; rw [runValue_merge k1 t1 t2 (-eta) 1 hc']
  · subst h
    obtain ⟨hfm, hc⟩ := runFeasible_merge k2 t2 t3 1 _ hf.2.1 hf.2.2.1
    have hy : 0 ≤ runValue k1 t1 (-eta) 1 := by
      cases k1 with
      | isolate => simp only [runValue]; nlinarith
      | universal => simp only [runValue]; apply div_nonneg zero_le_one; nlinarith
    have hc' : k2 = .isolate ∨ 0 < 1 - -eta * t2 * runValue k1 t1 (-eta) 1 :=
      Or.inr (by nlinarith [mul_nonneg (mul_nonneg heta h2) hy])
    refine ⟨(k1, t1) :: (k2, t2 + t3) :: rest, by simp, ?_, by simp [wordMass_cons]; ring, ?_, ?_,
      ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact h1
      rcases List.mem_cons.mp h with h | h
      · rw [h]; change 0 ≤ t2 + t3; linarith
      · exact hrest r h
    · have h22 := hf.2.2.2
      rw [runValue_merge k2 t2 t3 1 _ hc] at h22
      exact ⟨hf.1, hfm, h22⟩
    · simp only [wordValue]; rw [runValue_merge k2 t2 t3 1 _ hc]
    · simp only [wordValue]; rw [runValue_merge k2 t2 t3 (-eta) _ hc']

/-- **The word lemma** (§7.1, by induction on the number of runs): a feasible word of mass `T`
with `eta T < 1` reduces to at most two runs with the same mass, the same value at `z = 1` and no
larger value at `z = -eta`. -/
theorem word_reduction (eta : ℝ) (heta : 0 < eta ∧ eta < 1) (n : ℕ) :
    ∀ runs : List (RunKind × ℝ), runs.length ≤ n → (∀ r ∈ runs, 0 ≤ r.2) →
      WordFeasible runs 1 1 → eta * wordMass runs < 1 →
      ∃ runs' : List (RunKind × ℝ), runs'.length ≤ 2 ∧ (∀ r ∈ runs', 0 ≤ r.2) ∧
        wordMass runs' = wordMass runs ∧ WordFeasible runs' 1 1 ∧
        wordValue runs' 1 1 = wordValue runs 1 1 ∧
        wordValue runs' (-eta) 1 ≤ wordValue runs (-eta) 1 := by
  induction n with
  | zero =>
      intro runs hlen hnn hf hb
      exact ⟨runs, by omega, hnn, rfl, hf, rfl, le_rfl⟩
  | succ n ih =>
      intro runs hlen hnn hf hb
      rcases runs with _ | ⟨⟨k1, t1⟩, _ | ⟨⟨k2, t2⟩, _ | ⟨⟨k3, t3⟩, rest⟩⟩⟩
      · exact ⟨[], by simp, hnn, rfl, hf, rfl, le_rfl⟩
      · exact ⟨_, by simp, hnn, rfl, hf, rfl, le_rfl⟩
      · exact ⟨_, by simp, hnn, rfl, hf, rfl, le_rfl⟩
      have hlen' : rest.length + 2 ≤ n := by simp at hlen; omega
      have finish : ∀ L : List (RunKind × ℝ), L.length ≤ rest.length + 2 →
          (∀ r ∈ L, 0 ≤ r.2) →
          wordMass L = wordMass ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) →
          WordFeasible L 1 1 →
          wordValue L 1 1 = wordValue ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) 1 1 →
          wordValue L (-eta) 1 ≤ wordValue ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) (-eta) 1 →
          ∃ runs' : List (RunKind × ℝ), runs'.length ≤ 2 ∧ (∀ r ∈ runs', 0 ≤ r.2) ∧
            wordMass runs' = wordMass ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) ∧
            WordFeasible runs' 1 1 ∧
            wordValue runs' 1 1 = wordValue ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) 1 1 ∧
            wordValue runs' (-eta) 1 ≤
              wordValue ((k1, t1) :: (k2, t2) :: (k3, t3) :: rest) (-eta) 1 := by
        intro L hL hLnn hLm hLf hL1 hLe
        obtain ⟨R', h1, h2, h3, h4, h5, h6⟩ := ih L (by omega) hLnn hLf (by rw [hLm]; exact hb)
        exact ⟨R', h1, h2, h3.trans hLm, h4, h5.trans hL1, h6.trans hLe⟩
      by_cases hred : t1 = 0 ∨ t2 = 0 ∨ t3 = 0 ∨ k1 = k2 ∨ k2 = k3
      · obtain ⟨L, hL, hLnn, hLm, hLf, hL1, hLe⟩ :=
          word_shorten eta heta.1.le k1 k2 k3 t1 t2 t3 rest hnn hf hb hred
        exact finish L hL hLnn hLm hLf hL1 hLe.le
      push Not at hred
      obtain ⟨ht1, ht2, ht3, hk12, hk23⟩ := hred
      have h1 := hnn (k1, t1) (by simp)
      have h2 := hnn (k2, t2) (by simp)
      have h3 := hnn (k3, t3) (by simp)
      have ht1' : 0 < t1 := lt_of_le_of_ne h1 (Ne.symm ht1)
      have ht2' : 0 < t2 := lt_of_le_of_ne h2 (Ne.symm ht2)
      have ht3' : 0 < t3 := lt_of_le_of_ne h3 (Ne.symm ht3)
      have hrest : ∀ r ∈ rest, 0 ≤ r.2 := fun r hr => hnn r (by simp [hr])
      have hmr := wordMass_nonneg rest hrest
      have hbT : eta * (t1 + t2 + t3) < 1 := by
        have hb' := hb
        simp only [wordMass_cons] at hb'
        nlinarith
      have hPnn : ∀ r ∈ [(k1, t1), (k2, t2), (k3, t3)], 0 ≤ r.2 := fun r hr => hnn r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h <;> simp [h])
      have hPm : wordMass [(k1, t1), (k2, t2), (k3, t3)] = t1 + t2 + t3 := by
        simp [wordMass]; ring
      cases k1 <;> cases k2 <;> cases k3 <;>
        try (first | exact absurd rfl hk12 | exact absurd rfl hk23)
      · -- `I(t1)U(t2)I(t3)`
        have hden : 0 < 1 - t2 * (1 + t1) := by
          have := hf.2.1.resolve_left (by decide)
          simp only [runValue] at this
          linarith
        obtain ⟨b, v, hb0, hv0, hbv, hor, hfv, hv1, hve⟩ :=
          IUI_exchange_step eta t1 t2 (t1 + t2 + t3) heta ht1' ht2' (by linarith) hden hbT
        rw [show t1 + t2 + t3 - t1 - t2 = t3 by ring] at hv1 hve
        have hP'nn : ∀ r ∈ [(RunKind.isolate, b), (.universal, v),
            (.isolate, t1 + t2 + t3 - b - v)], 0 ≤ r.2 := by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h <;> rw [h] <;> simp only <;> linarith
        have hP'm : wordMass [(RunKind.isolate, b), (.universal, v),
            (.isolate, t1 + t2 + t3 - b - v)] = wordMass [(RunKind.isolate, t1),
              (.universal, t2), (.isolate, t3)] := by
          rw [hPm]; simp [wordMass]
        have hP'f : WordFeasible [(RunKind.isolate, b), (.universal, v),
            (.isolate, t1 + t2 + t3 - b - v)] 1 1 := by
          refine ⟨Or.inl rfl, Or.inr ?_, Or.inl rfl, trivial⟩
          simp only [runValue]; linarith
        obtain ⟨hNnn, hNm, hNf, hN1, hNe⟩ := replace_prefix eta heta.1.le _ _ rest hPnn hP'nn
          hrest hP'm hf hb hP'f hv1 hve
        have hred' : b = 0 ∨ v = 0 ∨ t1 + t2 + t3 - b - v = 0 ∨
            RunKind.isolate = RunKind.universal ∨ RunKind.universal = RunKind.isolate := by
          rcases hor with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
        have hbN : eta * wordMass ((RunKind.isolate, b) :: (RunKind.universal, v) ::
            (RunKind.isolate, t1 + t2 + t3 - b - v) :: rest) < 1 := by
          have e : wordMass ((RunKind.isolate, b) :: (RunKind.universal, v) ::
              (RunKind.isolate, t1 + t2 + t3 - b - v) :: rest) = wordMass ((RunKind.isolate, t1) ::
                (RunKind.universal, t2) :: (RunKind.isolate, t3) :: rest) := hNm
          rw [e]; exact hb
        obtain ⟨L, hL, hLnn, hLm, hLf, hL1, hLe⟩ := word_shorten eta heta.1.le _ _ _ _ _ _ rest
          hNnn hNf hbN hred'
        exact finish L hL hLnn (hLm.trans hNm) hLf (hL1.trans hN1) (hLe.le.trans hNe)
      · -- `U(t1)I(t2)U(t3)`
        have ha1 : t1 < 1 := by
          have := hf.1.resolve_left (by decide)
          linarith
        have hfeas : 0 < 1 - (t1 + t2 + t3 - t1 - t2) * (1 / (1 - t1) + t2) := by
          have := hf.2.2.1.resolve_left (by decide)
          simp only [runValue] at this
          rw [show t1 + t2 + t3 - t1 - t2 = t3 by ring]
          convert this using 2; ring
        obtain ⟨b, v, hb0, hv0, hbv, hor, hb1, hfv, hv1, hve⟩ :=
          UIU_exchange_step eta t1 t2 (t1 + t2 + t3) heta ht1' ha1 ht2' (by linarith) hfeas hbT
        rw [show t1 + t2 + t3 - t1 - t2 = t3 by ring] at hv1 hve
        have hP'nn : ∀ r ∈ [(RunKind.universal, b), (.isolate, v),
            (.universal, t1 + t2 + t3 - b - v)], 0 ≤ r.2 := by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with h | h | h <;> rw [h] <;> simp only <;> linarith
        have hP'm : wordMass [(RunKind.universal, b), (.isolate, v),
            (.universal, t1 + t2 + t3 - b - v)] = wordMass [(RunKind.universal, t1),
              (.isolate, t2), (.universal, t3)] := by
          rw [hPm]; simp [wordMass]
        have hP'f : WordFeasible [(RunKind.universal, b), (.isolate, v),
            (.universal, t1 + t2 + t3 - b - v)] 1 1 := by
          refine ⟨Or.inr ?_, Or.inl rfl, Or.inr ?_, trivial⟩
          · linarith
          · simp only [runValue]
            convert hfv using 2; ring
        obtain ⟨hNnn, hNm, hNf, hN1, hNe⟩ := replace_prefix eta heta.1.le _ _ rest hPnn hP'nn
          hrest hP'm hf hb hP'f hv1 hve
        have hred' : b = 0 ∨ v = 0 ∨ t1 + t2 + t3 - b - v = 0 ∨
            RunKind.universal = RunKind.isolate ∨ RunKind.isolate = RunKind.universal := by
          rcases hor with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
        have hbN : eta * wordMass ((RunKind.universal, b) :: (RunKind.isolate, v) ::
            (RunKind.universal, t1 + t2 + t3 - b - v) :: rest) < 1 := by
          have e : wordMass ((RunKind.universal, b) :: (RunKind.isolate, v) ::
              (RunKind.universal, t1 + t2 + t3 - b - v) :: rest) =
                wordMass ((RunKind.universal, t1) :: (RunKind.isolate, t2) ::
                  (RunKind.universal, t3) :: rest) := hNm
          rw [e]; exact hb
        obtain ⟨L, hL, hLnn, hLm, hLf, hL1, hLe⟩ := word_shorten eta heta.1.le _ _ _ _ _ _ rest
          hNnn hNf hbN hred'
        exact finish L hL hLnn (hLm.trans hNm) hLf (hL1.trans hN1) (hLe.le.trans hNe)

/-- Clique pressures are injective on `[0, 1)`. -/
lemma clique_pressure_inj (x y : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1)
    (h : x ^ 2 / (1 - x) = y ^ 2 / (1 - y)) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := clique_pressure_strict_mono x y hx hxy hy1; linarith
  · exact hxy
  · have := clique_pressure_strict_mono y x hy hxy hx1; linarith

/-- A clique word of mass `t` and pressure `G = b^2/(1-b)` has cost exactly `K_b`. -/
lemma clique_word_cost (eta t s b : ℝ) (heta : 0 < eta) (ht : 0 ≤ t) (ht1 : t < 1)
    (hb : 0 ≤ b) (hb1 : b < 1)
    (h1 : 1 / (1 - t) + s = 1 + (t + s) + b ^ 2 / (1 - b)) :
    1 / (1 + eta * t) - eta * s = 1 - eta * (t + s) + eta ^ 2 * cliqueCost eta b := by
  have h1t : 0 < 1 - t := by linarith
  have hG : t ^ 2 / (1 - t) = b ^ 2 / (1 - b) := by
    have e : 1 / (1 - t) = 1 + t + t ^ 2 / (1 - t) := by field_simp; ring
    linarith
  have htb := clique_pressure_inj t b ht ht1 hb hb1 hG
  subst htb
  unfold cliqueCost
  have : 0 < 1 + eta * t := by positivity
  field_simp
  ring

/-- **§8.1 at the word level**: in the join case, a feasible word whose pressure is that of the
clique `b` and whose cost is below `K_b` reduces to a join `I(B)U(v)` with `B, v > 0`, of the
same mass and pressure and no larger cost. -/
lemma join_from_word (eta : ℝ) (heta : 0 < eta ∧ eta < 1) (runs : List (RunKind × ℝ))
    (hnn : ∀ r ∈ runs, 0 ≤ r.2) (hf : WordFeasible runs 1 1) (hb : eta * wordMass runs < 1)
    (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (hG0 : 0 < b ^ 2 / (1 - b))
    (hval : wordValue runs 1 1 = 1 + wordMass runs + b ^ 2 / (1 - b))
    (hcost : wordValue runs (-eta) 1 <
      1 - eta * wordMass runs + eta ^ 2 * cliqueCost eta b) :
    ∃ B v : ℝ, 0 < B ∧ 0 < v ∧ B + v = wordMass runs ∧ 0 < 1 - v * (1 + B) ∧
      joinRunF 1 B v = b ^ 2 / (1 - b) ∧
      1 - eta * (B + v) + eta ^ 2 * joinRunF (-eta) B v ≤ wordValue runs (-eta) 1 := by
  obtain ⟨R', hlen, hRnn, hRm, hRf, hR1, hRe⟩ := word_reduction eta heta runs.length runs le_rfl
    hnn hf hb
  rw [← hRm] at hval hcost hb ⊢
  rw [← hR1] at hval
  have hlt : wordValue R' (-eta) 1 < 1 - eta * wordMass R' + eta ^ 2 * cliqueCost eta b :=
    lt_of_le_of_lt hRe hcost
  have heta0 := heta.1
  rcases R' with _ | ⟨⟨k1, t1⟩, _ | ⟨⟨k2, t2⟩, _ | ⟨r3, rest⟩⟩⟩
  · have e : wordValue ([] : List (RunKind × ℝ)) 1 1 = 1 := rfl
    have hm : wordMass ([] : List (RunKind × ℝ)) = 0 := by simp [wordMass]
    rw [e, hm] at hval; linarith
  · have h1 : 0 ≤ t1 := hRnn (k1, t1) (by simp)
    have hm : wordMass [(k1, t1)] = t1 := by simp [wordMass]
    rw [hm] at hval hlt
    cases k1 with
    | isolate =>
        have e : wordValue [(RunKind.isolate, t1)] 1 1 = 1 + t1 := by
          simp only [wordValue, runValue]; ring
        rw [e] at hval; linarith
    | universal =>
        have ht1 : t1 < 1 := by
          have := hRf.1.resolve_left (by decide); linarith
        have e1 : wordValue [(RunKind.universal, t1)] 1 1 = 1 / (1 - t1) + 0 := by
          simp only [wordValue, runValue]; ring_nf
        have e2 : wordValue [(RunKind.universal, t1)] (-eta) 1 = 1 / (1 + eta * t1) - eta * 0 := by
          simp only [wordValue, runValue]; ring_nf
        rw [e1] at hval
        rw [e2] at hlt
        have hc := clique_word_cost eta t1 0 b heta0 h1 ht1 hb0 hb1 (by linarith)
        linarith
  · have h1 : 0 ≤ t1 := hRnn (k1, t1) (by simp)
    have h2 : 0 ≤ t2 := hRnn (k2, t2) (by simp)
    have hm : wordMass [(k1, t1), (k2, t2)] = t1 + t2 := by simp [wordMass]
    rw [hm] at hval hlt ⊢
    cases k1 <;> cases k2
    · have e : wordValue [(RunKind.isolate, t1), (RunKind.isolate, t2)] 1 1 = 1 + t1 + t2 := by
        simp only [wordValue, runValue]; ring
      rw [e] at hval; linarith
    · -- `I(t1)U(t2)`
      have hden : 0 < 1 - t2 * (1 + t1) := by
        have := hRf.2.1.resolve_left (by decide)
        simp only [runValue] at this; linarith
      have hjr := join_run_resolvent 1 t1 t2 (by nlinarith)
      have hjr' := join_run_resolvent (-eta) t1 t2 (by
        nlinarith [mul_nonneg heta0.le h1, mul_nonneg (mul_nonneg heta0.le heta0.le)
          (mul_nonneg h1 h2)])
      have e1 : wordValue [(RunKind.isolate, t1), (RunKind.universal, t2)] 1 1 =
          runValue .universal t2 1 (runValue .isolate t1 1 1) := rfl
      have e2 : wordValue [(RunKind.isolate, t1), (RunKind.universal, t2)] (-eta) 1 =
          runValue .universal t2 (-eta) (runValue .isolate t1 (-eta) 1) := rfl
      rw [e1] at hval
      rw [e2] at hlt
      have hG : joinRunF 1 t1 t2 = b ^ 2 / (1 - b) := by linarith
      have hcostj : 1 - eta * (t1 + t2) + eta ^ 2 * joinRunF (-eta) t1 t2 =
          runValue .universal t2 (-eta) (runValue .isolate t1 (-eta) 1) := by linarith
      rcases eq_or_lt_of_le h1 with h10 | h10
      · -- `t1 = 0`: a clique of mass `t2`
        exfalso
        subst h10
        have ht2 : t2 < 1 := by linarith
        have hj1 : joinRunF 1 0 t2 = t2 ^ 2 / (1 - t2) := by
          unfold joinRunF; congr 1 <;> ring
        have hje : joinRunF (-eta) 0 t2 = t2 ^ 2 / (1 + eta * t2) := by
          unfold joinRunF; congr 1 <;> ring
        have hclq : t2 ^ 2 / (1 - t2) = b ^ 2 / (1 - b) := by rw [← hj1]; exact hG
        have htb := clique_pressure_inj t2 b h2 ht2 hb0 hb1 hclq
        subst htb
        rw [hje] at hcostj
        unfold cliqueCost at hlt
        linarith
      rcases eq_or_lt_of_le h2 with h20 | h20
      · exfalso
        subst h20
        have : joinRunF 1 t1 0 = 0 := by unfold joinRunF; simp
        linarith
      exact ⟨t1, t2, h10, h20, rfl, hden, hG, hcostj.le.trans hRe⟩
    · -- `U(t1)I(t2)`: a clique with isolates
      exfalso
      have ht1 : t1 < 1 := by
        have := hRf.1.resolve_left (by decide); linarith
      have e1 : wordValue [(RunKind.universal, t1), (RunKind.isolate, t2)] 1 1 =
          1 / (1 - t1) + t2 := by
        simp only [wordValue, runValue]; ring_nf
      have e2 : wordValue [(RunKind.universal, t1), (RunKind.isolate, t2)] (-eta) 1 =
          1 / (1 + eta * t1) - eta * t2 := by
        simp only [wordValue, runValue]; ring_nf
      rw [e1] at hval
      rw [e2] at hlt
      have hc := clique_word_cost eta t1 t2 b heta0 h1 ht1 hb0 hb1 (by linarith)
      linarith
    · -- `U(t1)U(t2)`: one clique of mass `t1 + t2`
      exfalso
      obtain ⟨hfm, hcm⟩ := runFeasible_merge .universal t1 t2 1 1 hRf.1 hRf.2.1
      have ht : t1 + t2 < 1 := by
        have := hfm.resolve_left (by decide); linarith
      have e1 : wordValue [(RunKind.universal, t1), (RunKind.universal, t2)] 1 1 =
          1 / (1 - (t1 + t2)) + 0 := by
        change runValue .universal t2 1 (runValue .universal t1 1 1) = _
        rw [runValue_merge .universal t1 t2 1 1 hcm]
        simp only [runValue]; ring_nf
      have e2 : wordValue [(RunKind.universal, t1), (RunKind.universal, t2)] (-eta) 1 =
          1 / (1 + eta * (t1 + t2)) - eta * 0 := by
        change runValue .universal t2 (-eta) (runValue .universal t1 (-eta) 1) = _
        rw [runValue_merge .universal t1 t2 (-eta) 1 (Or.inr (by nlinarith))]
        simp only [runValue]; ring_nf
      rw [e1] at hval
      rw [e2] at hlt
      have hc := clique_word_cost eta (t1 + t2) 0 b heta0 (by linarith) ht hb0 hb1
        (by linarith)
      linarith
  · simp at hlen

end NLA.SP08.Proof

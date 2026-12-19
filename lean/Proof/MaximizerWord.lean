/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RunKernel
public import Proof.PositiveAssembly
public import Proof.JoinSize

/-! The negative side of a positive-sum maximizer as a word (§§6.2, 7.1): its runs are feasible
at `1`, carry mass `T_Q`, have value `1 + U` at `1` and value `1 - eta T_Q + eta^2 K_Q` at
`-eta`. These are the inputs of `join_from_word`, in the terms of `positive_branch_of_join`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- **The negative side is a word** (§§6.2, 7.1). -/
theorem maximizer_negative_word {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ i, p.y i) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∃ runs : List (RunKind × ℝ), (∀ q ∈ runs, 0 ≤ q.2) ∧ WordFeasible runs 1 1 ∧
      wordMass runs = TQ ∧ eta * wordMass runs < 1 ∧ wordValue runs 1 1 = 1 + U ∧
      wordValue runs (-eta) 1 = 1 - eta * TQ + eta ^ 2 * KQ := by
  intro r eta z TQ U H gH KQ
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hH : ∀ i j, H i j = endpointDeficit a A i j := fun _ _ => rfl
  set S := Finset.univ.filter (fun i => z i < 0) with hSdef
  have hmemS : ∀ i, i ∈ S ↔ z i < 0 := fun i => by simp [hSdef]
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hzy : ∀ i, z i < 0 → p.y i < 0 := by
    intro i hi
    by_contra h
    push Not at h
    have : 0 ≤ (1 - a) * r / (∑ j, p.y j) * p.y i := mul_nonneg hc.le h
    exact absurd hi (not_lt.mpr this)
  have hs : ∀ i ∈ S, ∀ j ∈ S, 0 < p.y i * p.y j := fun i hi j hj =>
    mul_pos_of_neg_of_neg (hzy i ((hmemS i).mp hi)) (hzy j ((hmemS j).mp hj))
  obtain ⟨word, hnd, hmem, hedge⟩ := maximizer_sign_set_word a ha.2 A hA hbox hmax p hx S hs
  have hends := maximizer_entries_endpoints hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hoff : ∀ i j, j ∉ S → negativeMask z H i j = 0 := by
    intro i j hj
    have : ¬ z j < 0 := fun h => hj ((hmemS j).mpr h)
    simp [negativeMask, this]
  have hon : ∀ i ∈ S, ∀ j ∈ S, (negativeMask z H i j = 1 ↔ wordEdge word i j) ∧
      (negativeMask z H i j = 0 ∨ negativeMask z H i j = 1) := by
    intro i hi j hj
    have hzi := (hmemS i).mp hi
    have hzj := (hmemS j).mp hj
    have hDQ : negativeMask z H i j = endpointDeficit a A i j := by
      simp [negativeMask, hzi, hzj, hH]
    rw [hDQ, hedge i hi j hj]
    rcases hends i j with h | h
    · rw [endpointDeficit_of_low ha.2 h]
      exact ⟨⟨fun _ => h, fun _ => rfl⟩, Or.inr rfl⟩
    · rw [endpointDeficit_of_high h]
      refine ⟨⟨fun h' => absurd h' (by norm_num), fun h' => ?_⟩, Or.inl rfl⟩
      exfalso
      linarith [ha.2]
  -- the equation of `u = -z` at `z = 1`
  obtain ⟨hz0, hcut, hneq⟩ := maximizer_negative_equation hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hz0' : ∀ i, z i ≠ 0 := hz0
  have hcut' : ∀ i j, z i * z j < 0 → H i j = 0 := hcut
  have hneq' : ∀ i, z i < 0 → kernelAction (fun _ => 1 / r) (negativeMask z H)
      (fun j => if z j < 0 then -z j else 0) i = -z i - 1 := hneq
  have heq1 : ∀ i ∈ S, (fun j => if z j < 0 then -z j else 0) i - 1 * kernelAction
      (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then -z j else 0) i = 1 := by
    intro i hi
    have hzi := (hmemS i).mp hi
    rw [hneq' i hzi]
    simp only [hzi, ↓reduceIte]
    ring
  have hpos1 : ∀ i ∈ S, 0 < (fun j => if z j < 0 then -z j else 0) i := by
    intro i hi
    have hzi := (hmemS i).mp hi
    simp only [hzi, ↓reduceIte]
    linarith
  -- the equation of `g_H` at `z = -eta`
  obtain ⟨r', L, N, hr', -, -, hL, -, hSt, -⟩ :=
    positive_maximizer_normalization hn2 a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hSt]
    exact mul_pos (mul_pos hb hr') hL
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  have hmask : ∀ i ∈ S, kernelAction (fun _ => 1 / r) H gH i = kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1) i := by
    intro i hi
    have hzi := (hmemS i).mp hi
    unfold kernelAction
    apply Finset.sum_congr rfl
    intro j _
    by_cases hzj : z j < 0
    · simp [negativeMask, hzi, hzj]
    · have hzj' : 0 < z j := lt_of_le_of_ne (not_lt.mp hzj) (hz0' j).symm
      have h0 := hcut' i j (by nlinarith)
      simp [negativeMask, hzi, hzj, h0]
  have heq2 : ∀ i ∈ S, (fun j => if z j < 0 then gH j else 1) i - (-eta) * kernelAction
      (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1) i = 1 := by
    intro i hi
    have hzi := (hmemS i).mp hi
    rw [← hmask i hi]
    simp only [hzi, ↓reduceIte]
    linarith [hglob i]
  -- mass and budget
  obtain ⟨hsumT, -, q, b, hq1, -, hqT, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨heta, hsmall⟩ := positive_maximizer_eta_small hn2 a ha A hA hbox hmax p
  have hsumT' : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + ∑ _i ∈ S, 1 / r =
      n * (1 / r) := hsumT
  have hqT' : q ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r := hqT
  have hTQ : ∑ _i ∈ S, 1 / r ≤ n * (1 / r) - 1 := by linarith
  have hsmallS : eta * (∑ _i ∈ S, 1 / r) < 1 := by
    have h := mul_le_mul_of_nonneg_left hTQ heta.le
    have h2 : eta * (n * (1 / r) - 1) < 1 := hsmall
    linarith
  -- the word
  have hnn : ∀ q ∈ (wordRuns (1 / r) word).reverse, 0 ≤ q.2 := by
    intro q hq
    rw [wordRuns_snd (1 / r) word q (List.mem_reverse.mp hq)]
    positivity
  have hmass := wordRuns_mass_eq (1 / r) word S hnd hmem
  have hfeas1 := wordRuns_feasible (1 / r) 1 one_pos (by positivity) word S hnd hmem
    (negativeMask z H) hoff hon _ hpos1 heq1
  have hbud : eta * wordMass (wordRuns (1 / r) word).reverse < 1 := by rw [hmass]; exact hsmallS
  have hfeas2 := (word_negative_domain _ hnn eta 1 heta.le le_rfl hbud).1
  have hval1 := wordRuns_value (1 / r) 1 word S hnd hmem (negativeMask z H) hoff hon _ heq1 hfeas1
  have hval2 := wordRuns_value (1 / r) (-eta) word S hnd hmem (negativeMask z H) hoff hon _ heq2
    hfeas2
  refine ⟨_, hnn, hfeas1, hmass, hbud, ?_, ?_⟩
  · rw [hval1, one_mul]
    congr 1
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have : ¬ z i < 0 := fun h => hi ((hmemS i).mpr h)
      simp [this])
  · rw [hval2]
    have hKQ : KQ = ∑ i ∈ S, 1 / r * kernelAction (fun _ => 1 / r) (negativeMask z H)
        (fun j => if z j < 0 then gH j else 1) i := by
      change weightedPair _ _ _ = _
      unfold weightedPair
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
        have : ¬ z i < 0 := fun h => hi ((hmemS i).mpr h)
        simp [kernelAction, negativeMask, this])]
      apply Finset.sum_congr rfl
      intro i _
      simp
    have hetaK : eta * KQ = ∑ _i ∈ S, 1 / r -
        ∑ i ∈ S, 1 / r * (fun j => if z j < 0 then gH j else 1) i := by
      rw [hKQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have := heq2 i hi
      linear_combination (1 / r) * this
    have hTQe : TQ = ∑ _i ∈ S, 1 / r := rfl
    rw [hTQe]
    linear_combination (-eta) * hetaK

/-- **§8.1 at the maximizer**: under the premise of `positive_branch_of_join`, the negative side
reduces to a join `I(B)U(v)` with `B, v > 0`, of mass `T_Q`, pressure `b^2/(1-b) = U - T_Q`
and cost at most `K_Q`; the case `b = 0` is excluded by `K_Q ≥ 0`. -/
theorem maximizer_join {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ i, p.y i) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    (∃ b, 0 ≤ b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧ KQ < cliqueCost eta b) →
    ∃ b B v : ℝ, 0 < b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧ KQ < cliqueCost eta b ∧
      0 < eta ∧ eta < 1 ∧ eta * TQ < 1 ∧ 0 < B ∧ 0 < v ∧ B + v = TQ ∧ 0 < 1 - v * (1 + B) ∧
      joinRunF 1 B v = b ^ 2 / (1 - b) ∧ joinRunF (-eta) B v ≤ KQ := by
  intro r eta z TQ U H gH KQ hj
  obtain ⟨b, hb0, hb1, hbU, hKb⟩ := hj
  have hW : ∃ runs : List (RunKind × ℝ), (∀ q ∈ runs, 0 ≤ q.2) ∧ WordFeasible runs 1 1 ∧
      wordMass runs = TQ ∧ eta * wordMass runs < 1 ∧ wordValue runs 1 1 = 1 + U ∧
      wordValue runs (-eta) 1 = 1 - eta * TQ + eta ^ 2 * KQ :=
    maximizer_negative_word hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨runs, hnn, hf, hm, hbud, hv1, hve⟩ := hW
  have hn2 : 2 ≤ n := by omega
  obtain ⟨r', L, N, hr', -, -, hL, hSi, hSt, -, -, -, hL1, -, -⟩ :=
    positive_maximizer_normalization hn2 a ha A hA hbox hmax p
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have heta_eq : eta = 1 / L := by
    change -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) = 1 / L
    rw [← hSi, ← hSt, div_eq_div_iff (mul_pos (mul_pos hb' hr') hL).ne' hL.ne']
    ring
  have heta0 : 0 < eta := by rw [heta_eq]; positivity
  have heta1 : eta < 1 := by rw [heta_eq]; exact hL1
  have he2 : 0 < eta ^ 2 := pow_pos heta0 2
  rcases eq_or_lt_of_le hb0 with hb00 | hbpos
  · exfalso
    subst hb00
    have hc0 : cliqueCost eta 0 = 0 := by unfold cliqueCost; simp
    have hlo := (word_negative_domain runs hnn eta 1 heta0.le le_rfl hbud).2.1
    rw [hve, hm] at hlo
    rw [hc0] at hKb
    have := mul_neg_of_pos_of_neg he2 hKb
    linarith
  have hG0 : 0 < b ^ 2 / (1 - b) := div_pos (pow_pos hbpos 2) (by linarith)
  have hval : wordValue runs 1 1 = 1 + wordMass runs + b ^ 2 / (1 - b) := by
    rw [hv1, hm, hbU]
    ring
  have hcost : wordValue runs (-eta) 1 <
      1 - eta * wordMass runs + eta ^ 2 * cliqueCost eta b := by
    rw [hve, hm]
    have := mul_lt_mul_of_pos_left hKb he2
    linarith
  obtain ⟨B, v, hB, hv, hBv, hden, hG, hle⟩ :=
    join_from_word eta ⟨heta0, heta1⟩ runs hnn hf hbud b hb0 hb1 hG0 hval hcost
  refine ⟨b, B, v, hbpos, hb1, hbU, hKb, heta0, heta1, by rw [← hm]; exact hbud, hB, hv,
    by rw [hBv, hm], hden, hG, ?_⟩
  rw [hve, hBv, hm] at hle
  have h2 : eta ^ 2 * joinRunF (-eta) B v ≤ eta ^ 2 * KQ := by linarith
  exact le_of_mul_le_mul_left h2 he2

/-- **The positive branch from the join** (§§7–8): `PositiveBranchBound` follows once every
join `I(B)U(v)` produced by `maximizer_join` gives the spread bound. -/
lemma positive_branch_of_maximizer_join
    (hjoin : ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a ∧ a < 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), EntriesInInterval a A →
      (∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        EntriesInInterval a B → spread B hB ≤ spread A hA) →
      ∀ p : ExtremePair A hA, (∀ i, 0 < p.x i) → sInf (Set.range hA.eigenvalues) < 0 →
        0 < ∑ i, p.y i →
        let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
        let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
        let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
        let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
        let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
        let H := endpointDeficit a A
        let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
        let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
          (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
        ∀ b B v : ℝ, 0 < b → b < 1 → b ^ 2 / (1 - b) = U - TQ → KQ < cliqueCost eta b →
          0 < eta → eta < 1 → eta * TQ < 1 → 0 < B → 0 < v → B + v = TQ → 0 < 1 - v * (1 + B) →
          joinRunF 1 B v = b ^ 2 / (1 - b) → joinRunF (-eta) B v ≤ KQ →
          spread A hA ^ 2 ≤ maxSpreadSq n a) :
    PositiveBranchBound := by
  apply positive_branch_of_join
  intro n hn a ha A hA hbox hmax p hx hbot hY r eta z TQ U H gH KQ hj
  obtain ⟨b, B, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    maximizer_join hn a ha A hA hbox hmax p hx hbot hY hj
  exact hjoin n hn a ha A hA hbox hmax p hx hbot hY b B v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13

/-- **§8.2 from the join data**: the clique threshold `b C < B`, `C = 1 + (1-η)B`, the size
bounds `v D < B`, `v < B/2` of `join_v_upper`, `v(1-ηB) < 1/4` of `join_mass_quarter`, and the
inputs `v(2B+v) ≤ G`, `G(1-ηB) < K(1+B)` of `small_join_scalar`, all from `G(B, v) = b^2/(1-b)`
and `K(B, v) < K_b`. -/
theorem join_initial_bounds (eta b B v : ℝ) (heta : 0 < eta) (heta1 : eta < 1) (hb : 0 < b)
    (hb1 : b < 1) (hB : 0 < B) (hv : 0 < v) (hetaB : eta * B < 1) (hden : 0 < 1 - v * (1 + B))
    (hG : joinRunF 1 B v = b ^ 2 / (1 - b)) (hK : joinRunF (-eta) B v < cliqueCost eta b) :
    b * (1 + (1 - eta) * B) < B ∧
      v * ((2 + B) * (1 + (1 - eta) * B) * (1 - eta * B) + B * (1 + B)) < B ∧ v < B / 2 ∧
      v * (1 - eta * B) < 1 / 4 ∧ v * (2 * B + v) ≤ b ^ 2 / (1 - b) ∧
      b ^ 2 / (1 - b) * (1 - eta * B) < joinRunF (-eta) B v * (1 + B) := by
  have hjr1 : joinRunF 1 B v = v * (B * (2 + B) + v * (1 + B)) / (1 - v * (1 + B)) := by
    unfold joinRunF
    congr 1 <;> ring
  have hjre : joinRunF (-eta) B v =
      v * (B * (2 - eta * B) + v * (1 - eta * B)) / (1 + eta * v * (1 - eta * B)) := by
    unfold joinRunF
    congr 1 <;> ring
  have hE : 0 < 1 - eta * B := by linarith
  have hDk : 0 < 1 + eta * v * (1 - eta * B) := by positivity
  have hb1' : (1 : ℝ) - b ≠ 0 := by linarith
  have hGpoly : v * (B * (2 + B) + v * (1 + B)) * (1 - b) = b ^ 2 * (1 - v * (1 + B)) := by
    have h := hG
    rw [hjr1, div_eq_div_iff hden.ne' hb1'] at h
    exact h
  have hKpoly : v * (B * (2 - eta * B) + v * (1 - eta * B)) * (1 + eta * b) <
      b ^ 2 * (1 + eta * v * (1 - eta * B)) := by
    have h := hK
    rw [hjre] at h
    unfold cliqueCost at h
    rwa [div_lt_div_iff₀ hDk (by positivity)] at h
  have hthr := join_clique_threshold B v b eta hB hv hb hb1 heta.le hGpoly hKpoly
  have hC : 0 < 1 + (1 - eta) * B := by nlinarith
  have hbx : b < B / (1 + (1 - eta) * B) := (lt_div_iff₀ hC).mpr hthr
  have hx1 : B / (1 + (1 - eta) * B) < 1 := by
    rw [div_lt_one hC]
    linarith
  have hmono := clique_pressure_strict_mono b _ hb.le hbx hx1
  have he : (B / (1 + (1 - eta) * B)) ^ 2 / (1 - B / (1 + (1 - eta) * B)) =
      B ^ 2 / ((1 + (1 - eta) * B) * (1 - eta * B)) := by
    have h1 : 1 - B / (1 + (1 - eta) * B) = (1 - eta * B) / (1 + (1 - eta) * B) := by
      field_simp
      ring
    have hCne := hC.ne'
    rw [h1, div_eq_div_iff (div_pos hE hC).ne' (mul_pos hC hE).ne']
    field_simp
  have hGlt : b ^ 2 / (1 - b) < B ^ 2 / ((1 + (1 - eta) * B) * (1 - eta * B)) := by
    rw [← he]
    exact hmono
  have hGe : b ^ 2 / (1 - b) * (1 - v * (1 + B)) = v * (B * (2 + B) + v * (1 + B)) := by
    rw [← hG, hjr1, div_mul_cancel₀ _ hden.ne']
  obtain ⟨hvD, hvB⟩ := join_v_upper B v _ eta hB hv heta heta1 hetaB hden hGe hGlt
  have hq := join_mass_quarter B v eta hB hv.le heta.le heta1.le hetaB hvD
  have hGlow : v * (2 * B + v) ≤ b ^ 2 / (1 - b) := by
    rw [← hG, hjr1, le_div_iff₀ hden]
    nlinarith [mul_nonneg (mul_nonneg hv.le hB.le) hB.le, mul_nonneg (mul_nonneg hv.le hv.le) hB.le,
      mul_nonneg (mul_nonneg (mul_nonneg hv.le hv.le) (by positivity : (0 : ℝ) ≤ 2 * B + v))
        (by positivity : (0 : ℝ) ≤ 1 + B)]
  have hGlt' : b ^ 2 / (1 - b) * ((1 + (1 - eta) * B) * (1 - eta * B)) < B ^ 2 :=
    (lt_div_iff₀ (mul_pos hC hE)).mp hGlt
  have hratio : b ^ 2 / (1 - b) * (1 - eta * B) < joinRunF (-eta) B v * (1 + B) := by
    rw [hjre]
    exact join_ratio_lower B v _ eta hv heta.le hden hDk hGe hGlt'
  exact ⟨hthr, hvD, hvB, hq, hGlow, hratio⟩

/-- **The active negative side is a word** (§§6.2, 8.1): the negative side without its trailing
isolates, of mass `T ≤ T_Q`, with the same pressure `U - T_Q` and cost `K_Q`, and, if nonempty,
the whole-vertex bound `G(T - h, h) ≤ U - T_Q` for the vertex mass `h = 1/r`. -/
theorem maximizer_negative_active_word {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ i, p.y i) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∃ runs : List (RunKind × ℝ), (∀ q ∈ runs, 0 ≤ q.2) ∧ WordFeasible runs 1 1 ∧
      wordMass runs ≤ TQ ∧ eta * wordMass runs < 1 ∧
      wordValue runs 1 1 = 1 + wordMass runs + (U - TQ) ∧
      wordValue runs (-eta) 1 = 1 - eta * wordMass runs + eta ^ 2 * KQ ∧
      (runs = [] ∨ (1 / r ≤ wordMass runs ∧ 0 < 1 - 1 / r * (1 + wordMass runs - 1 / r) ∧
        joinRunF 1 (wordMass runs - 1 / r) (1 / r) ≤ U - TQ)) := by
  intro r eta z TQ U H gH KQ
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hH : ∀ i j, H i j = endpointDeficit a A i j := fun _ _ => rfl
  set S := Finset.univ.filter (fun i => z i < 0) with hSdef
  have hmemS : ∀ i, i ∈ S ↔ z i < 0 := fun i => by simp [hSdef]
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hzy : ∀ i, z i < 0 → p.y i < 0 := by
    intro i hi
    by_contra h
    push Not at h
    have : 0 ≤ (1 - a) * r / (∑ j, p.y j) * p.y i := mul_nonneg hc.le h
    exact absurd hi (not_lt.mpr this)
  have hs : ∀ i ∈ S, ∀ j ∈ S, 0 < p.y i * p.y j := fun i hi j hj =>
    mul_pos_of_neg_of_neg (hzy i ((hmemS i).mp hi)) (hzy j ((hmemS j).mp hj))
  obtain ⟨word, hnd, hmem, hedge⟩ := maximizer_sign_set_word a ha.2 A hA hbox hmax p hx S hs
  have hends := maximizer_entries_endpoints hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hoff : ∀ i j, j ∉ S → negativeMask z H i j = 0 := by
    intro i j hj
    have : ¬ z j < 0 := fun h => hj ((hmemS j).mpr h)
    simp [negativeMask, this]
  have hon : ∀ i ∈ S, ∀ j ∈ S, (negativeMask z H i j = 1 ↔ wordEdge word i j) ∧
      (negativeMask z H i j = 0 ∨ negativeMask z H i j = 1) := by
    intro i hi j hj
    have hzi := (hmemS i).mp hi
    have hzj := (hmemS j).mp hj
    have hDQ : negativeMask z H i j = endpointDeficit a A i j := by
      simp [negativeMask, hzi, hzj, hH]
    rw [hDQ, hedge i hi j hj]
    rcases hends i j with h | h
    · rw [endpointDeficit_of_low ha.2 h]
      exact ⟨⟨fun _ => h, fun _ => rfl⟩, Or.inr rfl⟩
    · rw [endpointDeficit_of_high h]
      refine ⟨⟨fun h' => absurd h' (by norm_num), fun h' => ?_⟩, Or.inl rfl⟩
      exfalso
      linarith [ha.2]
  -- the equation of `u = -z` at `z = 1`
  obtain ⟨hz0, hcut, hneq⟩ := maximizer_negative_equation hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hz0' : ∀ i, z i ≠ 0 := hz0
  have hcut' : ∀ i j, z i * z j < 0 → H i j = 0 := hcut
  have hneq' : ∀ i, z i < 0 → kernelAction (fun _ => 1 / r) (negativeMask z H)
      (fun j => if z j < 0 then -z j else 0) i = -z i - 1 := hneq
  have heq1 : ∀ i ∈ S, (fun j => if z j < 0 then -z j else 0) i - 1 * kernelAction
      (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then -z j else 0) i = 1 := by
    intro i hi
    have hzi := (hmemS i).mp hi
    rw [hneq' i hzi]
    simp only [hzi, ↓reduceIte]
    ring
  have hpos1 : ∀ i ∈ S, 0 < (fun j => if z j < 0 then -z j else 0) i := by
    intro i hi
    have hzi := (hmemS i).mp hi
    simp only [hzi, ↓reduceIte]
    linarith
  -- the equation of `g_H` at `z = -eta`
  obtain ⟨r', L, N, hr', -, -, hL, -, hSt, -⟩ :=
    positive_maximizer_normalization hn2 a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hSt]
    exact mul_pos (mul_pos hb hr') hL
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  have hmask : ∀ i ∈ S, kernelAction (fun _ => 1 / r) H gH i = kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1) i := by
    intro i hi
    have hzi := (hmemS i).mp hi
    unfold kernelAction
    apply Finset.sum_congr rfl
    intro j _
    by_cases hzj : z j < 0
    · simp [negativeMask, hzi, hzj]
    · have hzj' : 0 < z j := lt_of_le_of_ne (not_lt.mp hzj) (hz0' j).symm
      have h0 := hcut' i j (by nlinarith)
      simp [negativeMask, hzi, hzj, h0]
  have heq2 : ∀ i ∈ S, (fun j => if z j < 0 then gH j else 1) i - (-eta) * kernelAction
      (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1) i = 1 := by
    intro i hi
    have hzi := (hmemS i).mp hi
    rw [← hmask i hi]
    simp only [hzi, ↓reduceIte]
    linarith [hglob i]
  -- mass and budget
  obtain ⟨hsumT, -, q, b, hq1, -, hqT, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨heta, hsmall⟩ := positive_maximizer_eta_small hn2 a ha A hA hbox hmax p
  have hsumT' : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + ∑ _i ∈ S, 1 / r =
      n * (1 / r) := hsumT
  have hqT' : q ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r := hqT
  have hTQ : ∑ _i ∈ S, 1 / r ≤ n * (1 / r) - 1 := by linarith
  have hsmallS : eta * (∑ _i ∈ S, 1 / r) < 1 := by
    have h := mul_le_mul_of_nonneg_left hTQ heta.le
    have h2 : eta * (n * (1 / r) - 1) < 1 := hsmall
    linarith
  -- the active word
  have hrow : ∀ i j, i ∉ S → negativeMask z H i j = 0 := by
    intro i j hi
    have : ¬ z i < 0 := fun h => hi ((hmemS i).mpr h)
    simp [negativeMask, this]
  obtain ⟨runs, hnn, hf1, hmle, hG, hK, hhead⟩ := word_active_part (1 / r) eta (by positivity)
    heta.le word S hnd hmem (negativeMask z H) hoff hrow hon _ hpos1 heq1 _ heq2 hsmallS
  have hU : U = ∑ i ∈ S, 1 / r * (fun j => if z j < 0 then -z j else 0) i := by
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have : ¬ z i < 0 := fun h => hi ((hmemS i).mpr h)
      simp [this])
  have hTQe : TQ = ∑ _i ∈ S, 1 / r := rfl
  have hKQ : KQ = ∑ i, 1 / r * kernelAction (fun _ => 1 / r) (negativeMask z H)
      (fun j => if z j < 0 then gH j else 1) i := by
    change weightedPair _ _ _ = _
    unfold weightedPair
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.one_apply, mul_one]
  have hbud : eta * wordMass runs < 1 := by
    have := mul_le_mul_of_nonneg_left hmle heta.le
    linarith
  refine ⟨runs, hnn, hf1, by rw [hTQe]; exact hmle, hbud, ?_, ?_, ?_⟩
  · rw [hU, hTQe]
    linarith
  · rw [hKQ]
    exact hK
  · rcases hhead with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, ?_⟩
      rw [hU, hTQe]
      linarith

/-- **§8.1 at the maximizer, on the active part**: under the premise of `positive_branch_of_join`
the active negative side reduces to a join `I(B)U(v)`, `B, v > 0`, of mass `B + v ≤ T_Q`, pressure
`U - T_Q` and cost at most `K_Q`, with the whole-vertex bound `v ≥ h = 1/r`. -/
theorem maximizer_join_active {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ i, p.y i) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    (∃ b, 0 ≤ b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧ KQ < cliqueCost eta b) →
    ∃ b B v : ℝ, 0 < b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧ KQ < cliqueCost eta b ∧
      0 < eta ∧ eta < 1 ∧ 0 < B ∧ 0 < v ∧ B + v ≤ TQ ∧ eta * (B + v) < 1 ∧
      0 < 1 - v * (1 + B) ∧ joinRunF 1 B v = b ^ 2 / (1 - b) ∧ joinRunF (-eta) B v ≤ KQ ∧
      1 / r ≤ v := by
  intro r eta z TQ U H gH KQ hj
  obtain ⟨b, hb0, hb1, hbU, hKb⟩ := hj
  have hW : ∃ runs : List (RunKind × ℝ), (∀ q ∈ runs, 0 ≤ q.2) ∧ WordFeasible runs 1 1 ∧
      wordMass runs ≤ TQ ∧ eta * wordMass runs < 1 ∧
      wordValue runs 1 1 = 1 + wordMass runs + (U - TQ) ∧
      wordValue runs (-eta) 1 = 1 - eta * wordMass runs + eta ^ 2 * KQ ∧
      (runs = [] ∨ (1 / r ≤ wordMass runs ∧ 0 < 1 - 1 / r * (1 + wordMass runs - 1 / r) ∧
        joinRunF 1 (wordMass runs - 1 / r) (1 / r) ≤ U - TQ)) :=
    maximizer_negative_active_word hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨runs, hnn, hf, hmle, hbud, hv1, hve, hhead⟩ := hW
  have hn2 : 2 ≤ n := by omega
  obtain ⟨r', L, N, hr', -, -, hL, hSi, hSt, -, -, -, hL1, -, -⟩ :=
    positive_maximizer_normalization hn2 a ha A hA hbox hmax p
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have heta_eq : eta = 1 / L := by
    change -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) = 1 / L
    rw [← hSi, ← hSt, div_eq_div_iff (mul_pos (mul_pos hb' hr') hL).ne' hL.ne']
    ring
  have heta0 : 0 < eta := by rw [heta_eq]; positivity
  have heta1 : eta < 1 := by rw [heta_eq]; exact hL1
  have he2 : 0 < eta ^ 2 := pow_pos heta0 2
  rcases eq_or_lt_of_le hb0 with hb00 | hbpos
  · exfalso
    subst hb00
    have hc0 : cliqueCost eta 0 = 0 := by unfold cliqueCost; simp
    have hlo := (word_negative_domain runs hnn eta 1 heta0.le le_rfl hbud).2.1
    rw [hve] at hlo
    rw [hc0] at hKb
    have := mul_neg_of_pos_of_neg he2 hKb
    linarith
  have hG0 : 0 < b ^ 2 / (1 - b) := div_pos (pow_pos hbpos 2) (by linarith)
  have hval : wordValue runs 1 1 = 1 + wordMass runs + b ^ 2 / (1 - b) := by
    rw [hv1, hbU]
  have hcost : wordValue runs (-eta) 1 <
      1 - eta * wordMass runs + eta ^ 2 * cliqueCost eta b := by
    rw [hve]
    have := mul_lt_mul_of_pos_left hKb he2
    linarith
  obtain ⟨B, v, hB, hv, hBv, hden, hG, hle⟩ :=
    join_from_word eta ⟨heta0, heta1⟩ runs hnn hf hbud b hb0 hb1 hG0 hval hcost
  rcases hhead with hnil | ⟨hhT, hDh, hGh⟩
  · exfalso
    subst hnil
    have : wordValue ([] : List (RunKind × ℝ)) 1 1 = 1 := rfl
    have hm0 : wordMass ([] : List (RunKind × ℝ)) = 0 := by simp [wordMass]
    rw [this, hm0] at hval
    linarith
  have hvh : 1 / r ≤ v := by
    apply join_universal_mass_lower (wordMass runs) (1 / r) v hhT hDh
    · have e : 1 + wordMass runs - v = 1 + B := by rw [← hBv]; ring
      rw [e]
      exact hden
    · have e : wordMass runs - v = B := by rw [← hBv]; ring
      rw [e, hG, hbU]
      exact hGh
  refine ⟨b, B, v, hbpos, hb1, hbU, hKb, heta0, heta1, hB, hv, by rw [hBv]; exact hmle,
    by rw [hBv]; exact hbud, hden, hG, ?_, hvh⟩
  rw [hve, hBv] at hle
  have h2 : eta ^ 2 * joinRunF (-eta) B v ≤ eta ^ 2 * KQ := by linarith
  exact le_of_mul_le_mul_left h2 he2

/-- **The positive branch from the active join** (§§7–8): `PositiveBranchBound` follows once
every join `I(B)U(v)` produced by `maximizer_join_active` gives the spread bound. -/
lemma positive_branch_of_active_join
    (hjoin : ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a ∧ a < 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), EntriesInInterval a A →
      (∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        EntriesInInterval a B → spread B hB ≤ spread A hA) →
      ∀ p : ExtremePair A hA, (∀ i, 0 < p.x i) → sInf (Set.range hA.eigenvalues) < 0 →
        0 < ∑ i, p.y i →
        let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
        let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
        let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
        let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
        let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
        let H := endpointDeficit a A
        let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
        let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
          (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
        ∀ b B v : ℝ, 0 < b → b < 1 → b ^ 2 / (1 - b) = U - TQ → KQ < cliqueCost eta b →
          0 < eta → eta < 1 → 0 < B → 0 < v → B + v ≤ TQ → eta * (B + v) < 1 →
          0 < 1 - v * (1 + B) → joinRunF 1 B v = b ^ 2 / (1 - b) → joinRunF (-eta) B v ≤ KQ →
          1 / r ≤ v → spread A hA ^ 2 ≤ maxSpreadSq n a) :
    PositiveBranchBound := by
  apply positive_branch_of_join
  intro n hn a ha A hA hbox hmax p hx hbot hY r eta z TQ U H gH KQ hj
  obtain ⟨b, B, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    maximizer_join_active hn a ha A hA hbox hmax p hx hbot hY hj
  exact hjoin n hn a ha A hA hbox hmax p hx hbot hY b B v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14

/-- **The small join is excluded at the maximizer** (§§8.3–8.4): the join `I(B)U(v)` of
`maximizer_join_active` cannot have `B ≤ 2/3`. All inputs of `small_join_scalar` are supplied:
`2v < B` and the ratio bound from `join_initial_bounds`, `eta < 4/5` from `eta_four_fifths`
(here `n > 6`), (D8.2) from `small_join_D82` with `K_H = K_P + K_Q`, `K_P ≥ K_p`, and the
allowance `D(H) ≤ c h^2/4` from `maximizer_deficit_bound`. -/
theorem small_join_excluded_at_maximizer {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ i, p.y i) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ b B v : ℝ, 0 < b → b < 1 → b ^ 2 / (1 - b) = U - TQ → KQ < cliqueCost eta b →
      0 < eta → eta < 1 → 0 < B → 0 < v → B + v ≤ TQ → eta * (B + v) < 1 →
      0 < 1 - v * (1 + B) → joinRunF 1 B v = b ^ 2 / (1 - b) → joinRunF (-eta) B v ≤ KQ →
      1 / r ≤ v → B ≤ 2 / 3 → False := by
  intro r eta z TQ U H gH KQ b B v hb hb1 hbU hKb heta0 heta1 hB hv _ hetaBv hden hG hKle hvh
    hB23
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  have h1r : 0 < 1 / r := by positivity
  -- the initial bounds of the join
  have hetaB : eta * B < 1 := by nlinarith
  have hKlt : joinRunF (-eta) B v < cliqueCost eta b := lt_of_le_of_lt hKle hKb
  obtain ⟨-, -, hvB2, -, hGv, hratio⟩ :=
    join_initial_bounds eta b B v heta0 heta1 hb hb1 hB hv hetaB hden hG hKlt
  -- normalization: `L`, `N`, `eta = 1/L`
  set L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues) with hLdef
  set N := (n : ℝ) * (1 / r) with hNdef
  obtain ⟨r', L', N', hr', -, hN2', hL', hSi, hSt, hNr, -⟩ :=
    positive_maximizer_normalization hn2 a ha A hA hbox hmax p
  have hrr : r = r' := by
    change -sInf (Set.range hA.eigenvalues) / (1 - a) = r'
    rw [← hSi]
    field_simp
  have hN2 : 2 ≤ N := by
    have : N = N' := by
      rw [hNdef, hrr, ← hNr]
      field_simp
    linarith
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hSt]
    exact mul_pos (mul_pos hb' hr') hL'
  have hL : 0 < L := div_pos htop (neg_pos.mpr hbottom)
  have hetaL : eta * L = 1 := by
    rw [hLdef]
    change -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) *
      (sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues)) = 1
    have h1 : sInf (Set.range hA.eigenvalues) ≠ 0 := hbottom.ne
    field_simp
  -- the allowance (D6.1) right side
  have hD : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) ≤
      (3 + a) * (1 / r) ^ 2 / 4 := by
    obtain ⟨hD1, hD2⟩ := maximizer_deficit_bound hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hmax hbottom
    exact hD1.trans hD2
  -- `n > 6`, so `eta < 4/5`
  have hn4 : (4 : ℝ) ≤ n := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc.le h1r.le]
  have hL54 := eta_four_fifths a n (1 / r) N L ha.1 ha.2 hn4 h1r hNdef hN2 hL hD
  have heta45 : eta < 4 / 5 := by nlinarith
  -- the pressure root `p`
  obtain ⟨hsumT, -, q, -, hq1, -, -, hqP, hqpress, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hsumT' : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = n * (1 / r) :=
    hsumT
  have hqpress' : q ^ 2 / (q - 1) =
      (∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ) + (1 - a) + (U - TQ) := hqpress
  have hpress : q ^ 2 / (q - 1) = N + (1 - a) + b ^ 2 / (1 - b) := by
    rw [hqpress', hsumT', hbU]
  -- the cost split `K_H = K_P + K_Q`, `K_P ≥ K_p`
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hKH : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) H gH) =
      L * (N - (1 - a) * L) := top_vector_cost a ha.2 A hA p hbottom htop hX
  obtain ⟨hz0, hcut, -⟩ :=
    maximizer_negative_equation hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hz0' : ∀ i, z i ≠ 0 := hz0
  have hcut' : ∀ i j, z i * z j < 0 → H i j = 0 := hcut
  set KP := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask z H)
    (fun j => if 0 < z j then gH j else 1)) with hKPdef
  have hsplit : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) H gH) =
      KP + KQ := mask_cost_split (fun _ => 1 / r) z H gH hz0' hcut'
  have hKP : cliqueCost eta q ≤ KP :=
    (positive_maximizer_positive_side_cost hn2 a ha A hA hbox hmax p hx hbottom hY).2.2 q
      (by linarith) hqP
  have hK : joinRunF (-eta) B v ≤ L * (N - (1 - a) * L) - cliqueCost eta q := by linarith
  have hD82 := small_join_D82 a N L eta q (b ^ 2 / (1 - b)) (joinRunF (-eta) B v) ha.1 ha.2 hL
    hetaL hq1 hpress hK
  obtain ⟨-, -, hs0⟩ := pressure_root_s0 (3 + a) (by linarith [ha.1])
  have hs0' : 1 / (1 + Real.sqrt (3 + a)) < 3 / 8 := hs0
  exact small_join_scalar (1 / r) v B (b ^ 2 / (1 - b)) (joinRunF (-eta) B v) eta q
    (1 / (1 + Real.sqrt (3 + a))) (3 + a) _ h1r hvh (by linarith) hB23 heta0.le heta45.le
    hq1.le hGv hratio.le hs0' hD82 hD (by linarith [ha.2])

end NLA.SP08.Proof

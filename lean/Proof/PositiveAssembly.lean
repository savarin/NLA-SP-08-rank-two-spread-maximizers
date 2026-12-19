/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SecondComponent
public import Proof.BranchAssembly
public import Proof.PositiveCases

/-! The assembly of the positive branch (§§6–10): `PositiveBranchBound` reduced to the bound at
an actual maximizer, with the extreme pair of §6.1. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- **The positive branch at a maximizer.** `PositiveBranchBound` follows from the bound for an
actual maximizer `A` of the spread on `[a,1]` entries, `0 < a < 1`, `n ≥ 3`, with an extreme pair
whose top vector is positive, whose bottom root is negative and whose bottom vector has positive
or zero sum (§6.1). -/
lemma positive_branch_of_maximizer
    (hbound : ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a ∧ a < 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), EntriesInInterval a A →
      (∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
        EntriesInInterval a B → spread B hB ≤ spread A hA) →
      ∀ p : ExtremePair A hA, (∀ i, 0 < p.x i) → sInf (Set.range hA.eigenvalues) < 0 →
        (0 < ∑ i, p.y i ∨ ∑ i, p.y i = 0) → spread A hA ^ 2 ≤ maxSpreadSq n a) :
    PositiveBranchBound := by
  intro n hn a ha0 ha1 A hA hbox
  obtain ⟨B, hB, hBbox, -, hBmax⟩ := endpoint_maximizer_exists n (by omega) a ha1.le
  obtain ⟨p, hx, hbot, hsum⟩ :=
    positive_branch_sum_cases (by omega) a ⟨ha0, ha1⟩ B hB hBbox hBmax
  have h1 := hbound n hn a ⟨ha0, ha1⟩ B hB hBbox hBmax p hx hbot hsum
  have h2 := hBmax A hA hbox
  have h0 := spread_nonneg (by omega) A hA
  calc spread A hA ^ 2 ≤ spread B hB ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ ≤ maxSpreadSq n a := h1

/-- **§9 at a positive-sum maximizer**, in the two-clique case `K_b ≤ K_Q`: the active part `S`
of the positive side is a clique, or the exceptional pair with `Q_*^2 = Q_* + 1` and
`R_* = 2 - Q_*` (§9.6); every other nonclique is excluded (§§9.4–9.5). -/
lemma positive_first_component_cases {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) ∨
      (S.card = 2 ∧ (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
        ∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = if i = u ∧ j = u then 0 else 1) ∧
        Qs ^ 2 = Qs + 1 ∧ ∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2 = 2 - Qs) := by
  intro r eta z TQ U H gH KQ Qs S hS hcase
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb' hr) hY
  have hz : ∀ i, 0 < z i ↔ 0 < p.y i := fun i => by
    change 0 < c * p.y i ↔ 0 < p.y i
    exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx z hz
  by_cases hcl : ∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1
  · exact Or.inl hcl
  · right
    have hnon : ∃ i ∈ S, ∃ j ∈ S, positiveMask z H i j = 0 := by
      push Not at hcl
      obtain ⟨i, hi, j, hj, h⟩ := hcl
      exact ⟨i, hi, j, hj, (hbinP i j).resolve_right h⟩
    by_cases h3 : 3 ≤ S.card
    · exact (positive_maximizer_large_nonclique_excluded hn a ha A hA hbox hmax p hx hbottom hY
        S hS h3 hnon hcase).elim
    · have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
        rcases hbinP i j with h | h
        · rw [h]
        · rw [h]; norm_num
      obtain ⟨w, -, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H)
        (positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)) hnnP
      exact maximizer_exceptional_pair hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx z hz
        S hS w hw heig hnon (by omega)

/-- **The pair's root bounds at a maximizer** (§§9.6–9.7): when the positive side's top root is
the pair root, `Q_*^2 = Q_* + 1`, the pressure mass `q > 1` of the replacement gives
`P = q r ≤ phi`, `r < phi` and `0 < 1 + r - r^2`. -/
lemma maximizer_pair_root_bounds {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hbottom : sInf (Set.range hA.eigenvalues) < 0) (q : ℝ) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    Qs ^ 2 = Qs + 1 → 1 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    q * r ≤ (1 + Real.sqrt 5) / 2 ∧ r < (1 + Real.sqrt 5) / 2 ∧ 0 < 1 + r - r ^ 2 := by
  intro r z H Qs hQ hq1 hqP
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · rcases hbinH i j with h | h
      · rw [h]
      · rw [h]; norm_num
    · exact le_rfl
  have hDP := positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP
  rw [hqP'] at hqP
  have hPQ : q * r ≤ Qs := by
    have := mul_le_mul_of_nonneg_left hqP hr.le
    rw [show r * (1 / r * Qs) = Qs by field_simp] at this
    linarith
  have hrP : r < q * r := by nlinarith
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac : (Qs - (1 + Real.sqrt 5) / 2) * (Qs - (1 - Real.sqrt 5) / 2) = 0 := by
    linear_combination hQ - (1 / 4) * hs5
  have hphi : Qs = (1 + Real.sqrt 5) / 2 := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have h1 : 0 < (1 + Real.sqrt 5) / 2 - r := by linarith
  have h2 : 0 < r - (1 - Real.sqrt 5) / 2 := by linarith
  have h3 : 1 + r - r ^ 2 = ((1 + Real.sqrt 5) / 2 - r) * (r - (1 - Real.sqrt 5) / 2) := by
    linear_combination (-1 / 4) * hs5
  rw [h3]
  exact mul_pos h1 h2

/-- A threshold pattern on at least two active vertices has a looped vertex with a neighbour:
the vertex of largest threshold value. -/
lemma threshold_loop_edge {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (t : Fin n → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i) (hthr : ∀ i ∈ S, ∀ j ∈ S, C i j = 1 ↔ 1 < t i * t j)
    (hact : ∀ i ∈ S, ∃ j ∈ S, C i j = 1) (hcard : 1 < S.card) :
    ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ C v v = 1 ∧ C v w = 1 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image S t hne
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hcard v
  have hloop : C v v = 1 := by
    obtain ⟨k, hk, hvk⟩ := hact v hv
    have h1 := (hthr v hv k hk).mp hvk
    have h2 : t v * t k ≤ t v * t v := mul_le_mul_of_nonneg_left (hvmax k hk) (ht v hv)
    exact (hthr v hv v hv).mpr (by linarith)
  have hedge : C v w = 1 := by
    obtain ⟨k, hk, hwk⟩ := hact w hw
    have h1 := (hthr w hw k hk).mp hwk
    have h2 : t w * t k ≤ t w * t v := mul_le_mul_of_nonneg_left (hvmax k hk) (ht w hw)
    exact (hthr v hv w hw).mpr (by linarith [mul_comm (t v) (t w)])
  exact ⟨v, hv, w, hw, hwv.symm, hloop, hedge⟩

/-- **§9.6 at a positive-sum maximizer**: when the positive side's top root is the pair root
`Q_*^2 = Q_* + 1` and the replacement's pressure mass is `q > 1`, the second component (the
negative side) has at most one active vertex, since its root is below `r < phi`. -/
lemma maximizer_pair_second_side_small {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) (q : ℝ) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    Qs ^ 2 = Qs + 1 → 1 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card ≤ 1 := by
  intro r z H Qs hQ hq1 hqP T hT
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨-, hrphi, -⟩ := maximizer_pair_root_bounds hn a ha A hA hbox hmax p hbottom q hQ hq1 hqP
  have hroot := (positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom
    hY).2.2.2
  have hH := endpointDeficit_isHermitian a A hA
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · rcases hbinH i j with h | h
      · rw [h]
      · rw [h]; norm_num
    · exact le_rfl
  have hDN := negativeMask_isHermitian z H hH
  have hqN := weighted_top_const hn0 (1 / r) (by positivity) (negativeMask z H) hDN hnnN
  rw [hqN] at hroot
  set QQ := sSup (Set.range hDN.eigenvalues) with hQQ
  have hQQr : QQ < r := by
    have := mul_lt_mul_of_pos_left hroot hr
    rw [show r * (1 / r * QQ) = QQ by field_simp, mul_one] at this
    exact this
  by_contra hcard
  push Not at hcard
  -- the flipped bottom vector makes the negative side a positive side
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb hr) hY
  have hz' : ∀ i, 0 < (-z) i ↔ 0 < p.flipBottom.y i := fun i => by
    change 0 < -(c * p.y i) ↔ 0 < -p.y i
    rw [neg_pos, neg_pos]
    exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
  have hCeq : negativeMask z H = positiveMask (-z) H := negativeMask_eq_positiveMask_neg z H
  obtain ⟨hbin', hsymm', hpos', hthr'⟩ := maximizer_positive_side_threshold hn a
    ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p.flipBottom hx (-z) hz'
  have hT' : ∀ i, i ∈ T ↔ ∃ j, positiveMask (-z) H i j = 1 := by
    intro i
    rw [hT i, hCeq]
  obtain ⟨hact, -, -⟩ := active_set_facts (positiveMask (-z) H) hsymm' hbin' T hT'
  have hTpos : ∀ i ∈ T, 0 < (-z) i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT' i).mp hi
    exact (hpos' i j (by rw [hj]; norm_num)).1
  set t : Fin n → ℝ := fun i => |p.flipBottom.y i| / p.flipBottom.x i with htdef
  have ht : ∀ i ∈ T, 0 ≤ t i := fun i _ => div_nonneg (abs_nonneg _) (hx i).le
  have hthrT : ∀ i ∈ T, ∀ j ∈ T, positiveMask (-z) H i j = 1 ↔ 1 < t i * t j :=
    fun i hi j hj => hthr' i j (hTpos i hi) (hTpos j hj)
  obtain ⟨v, -, w, -, hvw, hloop, hedge⟩ :=
    threshold_loop_edge (positiveMask (-z) H) T t ht hthrT hact hcard
  have hDP := positiveMask_isHermitian (-z) H hH
  have hnnP : ∀ i j, 0 ≤ positiveMask (-z) H i j := fun i j => by
    rcases hbin' i j with h | h
    · rw [h]
    · rw [h]; norm_num
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi := loop_edge_root_lower (positiveMask (-z) H) hDP hnnP hsymm' v w hvw hloop hedge
    ((1 + Real.sqrt 5) / 2) (by linarith) (by linear_combination (1 / 4) * hs5)
  have hcong : sSup (Set.range hDN.eigenvalues) = sSup (Set.range hDP.eigenvalues) :=
    top_root_congr hCeq hDN hDP
  rw [← hcong, ← hQQ] at hphi
  linarith

/-- At a positive-sum maximizer the second component's top root lies below `r` (vertex units of
the negative root `< 1`, §6.5). -/
lemma maximizer_second_root_lt {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues) < r := by
  intro r z H
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hroot := (positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom
    hY).2.2.2
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · rcases hbinH i j with h | h
      · rw [h]
      · rw [h]; norm_num
    · exact le_rfl
  have hDN := negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hqN := weighted_top_const hn0 (1 / r) (by positivity) (negativeMask z H) hDN hnnN
  rw [hqN] at hroot
  have := mul_lt_mul_of_pos_left hroot hr
  rw [show r * (1 / r * sSup (Set.range hDN.eigenvalues)) = sSup (Set.range hDN.eigenvalues) by
    field_simp, mul_one] at this
  exact this

/-- **§9.7 at a positive-sum maximizer**: a second component with exactly one active vertex is a
single loop, of root one, so `r > 1`. -/
lemma maximizer_singleton_second_side {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card = 1 →
      1 < r := by
  intro r z H T hT hcard
  have hlt := maximizer_second_root_lt hn a ha A hA hbox hmax p hx hbottom hY
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbin : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hDN := negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hsymm : ∀ i j, negativeMask z H i j = negativeMask z H j i := fun i j =>
    (hermitian_entry_symm hDN i j).symm
  obtain ⟨hact, -, -⟩ := active_set_facts (negativeMask z H) hsymm hbin T hT
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨j, hj, hvj⟩ := hact v (by rw [hv]; exact Finset.mem_singleton_self v)
  rw [hv, Finset.mem_singleton] at hj
  rw [hj] at hvj
  have h1 := one_le_top_of_loop (negativeMask z H) hDN v hvj
  exact lt_of_le_of_lt h1 hlt

/-- **The target form** (§10.1, `b = 0`): a matrix equal to `a` on `S × S` and `1` elsewhere, with
`S` and its complement nonempty, has squared spread at most the target `maxSpreadSq n a`. -/
lemma one_clique_bound {n : ℕ} (a : ℝ) (ha : -1 < a ∧ a < 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (S : Finset (Fin n))
    (hform : ∀ i j, A i j = if i ∈ S ∧ j ∈ S then a else 1) (hS : S.Nonempty)
    (hT : ∃ j, j ∉ S) : spread A hA ^ 2 ≤ maxSpreadSq n a := by
  let c : Fin n → Fin 3 := fun i => if i ∈ S then 0 else 2
  have hc : A = repeatedArray c (twoCliqueArray a) := by
    ext i j
    simp only [repeatedArray, submatrix_apply, c, hform i j]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, twoCliqueArray]
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ := hT
  exact two_classes_bound a ha A hA c hc ⟨i, by simp [c, hi]⟩ ⟨j, by simp [c, hj]⟩

/-- **The final step at a positive-sum maximizer**: if the negative side carries no deficit edge
and the positive side's active part `S` is a nonempty clique, the maximizer has the target form,
so its squared spread is at most `maxSpreadSq n a`. -/
lemma maximizer_one_clique_bound {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → S.Nonempty →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → (∀ i j, negativeMask z H i j = 0) →
      spread A hA ^ 2 ≤ maxSpreadSq n a := by
  intro r z H S hS hSne hcl hneg
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb hr) hY
  have hzne : ∀ j, z j ≠ 0 := fun j =>
    mul_ne_zero hc.ne' (positive_maximizer_no_zero_coordinate a ha.2 A hA hbox hmax p hx hY.ne' j)
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = c ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hcon
    have := mul_nonneg (sq_nonneg c) (not_lt.mp hcon)
    linarith
  obtain ⟨-, -, hsupp, -⟩ :=
    maximizer_positive_rows hn a ha A hA hbox hmax p hx hbottom hY S hS
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hSpos : ∀ i ∈ S, 0 < z i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    simp only [positiveMask] at hj
    split_ifs at hj with hc'
    · exact hc'.1
    · norm_num at hj
  -- the deficit pattern is the clique on `S`
  have hH : ∀ i j, H i j = 1 ↔ i ∈ S ∧ j ∈ S := by
    intro i j
    constructor
    · intro h1
      rcases lt_or_gt_of_ne (hzne i) with hi | hi <;> rcases lt_or_gt_of_ne (hzne j) with hj | hj
      · have := hneg i j
        simp only [negativeMask, hi, hj, and_self, ite_true] at this
        rw [this] at h1
        norm_num at h1
      · rw [hcut i j (mul_neg_of_neg_of_pos hi hj)] at h1
        norm_num at h1
      · rw [hcut i j (mul_neg_of_pos_of_neg hi hj)] at h1
        norm_num at h1
      · apply hsupp i j
        change (if 0 < z i ∧ 0 < z j then H i j else 0) ≠ 0
        rw [ite_eq_left ⟨hi, hj⟩, h1]
        norm_num
    · rintro ⟨hi, hj⟩
      have := hcl i hi j hj
      simp only [positiveMask, hSpos i hi, hSpos j hj, and_self, ite_true] at this
      exact this
  have hform : ∀ i j, A i j = if i ∈ S ∧ j ∈ S then a else 1 := by
    intro i j
    have hHij : H i j = (1 - A i j) / (1 - a) := rfl
    split_ifs with hij
    · have h1 := (hH i j).mpr hij
      rw [hHij, div_eq_one_iff_eq hb.ne'] at h1
      linarith
    · rcases hends i j with h | h
      · exfalso
        apply hij
        apply (hH i j).mp
        rw [hHij, h, div_self hb.ne']
      · exact h
  obtain ⟨-, j0, hj0⟩ := orthogonal_both_signs p.x p.y hx p.perpendicular (fun h => by
    have := p.y_unit
    rw [h] at this
    simp at this)
  have hj0S : j0 ∉ S := fun h => by
    have h1 := hSpos j0 h
    have h2 : z j0 = c * p.y j0 := rfl
    rw [h2] at h1
    nlinarith
  exact one_clique_bound a ⟨by linarith [ha.1], ha.2⟩ A hA S hform hSne ⟨j0, hj0S⟩

/-- **Zero second mass at a positive-sum maximizer** (§10.1, `b = 0`): if `U - T_Q = 0`, the
negative side carries no deficit edge. On the negative side `-z_i - 1 = ∑_j h H_ij (-z_j)` is a
sum of nonnegative terms, and `U - T_Q = ∑_{z_i < 0} h (-z_i - 1)`. -/
lemma maximizer_zero_second_mass {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    U - TQ = 0 → ∀ i j, negativeMask z H i j = 0 := by
  intro r z TQ U H hUT
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hr' : (1 / r) ≠ 0 := (one_div_pos.mpr hr).ne'
  obtain ⟨hneq, -, hzne, -⟩ :=
    positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hneq' : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hneq
  have hzne' : ∀ i, z i ≠ 0 := hzne
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb hr) hY
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = c ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hcon
    have := mul_nonneg (sq_nonneg c) (not_lt.mp hcon)
    linarith
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hHnn : ∀ i j, 0 ≤ H i j := fun i j => by
    rcases hbinH i j with h | h
    · rw [h]
    · rw [h]; norm_num
  have he_nn : ∀ i j, z i < 0 → 0 ≤ 1 / r * (H i j * -z j) := by
    intro i j hi
    rcases lt_or_gt_of_ne (hzne' j) with hj | hj
    · exact mul_nonneg (by positivity) (mul_nonneg (hHnn i j) (by linarith))
    · rw [hcut i j (mul_neg_of_neg_of_pos hi hj)]
      simp
  have hd : ∀ i, z i < 0 → -z i - 1 = ∑ j, 1 / r * (H i j * -z j) := by
    intro i hi
    have h := hneq' i
    simp only [kernelAction] at h
    have h2 : ∑ j, 1 / r * (H i j * -z j) = -∑ j, 1 / r * (H i j * z j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h]
    ring
  have hsum : U - TQ = ∑ i, (if z i < 0 then 1 / r * (-z i - 1) else 0) := by
    simp only [U, TQ]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if z i < 0 then 1 / r * (-z i - 1) else 0) := by
    intro i _
    split_ifs with hi
    · rw [hd i hi]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => he_nn i j hi)
    · exact le_rfl
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by rw [← hsum]; exact hUT)
  intro i j
  simp only [negativeMask]
  split_ifs with hij
  · have h1 := hzero i (Finset.mem_univ _)
    simp only [hij.1, ite_true] at h1
    have h2 : -z i - 1 = 0 := (mul_eq_zero.mp h1).resolve_left hr'
    rw [hd i hij.1] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => he_nn i k hij.1)).mp h2 j
      (Finset.mem_univ _)
    have h4 : H i j * -z j = 0 := (mul_eq_zero.mp h3).resolve_left hr'
    rcases mul_eq_zero.mp h4 with h | h
    · exact h
    · linarith [hij.2]
  · rfl

/-- **The `b = 0` branch at a positive-sum maximizer** (§10.1): a nonempty clique first component
and zero second mass `U - T_Q = 0` give the target bound. -/
lemma maximizer_zero_second_bound {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → S.Nonempty →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → U - TQ = 0 →
      spread A hA ^ 2 ≤ maxSpreadSq n a := by
  intro r z TQ U H S hS hSne hcl hUT
  exact maximizer_one_clique_bound hn a ha A hA hbox hmax p hx hbottom hY S hS hSne hcl
    (maximizer_zero_second_mass hn a ha A hA hbox hmax p hx hbottom hY hUT)

/-- At a positive-sum maximizer the positive side's active part is nonempty: the replacement's
pressure mass `q > 1` lies below the positive side's root `Q_*/r`, which would vanish on an empty
pattern. -/
lemma maximizer_first_component_nonempty {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → S.Nonempty := by
  intro r z H S hS
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨-, -, q, -, hq1, -, -, hqP, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbin : ∀ i j, positiveMask z H i j = 0 ∨ positiveMask z H i j = 1 := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    rcases hbin i j with h | h
    · rw [h]
    · rw [h]; norm_num
  have hDP := positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP
  have hqP2 : q ≤ 1 / r * sSup (Set.range hDP.eigenvalues) := by rw [← hqP']; exact hqP
  have hQpos : 0 < sSup (Set.range hDP.eigenvalues) := by
    by_contra h
    push Not at h
    have : 1 / r * sSup (Set.range hDP.eigenvalues) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  apply Finset.nonempty_of_ne_empty
  intro hSe
  have hzero : positiveMask z H = 0 := by
    ext i j
    rcases hbin i j with h | h
    · exact h
    · have := (hS i).mpr ⟨j, h⟩
      rw [hSe] at this
      simp at this
  obtain ⟨w, -, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hDP hnnP
  have h0 : sSup (Set.range hDP.eigenvalues) • w = 0 := by
    rw [← heig, hzero, Matrix.zero_mulVec]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  rcases smul_eq_zero.mp h0 with h | h
  · linarith
  · exact hw0 h

/-- The top root of a clique pattern on `S` (ones on `S × S`, zero elsewhere) is at most `|S|`. -/
lemma clique_root_le_card {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, ∀ j ∈ S, C i j = 1) (hsupp : ∀ i j, C i j ≠ 0 → i ∈ S ∧ j ∈ S)
    (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) (Q : ℝ) (heig : C *ᵥ w = Q • w) :
    Q ≤ S.card := by
  by_contra hQ
  push Not at hQ
  have hQpos : 0 < Q := lt_of_le_of_lt (Nat.cast_nonneg _) hQ
  set σ := ∑ j ∈ S, w j with hσ
  have hrow : ∀ i, (C *ᵥ w) i = if i ∈ S then σ else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      have : C i j = 0 := by
        by_contra h0
        exact hj (hsupp i j h0).2
      rw [this, zero_mul]]
    split_ifs with hi
    · exact Finset.sum_congr rfl fun j hj => by rw [hS i hi j hj, one_mul]
    · exact Finset.sum_eq_zero fun j _ => by
        have : C i j = 0 := by
          by_contra h0
          exact hi (hsupp i j h0).1
        rw [this, zero_mul]
  have hval : ∀ i, Q * w i = if i ∈ S then σ else 0 := by
    intro i
    have h := congrFun heig i
    rw [hrow i, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hout : ∀ i, i ∉ S → w i = 0 := fun i hi => by
    have h := hval i
    rw [ite_eq_right hi] at h
    exact (mul_eq_zero.mp h).resolve_left hQpos.ne'
  have hin : ∀ i ∈ S, w i = σ / Q := fun i hi => by
    have h := hval i
    rw [ite_eq_left hi] at h
    field_simp
    linarith
  have hQne : Q ≠ 0 := hQpos.ne'
  have hσsum' : ∑ j ∈ S, w j = S.card * (σ / Q) := by
    rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
  have hσsum : σ = S.card * (σ / Q) := hσsum'
  have hdot : w ⬝ᵥ w = ∑ i, w i ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : ∑ i ∈ S, w i ^ 2 = 1 := by
    rw [← hw, hdot]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hout i hi]; ring
  have hσ0 : σ ≠ 0 := by
    intro h0
    have : ∑ i ∈ S, w i ^ 2 = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hin i hi, h0, zero_div]
      ring
    linarith
  have h3 : σ * Q = S.card * σ := by
    have h4 : σ * Q = S.card * (σ / Q) * Q := by rw [← hσsum]
    rw [h4, mul_assoc, div_mul_cancel₀ σ hQne]
  have h2 : Q = S.card :=
    mul_left_cancel₀ hσ0 (by linarith [h3, mul_comm (S.card : ℝ) σ] : σ * Q = σ * S.card)
  linarith

/-- **`r < k` at a positive-sum maximizer** (§10.2): when the first component is a clique on
`S`, its root is at most `|S|`, and `r < q r ≤ Q_*` from the replacement's `q > 1`. -/
lemma maximizer_clique_r_lt_card {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → r < S.card := by
  intro r z H S hS hcl
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨-, -, q, -, hq1, -, -, hqP, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbin : ∀ i j, positiveMask z H i j = 0 ∨ positiveMask z H i j = 1 := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    rcases hbin i j with h | h
    · rw [h]
    · rw [h]; norm_num
  have hDP := positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hsymm : ∀ i j, positiveMask z H i j = positiveMask z H j i := fun i j =>
    (hermitian_entry_symm hDP i j).symm
  obtain ⟨-, hsupp, -⟩ := active_set_facts (positiveMask z H) hsymm hbin S hS
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP
  have hqP2 : q ≤ 1 / r * sSup (Set.range hDP.eigenvalues) := by rw [← hqP']; exact hqP
  obtain ⟨w, -, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hDP hnnP
  have hle := clique_root_le_card (positiveMask z H) S hcl hsupp w hw _ heig
  have h1 : q * r ≤ sSup (Set.range hDP.eigenvalues) := by
    have := mul_le_mul_of_nonneg_left hqP2 hr.le
    rw [show r * (1 / r * sSup (Set.range hDP.eigenvalues)) =
      sSup (Set.range hDP.eigenvalues) by field_simp] at this
    linarith
  nlinarith

/-- §10.12: a vertex `i0` joined to every vertex of a set `T ∋ i0` (its loop included) forces the
top root up to the positive root `mu` of `mu^2 = mu + (|T| - 1)`. -/
lemma universal_on_set_root_lower {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hnn : ∀ i j, 0 ≤ D i j) (hsymm : ∀ i j, D i j = D j i) (T : Finset (Fin n)) (i0 : Fin n)
    (hi0 : i0 ∈ T) (huniv : ∀ j ∈ T, D i0 j = 1) (mu : ℝ) (hmu : 0 < mu)
    (hmueq : mu ^ 2 = mu + ((T.card : ℝ) - 1)) : mu ≤ sSup (Set.range hD.eigenvalues) := by
  set v : Fin n → ℝ := fun j => if j = i0 then mu else if j ∈ T then 1 else 0 with hv
  have hv0 : ∀ j, 0 ≤ v j := by
    intro j
    simp only [hv]
    split_ifs <;> linarith
  set C : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if (i = i0 ∧ j ∈ T) ∨ (j = i0 ∧ i ∈ T) then 1 else 0 with hC
  have hCD : ∀ i j, C i j ≤ D i j := by
    intro i j
    simp only [hC]
    split_ifs with h
    · rcases h with ⟨h, hj⟩ | ⟨h, hi⟩
      · rw [h, huniv j hj]
      · rw [h, hsymm, huniv i hi]
    · exact hnn i j
  have hsumT : ∑ j ∈ T, v j = mu + ((T.card : ℝ) - 1) := by
    rw [← Finset.add_sum_erase T _ hi0]
    have h1 : v i0 = mu := by simp [hv]
    have h2 : ∀ j ∈ T.erase i0, v j = 1 := fun j hj => by
      simp [hv, Finset.ne_of_mem_erase hj, Finset.mem_of_mem_erase hj]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hi0,
      nsmul_eq_mul, mul_one, Nat.cast_sub (Finset.card_pos.mpr ⟨i0, hi0⟩)]
    push_cast
    ring
  have hCv : C *ᵥ v = mu • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = i0
    · have : ∀ j, C i j * v j = if j ∈ T then v j else 0 := by
        intro j
        simp only [hC, hi, true_and]
        by_cases hj : j ∈ T <;> by_cases hj0 : j = i0 <;> simp [hj, hj0, hi0]
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hsumT, hi]
      simp only [hv, ite_true]
      linarith
    · have : ∀ j, C i j * v j = if j = i0 then (if i ∈ T then mu else 0) else 0 := by
        intro j
        simp only [hC, hv]
        by_cases hj : j = i0 <;> by_cases hiT : i ∈ T <;> simp [hi, hj, hiT]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, hv, hi, ite_false]
      split_ifs <;> ring
  have hquadC : v ⬝ᵥ (C *ᵥ v) = mu * (v ⬝ᵥ v) := by
    rw [hCv, dotProduct_smul, smul_eq_mul]
  have hCDq : v ⬝ᵥ (C *ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv0 i)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCD i j) (hv0 j)
  have hup := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
  have hvv : 0 < v ⬝ᵥ v := by
    have h1 : v i0 * v i0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i0)
    have h2 : v i0 = mu := by simp [hv]
    rw [h2] at h1
    nlinarith
  have : mu * (v ⬝ᵥ v) ≤ sSup (Set.range hD.eigenvalues) * (v ⬝ᵥ v) := by linarith
  exact le_of_mul_le_mul_right this hvv

/-- **§10.12 at a positive-sum maximizer**: the second component's root is at least the
universal-vertex root `(1 + sqrt(4m - 3))/2` of its `m ≥ 1` active vertices, since the vertex of
largest threshold value is joined to every active vertex. -/
lemma maximizer_second_universal_root {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.Nonempty →
      (1 + Real.sqrt (4 * T.card - 3)) / 2 ≤ sSup (Set.range (negativeMask_isHermitian z H
        (endpointDeficit_isHermitian a A hA)).eigenvalues) := by
  intro r z H T hT hTne
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hH := endpointDeficit_isHermitian a A hA
  have hDN := negativeMask_isHermitian z H hH
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb hr) hY
  have hz' : ∀ i, 0 < (-z) i ↔ 0 < p.flipBottom.y i := fun i => by
    change 0 < -(c * p.y i) ↔ 0 < -p.y i
    rw [neg_pos, neg_pos]
    exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
  have hCeq : negativeMask z H = positiveMask (-z) H := negativeMask_eq_positiveMask_neg z H
  obtain ⟨hbin', hsymm', hpos', hthr'⟩ := maximizer_positive_side_threshold hn a
    ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p.flipBottom hx (-z) hz'
  have hT' : ∀ i, i ∈ T ↔ ∃ j, positiveMask (-z) H i j = 1 := by
    intro i
    rw [hT i, hCeq]
  obtain ⟨hact, -, -⟩ := active_set_facts (positiveMask (-z) H) hsymm' hbin' T hT'
  have hTpos : ∀ i ∈ T, 0 < (-z) i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT' i).mp hi
    exact (hpos' i j (by rw [hj]; norm_num)).1
  set t : Fin n → ℝ := fun i => |p.flipBottom.y i| / p.flipBottom.x i with htdef
  have ht : ∀ i ∈ T, 0 ≤ t i := fun i _ => div_nonneg (abs_nonneg _) (hx i).le
  have hthrT : ∀ i ∈ T, ∀ j ∈ T, positiveMask (-z) H i j = 1 ↔ 1 < t i * t j :=
    fun i hi j hj => hthr' i j (hTpos i hi) (hTpos j hj)
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image T t hTne
  have huniv : ∀ w ∈ T, positiveMask (-z) H v w = 1 := by
    intro w hw
    obtain ⟨k, hk, hwk⟩ := hact w hw
    have h1 := (hthrT w hw k hk).mp hwk
    have h2 : t w * t k ≤ t w * t v := mul_le_mul_of_nonneg_left (hvmax k hk) (ht w hw)
    exact (hthrT v hv w hw).mpr (by linarith [mul_comm (t v) (t w)])
  have hDP := positiveMask_isHermitian (-z) H hH
  have hnnP : ∀ i j, 0 ≤ positiveMask (-z) H i j := fun i j => by
    rcases hbin' i j with h | h
    · rw [h]
    · rw [h]; norm_num
  have hcard1 : (1 : ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr hTne
  have hs : Real.sqrt (4 * T.card - 3) ^ 2 = 4 * T.card - 3 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (4 * T.card - 3) := Real.sqrt_nonneg _
  have hroot := universal_on_set_root_lower (positiveMask (-z) H) hDP hnnP hsymm' T v hv huniv
    ((1 + Real.sqrt (4 * T.card - 3)) / 2) (by linarith) (by linear_combination (1 / 4) * hs)
  rw [top_root_congr hCeq hDN hDP]
  exact hroot

/-- §10.2, positive-resolvent remainder: if `g` solves `g = 1 + K g` on the active set `S` of a
nonnegative kernel (`g = 0` off `S`) and `q < 1` is a normalized Perron root, then
`q^2/(1-q) ≤ <w, g> - w(S)`, i.e. `G_q ≤ G`. -/
lemma set_resolvent_remainder_lower {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hnn : ∀ i j, 0 ≤ D i j)
    (hsymm : ∀ i j, D i j = D j i) (S : Finset (Fin n)) (hout : ∀ i ∉ S, ∀ j, D i j = 0)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (hoff : ∀ i ∉ S, g i = 0)
    (heq : ∀ i ∈ S, kernelAction w D g i = g i - 1) (q : ℝ) (hq : q < 1) (f : Fin n → ℝ)
    (hf : kernelAction w D f = q • f) (hmean : weightedPair w 1 f = q) (hf1 : ∀ i, f i ≤ 1) :
    q ^ 2 / (1 - q) ≤ ∑ i, w i * g i - ∑ i ∈ S, w i := by
  set g' : Fin n → ℝ := fun i => if i ∈ S then g i else 1 with hg'def
  have hcol : ∀ i j, D i j * g' j = D i j * g j := by
    intro i j
    by_cases hj : j ∈ S
    · simp [hg'def, hj]
    · rw [hsymm i j, hout j hj i]
      ring
  have hKg' : ∀ i, kernelAction w D g' i = kernelAction w D g i := by
    intro i
    simp only [kernelAction]
    exact Finset.sum_congr rfl fun j _ => by rw [hcol i j]
  have hKout : ∀ i ∉ S, kernelAction w D g i = 0 := by
    intro i hi
    simp only [kernelAction]
    exact Finset.sum_eq_zero fun j _ => by rw [hout i hi j]; ring
  have heq' : ∀ i, g' i - 1 * kernelAction w D g' i = 1 := by
    intro i
    rw [hKg' i]
    by_cases hi : i ∈ S
    · simp only [hg'def, hi, ite_true]
      rw [heq i hi]
      ring
    · simp only [hg'def, hi, ite_false]
      rw [hKout i hi]
      ring
  have hgb : ∀ i, 0 ≤ g' i ∧ g' i ≤ 1 + ∑ j, g j := by
    intro i
    have hsum : 0 ≤ ∑ j, g j := Finset.sum_nonneg fun j _ => hg j
    by_cases hi : i ∈ S
    · simp only [hg'def, hi, ite_true]
      exact ⟨hg i, by linarith [Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ i)]⟩
    · simp only [hg'def, hi, ite_false]
      exact ⟨zero_le_one, by linarith⟩
  have hz : 1 - 1 * q ≠ 0 := by linarith
  have hb := (perron_resolvent_remainder_bounds w hw D hD hnn q 1 0 (1 + ∑ j, g j) hz f g' hf
    hmean hf1 hgb heq').1
  have hterm : ∀ i, w i * 1 * kernelAction w D g' i =
      w i * g i - (if i ∈ S then w i else 0) := by
    intro i
    rw [hKg' i]
    by_cases hi : i ∈ S
    · rw [heq i hi, ite_eq_left_iff.mpr (fun h => absurd hi h)]
      ring
    · rw [hKout i hi, hoff i hi, ite_eq_right_iff.mpr (fun h => absurd h hi)]
      ring
  have hpair : weightedPair w 1 (kernelAction w D g') = ∑ i, w i * g i - ∑ i ∈ S, w i := by
    simp only [weightedPair, Pi.one_apply]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpair, mul_zero, one_mul] at hb
  linarith

/-- **§10.2 at a positive-sum maximizer**: the weighted second Perron root is at most the
second-side mass `b` (`G_q ≤ G_b`, and `x^2/(1-x)` increases on `[0,1)`). -/
lemma maximizer_second_weighted_root_le {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    ∀ b : ℝ, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ →
      sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
        (negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA))).eigenvalues) ≤ b := by
  intro r z H TQ U b hb0 hb1 hbeq
  have hneg := positive_maximizer_negative_root hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨hz0, -, hnz0, hq1⟩ := hneg
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  set g : Fin n → ℝ := fun i => if z i < 0 then -z i else 0 with hgdef
  set SQ := Finset.univ.filter (fun i => z i < 0) with hSQ
  have hgeq : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) H g i = g i - 1 := by
    intro i hi
    have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        -kernelAction (fun _ => 1 / r) H g i := by
      simp only [kernelAction, g, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j < 0
      · simp only [hj, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · simp [← h0]
        · simp only [hcut i j (mul_neg_of_neg_of_pos hzi hpos), hj, ite_false]
          ring
    have hzi1 : kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz i
    simp only [g, hzi, ite_true]
    linarith
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hcolN : ∀ i j, negativeMask z H i j * g j = H i j * g j := by
    intro i j
    by_cases hj : z j < 0
    · by_cases hi : z i < 0
      · simp [negativeMask, hi, hj]
      · simp only [negativeMask, hi, false_and, ite_false, zero_mul]
        have hzi : 0 < z i := lt_of_le_of_ne (not_lt.mp hi) (hnz i).symm
        rw [hcut i j (mul_neg_of_pos_of_neg hzi hj)]
        ring
    · simp [hgdef, hj]
  have hgeqN : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) (negativeMask z H) g i = g i - 1 := by
    intro i hi
    rw [← hgeq i hi]
    simp only [kernelAction]
    exact Finset.sum_congr rfl fun j _ => by rw [hcolN i j]
  have hout : ∀ i ∉ SQ, ∀ j, negativeMask z H i j = 0 := by
    intro i hi j
    have : ¬ z i < 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [negativeMask, this]
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact (hD i j).1
    · exact le_rfl
  have hentN : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    refine ⟨hnnN i j, ?_⟩
    simp only [negativeMask]
    split_ifs
    · exact (hD i j).2
    · exact zero_le_one
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  obtain ⟨f, hf01, hf, hmean⟩ := weighted_perron_normalization hn (fun _ => 1 / r)
    (fun _ => by positivity) (negativeMask z H) hNh hentN
  set q := sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
    hNh).eigenvalues) with hqdef
  have hlow := set_resolvent_remainder_lower (fun _ => 1 / r) (fun _ => by positivity)
    (negativeMask z H) hNh hnnN hsymmN SQ hout g
    (fun i => by simp only [g]; split_ifs with h <;> linarith)
    (fun i hi => by
      have : ¬ z i < 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [g, this]) hgeqN q hq1 f hf hmean (fun i => (hf01 i).2)
  have hUT : ∑ i, 1 / r * g i - ∑ i ∈ SQ, 1 / r = U - TQ := rfl
  rw [hUT, ← hbeq] at hlow
  by_contra hlt
  push Not at hlt
  have hq0 : 0 < q := lt_of_le_of_lt hb0 hlt
  have h1b : 0 < 1 - b := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hkey : q ^ 2 * (1 - b) - b ^ 2 * (1 - q) = (q - b) * (q + b * (1 - q)) := by ring
  have hpos : 0 < (q - b) * (q + b * (1 - q)) :=
    mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hq0 (mul_nonneg hb0 h1q.le))
  have hlt2 : b ^ 2 / (1 - b) < q ^ 2 / (1 - q) := by
    rw [div_lt_div_iff₀ h1b h1q]
    linarith
  linarith

/-- **`Q_*/r ≤ b` at a positive-sum maximizer** (§10.2), the form used by the `k = 3` cases. -/
lemma maximizer_second_root_le_mass {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    ∀ b : ℝ, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ →
      sSup (Set.range (negativeMask_isHermitian z H
        (endpointDeficit_isHermitian a A hA)).eigenvalues) / r ≤ b := by
  intro r z H TQ U b hb0 hb1 hbeq
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
    · exact le_rfl
  have h := maximizer_second_weighted_root_le hn a ha A hA hbox hmax p hx hbottom hY b hb0 hb1 hbeq
  rw [weighted_top_const hn (1 / r) (by positivity) (negativeMask z H)
    (negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA)) hnnN] at h
  calc sSup (Set.range (negativeMask_isHermitian z H
        (endpointDeficit_isHermitian a A hA)).eigenvalues) / r
      = 1 / r * sSup (Set.range (negativeMask_isHermitian z H
        (endpointDeficit_isHermitian a A hA)).eigenvalues) := by ring
    _ ≤ b := h

/-- §10.12 with `m = 3` at a positive-sum maximizer: the universal vertex gives `Q_* ≥ 2`, so
`r < 3` yields `4/9 < (Q_*/r)^2`. -/
lemma maximizer_three_second_ratio {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card = 3 → r < 3 →
      4 / 9 < (sSup (Set.range (negativeMask_isHermitian z H
        (endpointDeficit_isHermitian a A hA)).eigenvalues) / r) ^ 2 := by
  intro r z H T hT hcard hr3
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have h := maximizer_second_universal_root hn a ha A hA hbox hmax p hx hbottom hY T hT hTne
  have h9 : Real.sqrt (4 * (T.card : ℝ) - 3) = 3 := by
    rw [hcard]
    push_cast
    rw [show (4 : ℝ) * 3 - 3 = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h9] at h
  have h23 : 2 / 3 < sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues) / r := by
    rw [lt_div_iff₀ hr]
    linarith
  nlinarith [h23]

/-- **§6.5, the actual clique mass** at a positive-sum maximizer: if the first component is a
clique on `S`, its actual mass `p = |S|/r` exceeds one and satisfies the pressure equation
`p^2/(p-1) = N + beta + G_Q` (kept even when `p > 2`); also `T_P = p`. -/
lemma maximizer_clique_pressure {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      1 < (S.card : ℝ) / r ∧
        ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r = (S.card : ℝ) / r ∧
        ((S.card : ℝ) / r) ^ 2 / ((S.card : ℝ) / r - 1) = n / r + (1 - a) + (U - TQ) := by
  intro r z H TQ U S hS hcl
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hneg := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hz0, hsum0, hnz0, -⟩ := hneg
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hsum : ∑ i, (1 / r) * z i = 1 - a := hsum0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hrep := positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hTPQ0, -⟩ := hrep
  have hTPQ : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = n * (1 / r) := hTPQ0
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hSpos : ∀ i ∈ S, 0 < z i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    by_contra hneg'
    simp [positiveMask, hneg'] at hj
  have hposS : ∀ i, 0 < z i → i ∈ S := by
    intro i hi
    by_contra hiS
    have hrow : ∀ j, H i j * z j = 0 := by
      intro j
      rcases lt_or_gt_of_ne (hnz j) with hj | hj
      · rw [hcut i j (mul_neg_of_pos_of_neg hi hj)]
        ring
      · have hP : positiveMask z H i j ≠ 1 := fun h => hiS ((hS i).mpr ⟨j, h⟩)
        have hPH : positiveMask z H i j = H i j := by simp [positiveMask, hi, hj]
        rcases hbinH i j with h | h
        · rw [h]
          ring
        · exact absurd (hPH.trans h) hP
    have hK : kernelAction (fun _ => 1 / r) H z i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hrow j]; ring
    linarith [hz i]
  have hfilt : Finset.univ.filter (fun i => 0 < z i) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hposS i, hSpos i⟩
  set B := ∑ j ∈ S, 1 / r * z j with hBdef
  have hrowS : ∀ i ∈ S, z i = B - 1 := by
    intro i hi
    have hterm : ∀ j, 1 / r * (H i j * z j) = if j ∈ S then 1 / r * z j else 0 := by
      intro j
      by_cases hj : j ∈ S
      · have h1 := hcl i hi j hj
        have hPH : positiveMask z H i j = H i j := by
          simp [positiveMask, hSpos i hi, hSpos j hj]
        rw [ite_eq_left hj, ← hPH, h1]
        ring
      · have hzj : z j < 0 := lt_of_le_of_ne (not_lt.mp fun h => hj (hposS j h)) (hnz j)
        rw [ite_eq_right hj, hcut i j (mul_neg_of_pos_of_neg (hSpos i hi) hzj)]
        ring
    have hK : kernelAction (fun _ => 1 / r) H z i = B := by
      simp only [kernelAction]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    linarith [hz i]
  have hBsum : ∑ j ∈ S, 1 / r * z j = ∑ j ∈ S, 1 / r * (B - 1) :=
    Finset.sum_congr rfl fun j hj => by rw [hrowS j hj]
  rw [Finset.sum_const, nsmul_eq_mul] at hBsum
  have hBeq : B = (S.card : ℝ) / r * (B - 1) := by
    have h0 : B = (S.card : ℝ) * (1 / r * (B - 1)) := hBsum
    linear_combination h0
  have hSne : S.Nonempty := by
    obtain ⟨⟨i0, hi0⟩, -⟩ := orthogonal_both_signs p.x p.y hx p.perpendicular
      (fun h => by have := p.y_unit; rw [h, dotProduct_zero] at this; exact zero_ne_one this)
    exact ⟨i0, hposS i0 (mul_pos hc hi0)⟩
  obtain ⟨i1, hi1⟩ := hSne
  have hB1 : 1 < B := by linarith [hrowS i1 hi1, hSpos i1 hi1]
  have hsplit : ∑ i, (1 / r) * z i = B - U := by
    have hterm : ∀ i, (1 / r) * z i =
        (if i ∈ S then 1 / r * z i else 0) - 1 / r * (if z i < 0 then -z i else 0) := by
      intro i
      by_cases hi : i ∈ S
      · have : ¬ z i < 0 := not_lt.mpr (hSpos i hi).le
        rw [ite_eq_left hi, ite_eq_right this]
        ring
      · have hzi : z i < 0 := lt_of_le_of_ne (not_lt.mp fun h => hi (hposS i h)) (hnz i)
        rw [ite_eq_right hi, ite_eq_left hzi]
        ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hBU : B = (1 - a) + U := by linarith
  have hTP : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r = (S.card : ℝ) / r := by
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hTP] at hTPQ
  set pm := (S.card : ℝ) / r with hpm
  have hpm1 : 1 < pm := by
    by_contra hle
    push Not at hle
    nlinarith
  refine ⟨hpm1, hTP, ?_⟩
  have hpmB : pm / (pm - 1) = B := by
    rw [div_eq_iff (by linarith)]
    linarith
  have hsq : pm ^ 2 / (pm - 1) = pm + pm / (pm - 1) := by
    field_simp
    ring
  rw [hsq, hpmB, hBU]
  have : (n : ℝ) / r = n * (1 / r) := by ring
  rw [this]
  linarith

/-- A nonnegative symmetric pattern equal to one on `S × S` has top root at least `|S|` (test vector
the indicator of `S`); with `clique_root_le_card` the clique root is exactly `|S|`. -/
lemma card_le_clique_root {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hnn : ∀ i j, 0 ≤ D i j) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, D i j = 1) : (S.card : ℝ) ≤ sSup (Set.range hD.eigenvalues) := by
  set v : Fin n → ℝ := fun j => if j ∈ S then 1 else 0 with hv
  have hvS : ∀ i ∈ S, v i = 1 := fun i hi => by simp [hv, hi]
  have hvout : ∀ i ∉ S, v i = 0 := fun i hi => by simp [hv, hi]
  have hv0 : ∀ j, 0 ≤ v j := fun j => by
    by_cases hj : j ∈ S
    · rw [hvS j hj]; norm_num
    · rw [hvout j hj]
  have hvv : v ⬝ᵥ v = S.card := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hvout i hi]; ring)]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun i hi => by rw [hvS i hi]; ring]
    simp
  have hrow : ∀ i ∈ S, (S.card : ℝ) ≤ ∑ j, D i j * v j := by
    intro i hi
    have h1 : ∑ j ∈ S, D i j * v j = S.card := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj => by
        rw [hcl i hi j hj, hvS j hj]; ring]
      simp
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun j _ _ => mul_nonneg (hnn i j) (hv0 j)
  have hquad : (S.card : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    have h2 : ∑ i ∈ S, v i * ∑ j, D i j * v j ≤ ∑ i, v i * ∑ j, D i j * v j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ =>
        mul_nonneg (hv0 i) (Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (hv0 j))
    have h3 : (S.card : ℝ) * (S.card : ℝ) ≤ ∑ i ∈ S, v i * ∑ j, D i j * v j := by
      have : ∑ i ∈ S, (S.card : ℝ) = S.card * S.card := by simp
      rw [← this]
      exact Finset.sum_le_sum fun i hi => by rw [hvS i hi, one_mul]; exact hrow i hi
    have h4 : ∑ i, v i * v i = S.card := hvv
    rw [h4]
    linarith
  have hup := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
  have hpos : 0 < v ⬝ᵥ v := by
    rw [hvv]
    exact_mod_cast Finset.card_pos.mpr hS
  have : (S.card : ℝ) * (v ⬝ᵥ v) ≤ sSup (Set.range hD.eigenvalues) * (v ⬝ᵥ v) := by linarith
  exact le_of_mul_le_mul_right this hpos

/-- **(D9.1) and (D6.1) for the actual clique mass** at a positive-sum maximizer: in the
two-clique case with the first component a clique on `S`, the replacement by cliques of masses
`p = |S|/r` and `b` gives (D9.1) and the combined (D6.1) bound for `p` itself (§6.5, §10.1). -/
lemma maximizer_clique_D91 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 ≤ b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      ((S.card : ℝ) / r - N / (3 + a)) ^ 2 ≤ (1 / r) ^ 2 / 2 ∧
        (1 + eta) * ((KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b)) ≤
          (3 + a) * (1 / r) ^ 2 / 8 ∧
        2 * (1 + eta) * ((KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b)) +
          (3 + a) / 2 * ((S.card : ℝ) / r - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := by
  intro r eta N z TQ U H gH KP KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hcp := maximizer_clique_pressure hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  obtain ⟨hp1, hTP0, hpress0⟩ := hcp
  have hrep := positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hsumT0, -⟩ := hrep
  set pm := (S.card : ℝ) / r with hpmdef
  have hTP : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r = pm := hTP0
  have hsumT : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = N := hsumT0
  have hNr : (n : ℝ) / r = N := by simp only [N]; ring
  have hpress : pm ^ 2 / (pm - 1) = N + (1 - a) + (U - TQ) := by rw [← hNr]; exact hpress0
  have hs : 0 ≤ N - pm - b := by linarith
  have hbot0 := two_clique_replacement_bottom N (1 - a) (U - TQ) pm b (N - pm - b) hb hp1
    ⟨hb0, hb1⟩ hs hpress hbeq rfl
  have hvec : (![Real.sqrt pm, Real.sqrt b, Real.sqrt (N - pm - b)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![pm, b, N - pm - b] i) := by
    funext i
    fin_cases i <;> simp
  rw [hvec] at hbot0
  have hDP := positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
    · exact le_rfl
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    push Not at h0
    have : (S.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
    rw [hpmdef, this, zero_div] at hp1
    linarith
  have hk := card_le_clique_root (positiveMask z H) hDP hnnP S hSne hcl
  have hqP : pm ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      hDP).eigenvalues) := by
    rw [weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP, hpmdef]
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hr.le)
  have hpbN : pm + b ≤ N := by linarith
  exact two_clique_D91_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY pm b (by linarith)
    hqP hb0 (by linarith) hpbN hKQ hbot0

/-- The replacement inputs for the actual clique mass `p = |S|/r` at a positive-sum maximizer:
`1 < p`, `p + b ≤ N`, `p` at most the weighted top, and bottom eigenvalue `-1` (§6.5). -/
lemma maximizer_clique_replacement_inputs {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 ≤ b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ →
      1 < (S.card : ℝ) / r ∧ (S.card : ℝ) / r + b ≤ N ∧
      (S.card : ℝ) / r ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r)
        (positiveMask z H) (positiveMask_isHermitian z _
          (endpointDeficit_isHermitian a A hA))).eigenvalues) ∧
      orderedValue (weightedComplement_isHermitian (diagonal ![(S.card : ℝ) / r, b, 0])
        (isHermitian_diagonal_of_self_adjoint ![(S.card : ℝ) / r, b, 0]
          (by simp [IsSelfAdjoint, star_trivial]))
        (1 - a) (fun i => Real.sqrt (![(S.card : ℝ) / r, b, N - (S.card : ℝ) / r - b] i))).neg
          (Fin.last 2) = -1 := by
  intro r N z TQ U H S hS hcl b hb0 hb1 hbT hbeq
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hcp := maximizer_clique_pressure hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  obtain ⟨hp1, hTP0, hpress0⟩ := hcp
  have hrep := positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hsumT0, -⟩ := hrep
  set pm := (S.card : ℝ) / r with hpmdef
  have hTP : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r = pm := hTP0
  have hsumT : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = N := hsumT0
  have hNr : (n : ℝ) / r = N := by simp only [N]; ring
  have hpress : pm ^ 2 / (pm - 1) = N + (1 - a) + (U - TQ) := by rw [← hNr]; exact hpress0
  have hs : 0 ≤ N - pm - b := by linarith
  have hbot0 := two_clique_replacement_bottom N (1 - a) (U - TQ) pm b (N - pm - b) hb hp1
    ⟨hb0, hb1⟩ hs hpress hbeq rfl
  have hvec : (![Real.sqrt pm, Real.sqrt b, Real.sqrt (N - pm - b)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![pm, b, N - pm - b] i) := by
    funext i
    fin_cases i <;> simp
  rw [hvec] at hbot0
  have hDP := positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
    · exact le_rfl
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    push Not at h0
    have : (S.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
    rw [hpmdef, this, zero_div] at hp1
    linarith
  have hk := card_le_clique_root (positiveMask z H) hDP hnnP S hSne hcl
  have hqP : pm ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      hDP).eigenvalues) := by
    rw [weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP, hpmdef]
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hr.le)
  have hpbN : pm + b ≤ N := by linarith
  exact ⟨hp1, hpbN, hqP, hbot0⟩

/-- **(D2.1) with (D6.1) for the actual clique mass** at a positive-sum maximizer (§10.1): with
`p = |S|/r`, `0 < b`, and the middle root `m0` (`U = p - m0`, `V = b - m0`),
`c[(U(p - N/c)^2 + V(b - N/c)^2)/(U + V)] + beta U V + 2(1 + eta) kappa ≤ c (h d_*)^2`. -/
lemma maximizer_clique_D21_D61 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      ∃ m0 : ℝ,
        m0 = twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b) ∧
        0 ≤ m0 ∧ m0 < b ∧
        0 ≤ (KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b) ∧
        (3 + a) * (((S.card : ℝ) / r - m0) / ((S.card : ℝ) / r + b - 2 * m0) *
            ((S.card : ℝ) / r - N / (3 + a)) ^ 2 +
          (b - m0) / ((S.card : ℝ) / r + b - 2 * m0) * (b - N / (3 + a)) ^ 2) +
          (1 - a) * ((S.card : ℝ) / r - m0) * (b - m0) +
          2 * (1 + eta) * ((KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b)) ≤
        (3 + a) * ((1 / r) * integerDistance ((n : ℝ) / (3 + a))) ^ 2 := by
  intro r eta N z TQ U H gH KP KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hin := maximizer_clique_replacement_inputs hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
    b hb0.le hb1 hbT hbeq
  obtain ⟨hp1, hpbN0, hqP, hbot⟩ := hin
  set pm := (S.card : ℝ) / r with hpmdef
  have hpbN : pm + b ≤ N := hpbN0
  have hD61 := two_clique_D61_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY pm b
    (by linarith) hqP hb0.le hpbN hKQ
  obtain ⟨hk0, hD⟩ := hD61
  set Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![pm, b, 0])
    (isHermitian_diagonal_of_self_adjoint ![pm, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (1 - a) (fun i => Real.sqrt (![pm, b, N - pm - b] i))).neg.eigenvalues) with hLhat
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  set kappa := (KP - cliqueCost eta pm) + (KQ - cliqueCost eta b) with hkappa
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
      2 * (1 + eta) * kappa ≤ (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hk0' : 0 ≤ kappa := hk0
  have ha' : -1 < a ∧ a < 1 := ⟨by linarith [ha.1], ha.2⟩
  have hspread := twoCliqueCompression_spread_of_bottom a pm b (N - pm - b) ha.2 (by linarith)
    hb0.le hbot
  have hdef := twoCliqueCompression_deficit a pm b (N - pm - b) ha' (by linarith) hb0.le
    (by linarith)
  obtain ⟨hm0, hmb⟩ := twoCliqueMiddle_bounds a pm b (N - pm - b) ha' (by linarith) hb0
    (by linarith) (by linarith)
  have hsec := twoCliqueMiddle_secular a pm b (N - pm - b) ha' (by linarith) hb0 (by linarith)
    (by linarith)
  set m0 := twoCliqueMiddle a pm b (N - pm - b) with hm0def
  have hN' : pm + b + (N - pm - b) = pm + b + (2 - (1 - a)) * m0 + m0 ^ 2 / (pm - m0) +
      m0 ^ 2 / (b - m0) := by linear_combination hsec
  have hid := two_cliques_deficit (1 - a) ⟨hb, by linarith [ha.1]⟩ (pm + b + (N - pm - b)) pm b m0
    (by linarith) hmb hN'
  rw [hid] at hdef
  have hNsum : pm + b + (N - pm - b) = N := by ring
  have h4 : (4 : ℝ) - (1 - a) = 3 + a := by ring
  rw [hNsum, hspread, h4] at hdef
  have hsq : ((1 - a) * (Lhat + 1)) ^ 2 = (1 - a) ^ 2 * (Lhat + 1) ^ 2 := by ring
  rw [hsq] at hdef
  refine ⟨m0, hm0def, hm0, hmb, hk0', ?_⟩
  linarith

/-- §10.1, scalar form: grid points `j h` are at distance at least `h d_*` from `x = (n/c) h`. -/
lemma grid_distance_lower (c h : ℝ) (hh : 0 < h) (n : ℕ) (j : ℤ) :
    h * integerDistance ((n : ℝ) / c) ≤ |(j : ℝ) * h - (n : ℝ) / c * h| := by
  have h1 : |(j : ℝ) * h - (n : ℝ) / c * h| = |(n : ℝ) / c - j| * h := by
    rw [show (j : ℝ) * h - (n : ℝ) / c * h = ((j : ℝ) - (n : ℝ) / c) * h by ring, abs_mul,
      abs_of_pos hh, abs_sub_comm]
  rw [h1, mul_comm h]
  exact mul_le_mul_of_nonneg_right (round_le ((n : ℝ) / c) j) hh.le

/-- **§10.1 and (D10.1), (D10.2), scalar form.** From (D2.1)+(D6.1) with the first clique a grid
point `P = k h`, `m0 < B < P` and (D9.1) `(P - x)^2 ≤ h^2/2`: `|B - x| < h d_*`, `x < P`,
`P - h < B`, and `kappa' + beta U V ≤ c w (h d_*)^2` with `w = V/(U+V)`. -/
lemma clique_location_scalar (c h beta kap P B m0 : ℝ) (n : ℕ) (k : ℤ) (hc : 0 < c)
    (hh : 0 < h) (hbeta : 0 < beta) (hkap : 0 ≤ kap) (hP : P = k * h) (hmB : m0 < B) (hBP : B < P)
    (hmain : c * ((P - m0) / (P + B - 2 * m0) * (P - (n : ℝ) / c * h) ^ 2 +
        (B - m0) / (P + B - 2 * m0) * (B - (n : ℝ) / c * h) ^ 2) +
        beta * (P - m0) * (B - m0) + kap ≤ c * (h * integerDistance ((n : ℝ) / c)) ^ 2)
    (hD91 : (P - (n : ℝ) / c * h) ^ 2 ≤ h ^ 2 / 2) :
    |B - (n : ℝ) / c * h| < h * integerDistance ((n : ℝ) / c) ∧ (n : ℝ) / c * h < P ∧
      P - h < B ∧
      kap + beta * (P - m0) * (B - m0) ≤
        c * ((B - m0) / (P + B - 2 * m0)) * (h * integerDistance ((n : ℝ) / c)) ^ 2 := by
  set x := (n : ℝ) / c * h with hx
  set e := h * integerDistance ((n : ℝ) / c) with he
  have he0 : 0 ≤ e := mul_nonneg hh.le (abs_nonneg _)
  have hU : 0 < P - m0 := by linarith
  have hV : 0 < B - m0 := by linarith
  have hS : 0 < P + B - 2 * m0 := by linarith
  have hsum1 : (P - m0) / (P + B - 2 * m0) + (B - m0) / (P + B - 2 * m0) = 1 := by
    rw [← add_div, show P - m0 + (B - m0) = P + B - 2 * m0 by ring, div_self hS.ne']
  have hwU : 0 < (P - m0) / (P + B - 2 * m0) := div_pos hU hS
  have hwV : 0 < (B - m0) / (P + B - 2 * m0) := div_pos hV hS
  have hgP : e ≤ |P - x| := by
    have := grid_distance_lower c h hh n k
    rw [← hP] at this
    exact this
  have hgP2 : e ^ 2 ≤ (P - x) ^ 2 := by
    have := mul_self_le_mul_self he0 hgP
    rw [abs_mul_abs_self] at this
    nlinarith
  set A1 := (P - x) ^ 2 - e ^ 2 with hA1
  set A2 := (B - x) ^ 2 - e ^ 2 with hA2
  have hexp : c * ((P - m0) / (P + B - 2 * m0) * (P - x) ^ 2 +
      (B - m0) / (P + B - 2 * m0) * (B - x) ^ 2) - c * e ^ 2 =
      c * ((P - m0) / (P + B - 2 * m0)) * A1 + c * ((B - m0) / (P + B - 2 * m0)) * A2 := by
    have : c * e ^ 2 = c * ((P - m0) / (P + B - 2 * m0) + (B - m0) / (P + B - 2 * m0)) * e ^ 2 := by
      rw [hsum1, mul_one]
    rw [this, hA1, hA2]
    ring
  have hT1 : 0 ≤ c * ((P - m0) / (P + B - 2 * m0)) * A1 :=
    mul_nonneg (mul_pos hc hwU).le (by rw [hA1]; linarith)
  have hUV : 0 < beta * (P - m0) * (B - m0) := by positivity
  have hcV : 0 < c * ((B - m0) / (P + B - 2 * m0)) := mul_pos hc hwV
  have hT2 : c * ((B - m0) / (P + B - 2 * m0)) * A2 < 0 := by linarith
  have hA2neg : A2 < 0 := by
    by_contra hge
    push Not at hge
    linarith [mul_nonneg hcV.le hge]
  have hBx2 : (B - x) ^ 2 < e ^ 2 := by rw [hA2] at hA2neg; linarith
  have hBx : |B - x| < e := abs_lt_of_sq_lt_sq hBx2 he0
  have hxP : x < P := by
    by_contra hle
    push Not at hle
    have h1 : x - P < x - B := by linarith
    have h2 : 0 ≤ x - P := by linarith
    have h3 : (x - P) ^ 2 < (x - B) ^ 2 := by nlinarith
    nlinarith
  have hPh : P - x < h := by
    by_contra hge
    push Not at hge
    nlinarith
  have hgP' : e ≤ |((k - 1 : ℤ) : ℝ) * h - x| := grid_distance_lower c h hh n (k - 1)
  have hcast : ((k - 1 : ℤ) : ℝ) * h - x = P - h - x := by rw [hP]; push_cast; ring
  rw [hcast, abs_of_neg (by linarith)] at hgP'
  have hBlow : x - e < B := by linarith [(abs_lt.mp hBx).1]
  refine ⟨hBx, hxP, by linarith, ?_⟩
  have hwe : c * ((B - m0) / (P + B - 2 * m0)) * A2 ≥
      -(c * ((B - m0) / (P + B - 2 * m0)) * e ^ 2) := by
    rw [hA2]
    nlinarith [sq_nonneg (B - x)]
  linarith

/-- **§10.1 at a positive-sum maximizer**: in the two-clique case with the first component a
clique on `S` (`p = |S|/r`) and `0 < b`, `|b - N/c| < h d_*`, `N/c < p`, `p - h < b` (D10.1),
`b` is not a multiple of `h` (the integral case is excluded), and (D10.2) holds. -/
lemma maximizer_clique_location {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      |b - N / (3 + a)| < 1 / r * integerDistance ((n : ℝ) / (3 + a)) ∧
        N / (3 + a) < (S.card : ℝ) / r ∧ (S.card : ℝ) / r - 1 / r < b ∧
        (∀ j : ℤ, b ≠ (j : ℝ) * (1 / r)) ∧
        ∃ m0 : ℝ,
        m0 = twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b) ∧
        0 ≤ m0 ∧ m0 < b ∧
          2 * (1 + eta) * ((KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b)) +
            (1 - a) * ((S.card : ℝ) / r - m0) * (b - m0) ≤
          (3 + a) * ((b - m0) / ((S.card : ℝ) / r + b - 2 * m0)) *
            (1 / r * integerDistance ((n : ℝ) / (3 + a))) ^ 2 := by
  intro r eta N z TQ U H gH KP KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hfull := maximizer_clique_D21_D61 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨m0, hm0eq, hm0, hmb, hk0, hmain⟩ := hfull
  have hD91 := maximizer_clique_D91 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0.le hb1
    hbT hbeq hKQ
  obtain ⟨hD91a, -, -⟩ := hD91
  have hin := maximizer_clique_replacement_inputs hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
    b hb0.le hb1 hbT hbeq
  obtain ⟨hp1, -, -, -⟩ := hin
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  set pm := (S.card : ℝ) / r with hpmdef
  set kappa := (KP - cliqueCost eta pm) + (KQ - cliqueCost eta b) with hkappa
  have hk0' : 0 ≤ kappa := hk0
  have hxN : N / (3 + a) = (n : ℝ) / (3 + a) * (1 / r) := by simp only [N]; ring
  have hmain' : (3 + a) * ((pm - m0) / (pm + b - 2 * m0) * (pm - (n : ℝ) / (3 + a) * (1 / r)) ^ 2 +
      (b - m0) / (pm + b - 2 * m0) * (b - (n : ℝ) / (3 + a) * (1 / r)) ^ 2) +
      (1 - a) * (pm - m0) * (b - m0) + 2 * (1 + eta) * kappa ≤
      (3 + a) * (1 / r * integerDistance ((n : ℝ) / (3 + a))) ^ 2 := by
    rw [← hxN]
    exact hmain
  have hD91' : (pm - (n : ℝ) / (3 + a) * (1 / r)) ^ 2 ≤ (1 / r) ^ 2 / 2 := by
    rw [← hxN]
    exact hD91a
  have hP : pm = ((S.card : ℤ) : ℝ) * (1 / r) := by rw [hpmdef]; push_cast; ring
  obtain ⟨hloc, hxP, hPh, hD102⟩ := clique_location_scalar (3 + a) (1 / r) (1 - a)
    (2 * (1 + eta) * kappa) pm b m0 n (S.card : ℤ) hc (by positivity) hb (by positivity) hP hmb
    (by linarith) hmain' hD91'
  rw [← hxN] at hloc hxP
  refine ⟨hloc, hxP, hPh, ?_, m0, hm0eq, hm0, hmb, hD102⟩
  intro j hj
  have hg := grid_distance_lower (3 + a) (1 / r) (by positivity) n j
  rw [← hj, ← hxN] at hg
  linarith

/-- The negative-side equation at a positive-sum maximizer: with `u = -z` on the negative side,
`(K_Q u)_i = u_i - 1` for every negative vertex `i`, for the masked deficit `K_Q` (§6.5). -/
lemma maximizer_negative_equation {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    (∀ i, z i ≠ 0) ∧ (∀ i j, z i * z j < 0 → H i j = 0) ∧
      ∀ i, z i < 0 → kernelAction (fun _ => 1 / r) (negativeMask z H)
        (fun j => if z j < 0 then -z j else 0) i = -z i - 1 := by
  intro r z H
  have hneg := positive_maximizer_negative_root hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨hz0, -, hnz0, -⟩ := hneg
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  refine ⟨hnz, hcut, fun i hzi => ?_⟩
  have hterm : ∀ j, 1 / r * (negativeMask z H i j * (if z j < 0 then -z j else 0)) =
      -(1 / r * (H i j * z j)) := by
    intro j
    by_cases hj : z j < 0
    · simp only [negativeMask, hzi, hj, and_self, ite_true]
      ring
    · have hzj : 0 < z j := lt_of_le_of_ne (not_lt.mp hj) (hnz j).symm
      simp only [negativeMask, hj, and_false, ite_false]
      rw [hcut i j (mul_neg_of_neg_of_pos hzi hzj)]
      ring
  have hK : kernelAction (fun _ => 1 / r) (negativeMask z H)
      (fun j => if z j < 0 then -z j else 0) i = -kernelAction (fun _ => 1 / r) H z i := by
    simp only [kernelAction]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_neg_distrib]
  rw [hK, hz i]
  ring

/-- **§10.2, `m h ≥ b`** at a positive-sum maximizer: the active vertices of the second
component carry mass at least `b` (isolated negative vertices have `u = 1` and do not change
`G_Q`), so with (D10.1) `(k-1)h < b` the active count satisfies `m ≥ k`. -/
lemma maximizer_second_active_mass {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      ∀ b : ℝ, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → b ≤ (T.card : ℝ) / r := by
  intro r z H TQ U T hT b hb0 hb1 hbeq
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have heqn := maximizer_negative_equation hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hnz0, -, hK0⟩ := heqn
  have hnz : ∀ i, z i ≠ 0 := hnz0
  set g : Fin n → ℝ := fun j => if z j < 0 then -z j else 0 with hgdef
  have hK : ∀ i, z i < 0 → kernelAction (fun _ => 1 / r) (negativeMask z H) g i = -z i - 1 :=
    hK0
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hD : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
      apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
    · exact ⟨le_rfl, zero_le_one⟩
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hout : ∀ i ∉ T, ∀ j, negativeMask z H i j = 0 := by
    intro i hi j
    rcases hbinN i j with h | h
    · exact h
    · exact absurd ((hT i).mpr ⟨j, h⟩) hi
  have hTneg : ∀ i ∈ T, z i < 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    by_contra hge
    simp [negativeMask, hge] at hj
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    simp only [hgdef]
    split_ifs with h
    · linarith
    · exact le_rfl
  set g' : Fin n → ℝ := fun j => if j ∈ T then g j else 0 with hg'def
  have hcol : ∀ i j, negativeMask z H i j * g' j = negativeMask z H i j * g j := by
    intro i j
    by_cases hj : j ∈ T
    · simp [hg'def, hj]
    · rw [hsymmN i j, hout j hj i]
      ring
  have heq' : ∀ i ∈ T, kernelAction (fun _ => 1 / r) (negativeMask z H) g' i = g' i - 1 := by
    intro i hi
    have h1 : kernelAction (fun _ => 1 / r) (negativeMask z H) g' i =
        kernelAction (fun _ => 1 / r) (negativeMask z H) g i := by
      simp only [kernelAction]
      exact Finset.sum_congr rfl fun j _ => by rw [hcol i j]
    rw [h1, hK i (hTneg i hi)]
    simp only [hg'def, hi, ite_true, hgdef, hTneg i hi]
  obtain ⟨-, hcmp⟩ := set_resolvent_mass (fun _ => 1 / r) (fun _ => by positivity)
    (negativeMask z H) hD T g' (fun j => by simp only [hg'def]; split_ifs; exacts [hg0 j, le_rfl])
    (fun i hi => by simp [hg'def, hi]) heq'
  have hiso : ∀ i, z i < 0 → i ∉ T → g i = 1 := by
    intro i hzi hi
    have h0 : kernelAction (fun _ => 1 / r) (negativeMask z H) g i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hout i hi j]; ring
    have := hK i hzi
    simp only [hgdef, hzi, ite_true]
    linarith
  have hterm : ∀ i, 1 / r * g i - (if z i < 0 then 1 / r else 0) =
      1 / r * g' i - (if i ∈ T then 1 / r else 0) := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hg'def, hi, ite_true, hTneg i hi]
    · by_cases hzi : z i < 0
      · rw [hiso i hzi hi]
        simp only [hg'def, hi, hzi, ite_true, ite_false]
        ring
      · simp only [hg'def, hgdef, hi, hzi, ite_false]
  have hUT : U - TQ = ∑ i, 1 / r * g' i - ∑ i ∈ T, 1 / r := by
    have h1 : U - TQ = ∑ i, (1 / r * g i - (if z i < 0 then 1 / r else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [h1, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hTw : ∑ i ∈ T, (1 : ℝ) / r = (T.card : ℝ) / r := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hTw] at hUT hcmp
  set Tw := (T.card : ℝ) / r with hTwdef
  have hTw0 : 0 ≤ Tw := by positivity
  by_contra hlt
  push Not at hlt
  have hTw1 : Tw < 1 := by linarith
  have hle := hcmp hTw1
  rw [← hUT, ← hbeq] at hle
  have h1b : 0 < 1 - b := by linarith
  have h1T : 0 < 1 - Tw := by linarith
  have hb0' : 0 < b := lt_of_le_of_lt hTw0 hlt
  have hkey : b ^ 2 * (1 - Tw) - Tw ^ 2 * (1 - b) = (b - Tw) * (b + Tw * (1 - b)) := by ring
  have hpos : 0 < (b - Tw) * (b + Tw * (1 - b)) :=
    mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hb0' (mul_nonneg hTw0 h1b.le))
  have hlt2 : Tw ^ 2 / (1 - Tw) < b ^ 2 / (1 - b) := by
    rw [div_lt_div_iff₀ h1T h1b]
    linarith
  linarith

/-- **`m ≥ k`** at a positive-sum maximizer (§10.2): in the clique case with `0 < b`, the active
count `m` of the second component is at least the clique size `k = |S|`. -/
lemma maximizer_second_count_ge {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      S.card ≤ T.card := by
  intro r eta z TQ U H gH KQ S hS hcl T hT b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hloc := maximizer_clique_location hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨-, -, hlow, -⟩ := hloc
  have hmass := maximizer_second_active_mass hn a ha A hA hbox hmax p hx hbottom hY T hT b hb0.le
    hb1 hbeq
  have h1 : (S.card : ℝ) / r - 1 / r < (T.card : ℝ) / r := lt_of_lt_of_le hlow hmass
  have h2 : (S.card : ℝ) - 1 < T.card := by
    have := mul_lt_mul_of_pos_right h1 hr
    rwa [sub_mul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne',
      div_mul_cancel₀ _ hr.ne'] at this
  have h3 : S.card < T.card + 1 := by exact_mod_cast (by linarith : (S.card : ℝ) < T.card + 1)
  omega

/-- (D10.1) as a ratio: `p - h < b` with `p = k h` gives `1 - 1/k < b/p`. -/
lemma clique_ratio_lower (k h b : ℝ) (hk : 0 < k) (hh : 0 < h) (hlow : k * h - h < b) :
    1 - 1 / k < b / (k * h) := by
  have hp : 0 < k * h := mul_pos hk hh
  have h1 : 1 - 1 / k = (k * h - h) / (k * h) := by field_simp
  rw [h1]
  exact div_lt_div_of_pos_right hlow hp

/-- **(D10.3), scalar form** (§10.3): with `p = 1 + s`, `b = 1 - t`, the pressure equation
`p^2/(p-1) = N + (4 - c) + b^2/(1-b)`, `N < c p` and `N ≥ c(p - h/sqrt 2)` with `h = p/k` give
`1 - s/t < s(3s + t)` and `s/t < 1 + s((2 sqrt 2/k)(1 + s) - 2s)`. -/
lemma pressure_D103 (c N s t k h : ℝ) (hc3 : 3 < c) (hc4 : c < 4) (hs : 0 < s) (ht : 0 < t)
    (hk : 0 < k) (hh : h = (1 + s) / k)
    (hpress : (1 + s) ^ 2 / s = N + (4 - c) + (1 - t) ^ 2 / t) (hNlt : N < c * (1 + s))
    (hNge : c * ((1 + s) - h * Real.sqrt 2 / 2) ≤ N) :
    1 - s / t < s * (3 * s + t) ∧
      s / t < 1 + s * ((2 * Real.sqrt 2 / k) * (1 + s) - 2 * s) := by
  have h1 : (1 + s) ^ 2 / s = 1 / s + 2 + s := by field_simp; ring
  have h2 : (1 - t) ^ 2 / t = 1 / t - 2 + t := by field_simp; ring
  have h3 : 1 / s - 1 / t = N - c - s + t := by linarith
  have h4 : 1 - s / t = s * (N - c - s + t) := by
    rw [← h3, mul_sub, mul_one_div_cancel hs.ne', mul_one_div]
  have hh0 : 0 < h := by rw [hh]; positivity
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rw [h4]
    have : N - c - s + t < (c - 1) * s + t := by linarith
    have h5 : s * (N - c - s + t) < s * ((c - 1) * s + t) := mul_lt_mul_of_pos_left this hs
    have h6 : s * ((c - 1) * s + t) ≤ s * (3 * s + t) := by
      have := mul_pos (sub_pos.mpr hc4) (mul_pos hs hs)
      nlinarith
    linarith
  · have h5 : s / t = 1 - s * (N - c - s + t) := by linarith
    rw [h5]
    have h6 : (2 * Real.sqrt 2 / k) * (1 + s) = 2 * Real.sqrt 2 * h := by rw [hh]; ring
    rw [h6]
    have h7 : -(N - c - s + t) < 2 * Real.sqrt 2 * h - 2 * s := by
      have : c * h * Real.sqrt 2 / 2 < 4 * h * Real.sqrt 2 / 2 := by
        have := mul_lt_mul_of_pos_right hc4 (mul_pos hh0 hs2)
        linarith
      nlinarith
    nlinarith

/-- **§10.3 inputs at a positive-sum maximizer**: in the clique case with `0 < b`, put
`s = p - 1`, `t = 1 - b`, `k = |S|` (`p = k/r`). Then `0 < s`, `0 < t`, `1 - 1/k < b/p`,
`(k - 1) h < b`, and both halves of (D10.3). -/
lemma maximizer_clique_D103 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      0 < (S.card : ℝ) / r - 1 ∧ 0 < 1 - b ∧
        1 - 1 / (S.card : ℝ) < (1 - (1 - b)) / (1 + ((S.card : ℝ) / r - 1)) ∧
        ((S.card : ℝ) - 1) * (1 / r) < 1 - (1 - b) ∧
        1 - ((S.card : ℝ) / r - 1) / (1 - b) <
          ((S.card : ℝ) / r - 1) * (3 * ((S.card : ℝ) / r - 1) + (1 - b)) ∧
        ((S.card : ℝ) / r - 1) / (1 - b) < 1 + ((S.card : ℝ) / r - 1) *
          ((2 * Real.sqrt 2 / (S.card : ℝ)) * (1 + ((S.card : ℝ) / r - 1)) -
            2 * ((S.card : ℝ) / r - 1)) := by
  intro r eta z TQ U H gH KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hloc := maximizer_clique_location hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨-, hxP0, hlow, -⟩ := hloc
  have hD91 := maximizer_clique_D91 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0.le hb1
    hbT hbeq hKQ
  obtain ⟨hD91a, -, -⟩ := hD91
  have hcp := maximizer_clique_pressure hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  obtain ⟨hp1, -, hpress0⟩ := hcp
  set pm := (S.card : ℝ) / r with hpmdef
  set N := (n : ℝ) * (1 / r) with hNdef
  have hxP : N / (3 + a) < pm := hxP0
  have hD91' : (pm - N / (3 + a)) ^ 2 ≤ (1 / r) ^ 2 / 2 := hD91a
  have hNr : (n : ℝ) / r = N := by rw [hNdef]; ring
  have hpress : pm ^ 2 / (pm - 1) = N + (1 - a) + (U - TQ) := by rw [← hNr]; exact hpress0
  have hk0 : (0 : ℝ) < S.card := by
    by_contra h0
    push Not at h0
    have : (S.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [hpmdef, this, zero_div] at hp1
    linarith
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hs : 0 < pm - 1 := by linarith
  have ht : 0 < 1 - b := by linarith
  have hh : 1 / r = (1 + (pm - 1)) / (S.card : ℝ) := by
    rw [show 1 + (pm - 1) = pm by ring, hpmdef]
    field_simp
  have hpress' : (1 + (pm - 1)) ^ 2 / (pm - 1) =
      N + (4 - (3 + a)) + (1 - (1 - b)) ^ 2 / (1 - b) := by
    rw [show 1 + (pm - 1) = pm by ring, show 1 - (1 - b) = b by ring,
      show (4 : ℝ) - (3 + a) = 1 - a by ring, hbeq]
    exact hpress
  have hNlt : N < (3 + a) * (1 + (pm - 1)) := by
    rw [show 1 + (pm - 1) = pm by ring]
    have := (div_lt_iff₀ hc).mp hxP
    linarith
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgap : pm - N / (3 + a) ≤ 1 / r * Real.sqrt 2 / 2 := by
    by_contra hgt
    push Not at hgt
    have h0 : 0 ≤ 1 / r * Real.sqrt 2 / 2 := by positivity
    have h1 : (1 / r * Real.sqrt 2 / 2) ^ 2 < (pm - N / (3 + a)) ^ 2 := by nlinarith
    have h2 : (1 / r * Real.sqrt 2 / 2) ^ 2 = (1 / r) ^ 2 / 2 := by
      rw [div_pow, mul_pow, hsq2]
      ring
    linarith
  have hNge : (3 + a) * ((1 + (pm - 1)) - 1 / r * Real.sqrt 2 / 2) ≤ N := by
    rw [show 1 + (pm - 1) = pm by ring]
    have h3 : N / (3 + a) * (3 + a) = N := div_mul_cancel₀ N hc.ne'
    nlinarith
  obtain ⟨hD103a, hD103b⟩ := pressure_D103 (3 + a) N (pm - 1) (1 - b) (S.card : ℝ) (1 / r)
    (by linarith [ha.1]) (by linarith [ha.2]) hs ht hk0 hh hpress' hNlt hNge
  have hratio := clique_ratio_lower (S.card : ℝ) (1 / r) b hk0 (by positivity)
    (by rw [show (S.card : ℝ) * (1 / r) = pm by rw [hpmdef]; ring]; exact hlow)
  refine ⟨hs, ht, ?_, ?_, hD103a, hD103b⟩
  · rw [show 1 - (1 - b) = b by ring, show 1 + (pm - 1) = pm by ring,
      show pm = (S.card : ℝ) * (1 / r) by rw [hpmdef]; ring]
    exact hratio
  · rw [show 1 - (1 - b) = b by ring]
    have : (S.card : ℝ) * (1 / r) = pm := by rw [hpmdef]; ring
    rw [sub_mul, one_mul, this]
    exact hlow

/-- **§10.4, scalar form**: from (D10.2) `kap + beta U V ≤ (4 - beta) w (h d)^2` with
`w = V/(U+V)`, `d ≤ 1/2`, put `A_* = 1/4 + U(U+V)/h^2`. Then `kap ≤ w h^2 (1 - beta A_*)`,
`beta A_* ≤ 1`, and for `V ≤ U` also `kap ≤ h^2 (1 - beta A_*)/2`. -/
lemma allowed_saving_scalar (beta h d U V kap : ℝ) (hbeta : 0 < beta) (hb4 : beta < 4)
    (hh : 0 < h) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hkap : 0 ≤ kap) (hD102 : kap + beta * U * V ≤ (4 - beta) * (V / (U + V)) * (h * d) ^ 2) :
    kap ≤ V / (U + V) * h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) ∧
      beta * (1 / 4 + U * (U + V) / h ^ 2) ≤ 1 ∧
      kap ≤ h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) / 2 := by
  have hUV : 0 < U + V := by linarith
  have hw : 0 < V / (U + V) := div_pos hV hUV
  have hw2 : V / (U + V) ≤ 1 / 2 := by
    rw [div_le_iff₀ hUV]
    linarith
  have hd2 : (h * d) ^ 2 ≤ h ^ 2 / 4 := by
    have : d ^ 2 ≤ 1 / 4 := by nlinarith
    rw [mul_pow]
    nlinarith [sq_nonneg h]
  have hc : 0 < (4 - beta) * (V / (U + V)) := mul_pos (by linarith) hw
  have hstep : kap + beta * U * V ≤ (4 - beta) * (V / (U + V)) * (h ^ 2 / 4) :=
    le_trans hD102 (mul_le_mul_of_nonneg_left hd2 hc.le)
  have hUVw : beta * U * V = V / (U + V) * h ^ 2 * (beta * (U * (U + V) / h ^ 2)) := by
    field_simp
  have hmain : kap ≤ V / (U + V) * h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) := by
    have : V / (U + V) * h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) =
        (4 - beta) * (V / (U + V)) * (h ^ 2 / 4) -
          V / (U + V) * h ^ 2 * (beta * (U * (U + V) / h ^ 2)) := by ring
    rw [this]
    linarith
  have hwh : 0 < V / (U + V) * h ^ 2 := mul_pos hw (by positivity)
  have hA : beta * (1 / 4 + U * (U + V) / h ^ 2) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have : V / (U + V) * h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg hwh (by linarith)
    linarith
  refine ⟨hmain, hA, ?_⟩
  have h1 : 0 ≤ h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) :=
    mul_nonneg (sq_nonneg h) (by linarith)
  calc kap ≤ V / (U + V) * h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) := hmain
    _ = V / (U + V) * (h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2))) := by ring
    _ ≤ 1 / 2 * (h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2))) :=
        mul_le_mul_of_nonneg_right hw2 h1
    _ = h ^ 2 * (1 - beta * (1 / 4 + U * (U + V) / h ^ 2)) / 2 := by ring

/-- **§10.4 at a positive-sum maximizer**: in the clique case with `0 < b`, with the middle root
`m0`, `U = p - m0`, `V = b - m0` and `A_* = 1/4 + U(U+V)/h^2`: `beta A_* ≤ 1` and (D10.5)
`0 ≤ kappa ≤ h^2 (1 - beta A_*)/4`. -/
lemma maximizer_clique_D105 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      ∃ m0 : ℝ,
        m0 = twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b) ∧
        0 ≤ m0 ∧ m0 < b ∧
        (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) * (((S.card : ℝ) / r - m0) + (b - m0)) /
          (1 / r) ^ 2) ≤ 1 ∧
        0 ≤ (KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b) ∧
        (KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b) ≤
          (1 / r) ^ 2 * (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
            (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := by
  intro r eta z TQ U H gH KP KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hloc := maximizer_clique_location hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨-, -, -, -, m0, hm0eq, hm0, hmb, hD102⟩ := hloc
  have hfull := maximizer_clique_D21_D61 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨-, -, -, -, hk0, -⟩ := hfull
  have hin := maximizer_clique_replacement_inputs hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
    b hb0.le hb1 hbT hbeq
  obtain ⟨hp1, -, -, -⟩ := hin
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  set pm := (S.card : ℝ) / r with hpmdef
  set kappa := (KP - cliqueCost eta pm) + (KQ - cliqueCost eta b) with hkappa
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  have hk0' : 0 ≤ kappa := hk0
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd2 : d ≤ 1 / 2 := abs_sub_round _
  have hD102' : 2 * (1 + eta) * kappa + (1 - a) * (pm - m0) * (b - m0) ≤
      (4 - (1 - a)) * ((b - m0) / ((pm - m0) + (b - m0))) * (1 / r * d) ^ 2 := by
    rw [show (4 : ℝ) - (1 - a) = 3 + a by ring, show (pm - m0) + (b - m0) = pm + b - 2 * m0 by ring]
    exact hD102
  obtain ⟨-, hA', hk2⟩ := allowed_saving_scalar (1 - a) (1 / r) d (pm - m0) (b - m0)
    (2 * (1 + eta) * kappa) hb (by linarith [ha.1]) (by positivity) hd0 hd2 (by linarith)
    (by linarith) (by linarith) (by positivity) hD102'
  refine ⟨m0, hm0eq, hm0, hmb, hA', hk0', ?_⟩
  have h2 : 2 * kappa ≤ 2 * (1 + eta) * kappa := by nlinarith
  linarith

/-- **(D10.4), scalar form** (§10.3). The comparison cubic has roots `-1` (the pressure
equation) and `-m` (the secular equation); with its third root `L` from Vieta,
`(N + beta(1 + m - b)) s U = p^2 (p - b)` and `(N + beta(1 + m - p)) t V = b^2 (p - b)`, where
`s = p - 1`, `t = 1 - b`, `U = p - m`, `V = b - m`. With `N < (4 - beta) p` and `p = k h` these give
`A_* = 1/4 + U(U+V)/h^2 > 1/4 + (k^2/16)((1 + t/s)^2 + 4 (b/p)^2)`. -/
lemma D104_scalar (beta N p b m k h : ℝ) (hbeta : 0 < beta) (hh : 0 < h)
    (hp : p = k * h) (hm0 : 0 ≤ m) (hmb : m < b) (hb1 : b < 1) (hp1 : 1 < p)
    (hpress : p ^ 2 / (p - 1) = N + beta + b ^ 2 / (1 - b))
    (hsec : N = p + b + (2 - beta) * m + m ^ 2 / (p - m) + m ^ 2 / (b - m))
    (hNlt : N < (4 - beta) * p) :
    1 / 4 + k ^ 2 / 16 * ((1 + (1 - b) / (p - 1)) ^ 2 + 4 * (b / p) ^ 2) <
      1 / 4 + (p - m) * ((p - m) + (b - m)) / h ^ 2 := by
  have hs : 0 < p - 1 := by linarith
  have ht : 0 < 1 - b := by linarith
  have hU : 0 < p - m := by linarith
  have hV : 0 < b - m := by linarith
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  have hsne : p - 1 ≠ 0 := hs.ne'
  have htne : 1 - b ≠ 0 := ht.ne'
  have hUne : p - m ≠ 0 := hU.ne'
  have hVne : b - m ≠ 0 := hV.ne'
  -- the pressure and secular equations without denominators
  have hpp : p ^ 2 * (1 - b) = (N + beta) * (p - 1) * (1 - b) + b ^ 2 * (p - 1) := by
    have h1 : p ^ 2 / (p - 1) * ((p - 1) * (1 - b)) =
        (N + beta + b ^ 2 / (1 - b)) * ((p - 1) * (1 - b)) := by rw [hpress]
    have e1 : p ^ 2 / (p - 1) * ((p - 1) * (1 - b)) = p ^ 2 * (1 - b) := by field_simp
    have e2 : (N + beta + b ^ 2 / (1 - b)) * ((p - 1) * (1 - b)) =
        (N + beta) * (p - 1) * (1 - b) + b ^ 2 * (p - 1) := by field_simp
    rw [e1, e2] at h1
    exact h1
  have hsc : (N - p - b) * (p - m) * (b - m) =
      (2 - beta) * m * (p - m) * (b - m) + m ^ 2 * (b - m) + m ^ 2 * (p - m) := by
    have h2 : N * ((p - m) * (b - m)) =
        (p + b + (2 - beta) * m + m ^ 2 / (p - m) + m ^ 2 / (b - m)) * ((p - m) * (b - m)) := by
      rw [← hsec]
    have e3 : (p + b + (2 - beta) * m + m ^ 2 / (p - m) + m ^ 2 / (b - m)) * ((p - m) * (b - m)) =
        (p + b) * ((p - m) * (b - m)) + (2 - beta) * m * (p - m) * (b - m) +
          m ^ 2 * (b - m) + m ^ 2 * (p - m) := by field_simp
    rw [e3] at h2
    linear_combination h2
  have hE1 : beta * (p - 1) * (1 - b) - p * (1 - b) + b * (p - 1) +
      (N - p - b) * (p - 1) * (1 - b) = 0 := by linear_combination (-1 : ℝ) * hpp
  have hE2 : -beta * m * (p - m) * (b - m) + p * m * (b - m) + b * m * (p - m) -
      (N - p - b) * (p - m) * (b - m) = 0 := by linear_combination (-1 : ℝ) * hsc
  -- the two evaluations of the cubic
  have hI1 : (N + beta * (1 + m - b)) * (p - 1) * (p - m) = p ^ 2 * (p - b) := by
    have h0 : (1 - m) * ((N + beta * (1 + m - b)) * (p - 1) * (p - m) - p ^ 2 * (p - b)) = 0 := by
      linear_combination (p - m) * hE1 - (p - 1) * hE2
    have h1m : (1 - m) ≠ 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left h1m
    linarith
  have hI2 : (N + beta * (1 + m - p)) * (1 - b) * (b - m) = b ^ 2 * (p - b) := by
    have h0 : (m - 1) * ((N + beta * (1 + m - p)) * (1 - b) * (b - m) - b ^ 2 * (p - b)) = 0 := by
      linear_combination (b - m) * hE1 - (b - 1) * hE2
    have h1m : (m - 1) ≠ 0 := by linarith
    have := (mul_eq_zero.mp h0).resolve_left h1m
    linarith
  -- the factors are positive and below 4p
  have hpb : 0 < p - b := by linarith
  have hLp4 : N + beta * (1 + m - b) < 4 * p := by
    have : beta * (1 + m - b) < beta * p := mul_lt_mul_of_pos_left (by linarith) hbeta
    linarith
  have hLb : N + beta * (1 + m - p) ≤ N + beta * (1 + m - b) := by
    have : beta * (1 + m - p) ≤ beta * (1 + m - b) :=
      mul_le_mul_of_nonneg_left (by linarith) hbeta.le
    linarith
  have hsU : 0 < (p - 1) * (p - m) := mul_pos hs hU
  have htV : 0 < (1 - b) * (b - m) := mul_pos ht hV
  have hXU : p * (p - b) < 4 * ((p - 1) * (p - m)) := by
    have h1 := mul_lt_mul_of_pos_right hLp4 hsU
    rw [← mul_assoc, hI1] at h1
    have e1 : p ^ 2 * (p - b) = p * (p * (p - b)) := by ring
    have e2 : 4 * p * ((p - 1) * (p - m)) = p * (4 * ((p - 1) * (p - m))) := by ring
    rw [e1, e2] at h1
    exact lt_of_mul_lt_mul_left h1 hp0.le
  have hYV : b ^ 2 * (p - b) < 4 * p * ((1 - b) * (b - m)) := by
    have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hLb hLp4) htV
    rw [← mul_assoc, hI2] at h1
    exact h1
  -- X < U and Y < V
  set X := p * (p - b) / (4 * (p - 1)) with hX
  set Y := b ^ 2 * (p - b) / (4 * p * (1 - b)) with hY
  have hX0 : 0 < X := by positivity
  have hY0 : 0 < Y := by positivity
  have hXU' : X < p - m := by
    rw [hX, div_lt_iff₀ (by positivity)]
    linarith
  have hYV' : Y < b - m := by
    rw [hY, div_lt_iff₀ (by positivity)]
    linarith
  have hXX : k ^ 2 / 16 * (1 + (1 - b) / (p - 1)) ^ 2 * h ^ 2 = X ^ 2 := by
    have e : 1 + (1 - b) / (p - 1) = (p - b) / (p - 1) := by field_simp; ring
    rw [e, hX, show k ^ 2 / 16 * ((p - b) / (p - 1)) ^ 2 * h ^ 2 =
      (k * h) ^ 2 * ((p - b) / (p - 1)) ^ 2 / 16 by ring, ← hp]
    field_simp
    norm_num
  have hXY : k ^ 2 / 16 * (4 * (b / p) ^ 2) * h ^ 2 ≤ X * Y := by
    have h1 : k ^ 2 / 16 * (4 * (b / p) ^ 2) * h ^ 2 = b ^ 2 / 4 := by
      rw [show k ^ 2 / 16 * (4 * (b / p) ^ 2) * h ^ 2 = (k * h) ^ 2 * (b / p) ^ 2 / 4 by ring,
        ← hp, div_pow]
      field_simp
    have h2 : X * Y = b ^ 2 * (p - b) ^ 2 / (16 * ((p - 1) * (1 - b))) := by
      rw [hX, hY]
      field_simp
      ring
    rw [h1, h2, le_div_iff₀ (by positivity)]
    have hamgm : 4 * ((p - 1) * (1 - b)) ≤ (p - b) ^ 2 := by
      have e : (p - b) ^ 2 - 4 * ((p - 1) * (1 - b)) = ((p - 1) - (1 - b)) ^ 2 := by ring
      linarith [sq_nonneg ((p - 1) - (1 - b))]
    have key : b ^ 2 / 4 * (16 * ((p - 1) * (1 - b))) = b ^ 2 * (4 * ((p - 1) * (1 - b))) := by
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hamgm (sq_nonneg b)
  have hUU : X ^ 2 + X * Y < (p - m) * ((p - m) + (b - m)) := by
    have h1 : X ^ 2 < (p - m) ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hX0.le hXU'
    have h2 : X * Y < (p - m) * (b - m) := mul_lt_mul'' hXU' hYV' hX0.le hY0.le
    have e : (p - m) * ((p - m) + (b - m)) = (p - m) ^ 2 + (p - m) * (b - m) := by ring
    rw [e]
    linarith
  have hh2 : 0 < h ^ 2 := by positivity
  have hfin : k ^ 2 / 16 * ((1 + (1 - b) / (p - 1)) ^ 2 + 4 * (b / p) ^ 2) * h ^ 2 <
      (p - m) * ((p - m) + (b - m)) := by
    have : k ^ 2 / 16 * ((1 + (1 - b) / (p - 1)) ^ 2 + 4 * (b / p) ^ 2) * h ^ 2 =
        k ^ 2 / 16 * (1 + (1 - b) / (p - 1)) ^ 2 * h ^ 2 +
          k ^ 2 / 16 * (4 * (b / p) ^ 2) * h ^ 2 := by ring
    rw [this, hXX]
    linarith
  have : k ^ 2 / 16 * ((1 + (1 - b) / (p - 1)) ^ 2 + 4 * (b / p) ^ 2) <
      (p - m) * ((p - m) + (b - m)) / h ^ 2 := by
    rw [lt_div_iff₀ hh2]
    exact hfin
  linarith

/-- **(D10.4) at a positive-sum maximizer**: in the clique case with `0 < b`, with
`s = p - 1`, `t = 1 - b`, `k = |S|` and the middle root `m0`,
`A_* = 1/4 + U(U+V)/h^2 > 1/4 + (k^2/16)((1 + t/s)^2 + 4((1-t)/(1+s))^2)`. -/
lemma maximizer_clique_D104 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      1 / 4 + (S.card : ℝ) ^ 2 / 16 * ((1 + (1 - b) / ((S.card : ℝ) / r - 1)) ^ 2 +
          4 * ((1 - (1 - b)) / (1 + ((S.card : ℝ) / r - 1))) ^ 2) <
        1 / 4 + ((S.card : ℝ) / r -
          twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b)) *
          (((S.card : ℝ) / r -
            twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b)) +
          (b - twoCliqueMiddle a ((S.card : ℝ) / r) b
            ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b))) / (1 / r) ^ 2 := by
  intro r eta z TQ U H gH KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hloc := maximizer_clique_location hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨-, hxP0, -, -, m0, hm0eq, hm0, hmb, -⟩ := hloc
  have hcp := maximizer_clique_pressure hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  obtain ⟨hp1, -, hpress0⟩ := hcp
  have hin := maximizer_clique_replacement_inputs hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
    b hb0.le hb1 hbT hbeq
  obtain ⟨-, hpbN0, -, -⟩ := hin
  set pm := (S.card : ℝ) / r with hpmdef
  set N := (n : ℝ) * (1 / r) with hNdef
  rw [← hm0eq]
  have hxP : N / (3 + a) < pm := hxP0
  have hpbN : pm + b ≤ N := hpbN0
  have hNr : (n : ℝ) / r = N := by rw [hNdef]; ring
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hpress : pm ^ 2 / (pm - 1) = N + (1 - a) + b ^ 2 / (1 - b) := by
    rw [hbeq, ← hNr]
    exact hpress0
  have ha' : -1 < a ∧ a < 1 := ⟨by linarith [ha.1], ha.2⟩
  have hsec0 := twoCliqueMiddle_secular a pm b (N - pm - b) ha' (by linarith) hb0 (by linarith)
    (by linarith)
  rw [← hm0eq] at hsec0
  have hsec : N = pm + b + (2 - (1 - a)) * m0 + m0 ^ 2 / (pm - m0) + m0 ^ 2 / (b - m0) := by
    rw [show (2 : ℝ) - (1 - a) = 1 + a by ring]
    linarith
  have hNlt : N < (4 - (1 - a)) * pm := by
    have := (div_lt_iff₀ hc).mp hxP
    linarith
  have hp : pm = (S.card : ℝ) * (1 / r) := by rw [hpmdef]; ring
  have hD := D104_scalar (1 - a) N pm b m0 (S.card : ℝ) (1 / r) hb (by positivity) hp hm0 hmb
    hb1 hp1 hpress hsec hNlt
  rw [show 1 - (1 - b) = b by ring, show 1 + (pm - 1) = pm by ring]
  exact hD

/-- The square of an eigenvalue with a unit eigenvector is at most the squared Frobenius norm
(Cauchy–Schwarz on each row of `D w = Q w`). -/
lemma eigen_sq_le_frobenius {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (hw : w ⬝ᵥ w = 1) (Q : ℝ) (heig : D *ᵥ w = Q • w) : Q ^ 2 ≤ ∑ i, ∑ j, D i j ^ 2 := by
  have hrow : ∀ i, (Q * w i) ^ 2 ≤ (∑ j, D i j ^ 2) * ∑ j, w j ^ 2 := by
    intro i
    have h1 : Q * w i = ∑ j, D i j * w j := by
      have := congrFun heig i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      linarith
    rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => D i j) w
  have hww : ∑ j, w j ^ 2 = 1 := by
    rw [← hw]
    simp only [dotProduct, sq]
  have hsum : ∑ i, (Q * w i) ^ 2 = Q ^ 2 := by
    rw [show (∑ i, (Q * w i) ^ 2) = Q ^ 2 * ∑ i, w i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hww, mul_one]
  calc Q ^ 2 = ∑ i, (Q * w i) ^ 2 := hsum.symm
    _ ≤ ∑ i, (∑ j, D i j ^ 2) * ∑ j, w j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ i, ∑ j, D i j ^ 2 := by rw [hww]; simp

/-- §10.4: for `0 ≤ q ≤ b` and `eta ≥ 0`, `K_b - K_q ≤ b^2 - q^2` (clique costs). -/
lemma clique_cost_gap_le (eta q b : ℝ) (heta : 0 ≤ eta) (hq : 0 ≤ q) (hqb : q ≤ b) :
    cliqueCost eta b - cliqueCost eta q ≤ b ^ 2 - q ^ 2 := by
  have hb : 0 ≤ b := le_trans hq hqb
  have h1 : 0 < 1 + eta * b := by positivity
  have h2 : 0 < 1 + eta * q := by positivity
  simp only [cliqueCost]
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_iff₀ (mul_pos h1 h2)]
  have key : (b ^ 2 - q ^ 2) * ((1 + eta * b) * (1 + eta * q)) -
      (b ^ 2 * (1 + eta * q) - (1 + eta * b) * q ^ 2) =
      (b - q) * (eta * (b ^ 2 + b * q + q ^ 2) + eta ^ 2 * b * q * (b + q)) := by ring
  have hpos : 0 ≤ (b - q) * (eta * (b ^ 2 + b * q + q ^ 2) + eta ^ 2 * b * q * (b + q)) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- **`K_P = K_p` for a clique first component** at a positive-sum maximizer (§10.4, "the first
clique is unchanged"): the resolvent is constant `1/(1 + eta p)` on the clique `S`. -/
lemma maximizer_clique_KP {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → KP = cliqueCost eta ((S.card : ℝ) / r) := by
  intro r eta z H gH KP S hS hcl
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hcost := positive_maximizer_positive_side_cost hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨hres0, -, -⟩ := hcost
  set g : Fin n → ℝ := fun j => if 0 < z j then gH j else 1 with hgdef
  set P := positiveMask z H with hPdef
  have hres : ∀ i, g i + eta * kernelAction (fun _ => 1 / r) P g i = 1 := hres0
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbin : ∀ i j, P i j = 0 ∨ P i j = 1 := by
    intro i j
    simp only [hPdef, positiveMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hDP := positiveMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hsymm : ∀ i j, P i j = P j i := fun i j => (hermitian_entry_symm hDP i j).symm
  have hout : ∀ i ∉ S, ∀ j, P i j = 0 := by
    intro i hi j
    rcases hbin i j with h | h
    · exact h
    · exact absurd ((hS i).mpr ⟨j, h⟩) hi
  set σ := ∑ j ∈ S, g j with hσ
  have hK : ∀ i ∈ S, kernelAction (fun _ => 1 / r) P g i = 1 / r * σ := by
    intro i hi
    have hterm : ∀ j, 1 / r * (P i j * g j) = if j ∈ S then 1 / r * g j else 0 := by
      intro j
      by_cases hj : j ∈ S
      · rw [ite_eq_left_iff.mpr (fun h => absurd hj h), hcl i hi j hj]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), hsymm i j, hout j hj i]
        ring
    simp only [kernelAction]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
  have hKout : ∀ i ∉ S, kernelAction (fun _ => 1 / r) P g i = 0 := by
    intro i hi
    simp only [kernelAction]
    exact Finset.sum_eq_zero fun j _ => by rw [hout i hi j]; ring
  have hgS : ∀ i ∈ S, g i = 1 - eta * (1 / r * σ) := by
    intro i hi
    have := hres i
    rw [hK i hi] at this
    linarith
  have hσeq : σ = S.card * (1 - eta * (1 / r * σ)) := by
    have h1 : ∑ j ∈ S, g j = ∑ j ∈ S, (1 - eta * (1 / r * σ)) :=
      Finset.sum_congr rfl fun j hj => hgS j hj
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hpm0 : 0 ≤ (S.card : ℝ) / r := div_nonneg (Nat.cast_nonneg _) hr.le
  have h1p : 0 < 1 + eta * ((S.card : ℝ) / r) := by
    have := mul_nonneg heta'.le hpm0
    linarith
  have hσval : σ * (1 + eta * ((S.card : ℝ) / r)) = S.card := by
    have e : σ * (1 + eta * ((S.card : ℝ) / r)) = σ + eta * ((S.card : ℝ) / r) * σ := by ring
    rw [e]
    linear_combination hσeq
  have hKP : KP = ∑ i ∈ S, 1 / r * (1 / r * σ) := by
    have hterm : ∀ i, 1 / r * 1 * kernelAction (fun _ => 1 / r) P g i =
        if i ∈ S then 1 / r * (1 / r * σ) else 0 := by
      intro i
      by_cases hi : i ∈ S
      · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), hK i hi]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi), hKout i hi]
        ring
    change weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) P g) = _
    simp only [weightedPair, Pi.one_apply]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hKP, Finset.sum_const, nsmul_eq_mul]
  simp only [cliqueCost]
  rw [eq_div_iff h1p.ne']
  have : (S.card : ℝ) * (1 / r * (1 / r * σ)) * (1 + eta * ((S.card : ℝ) / r)) =
      (S.card : ℝ) / r * (1 / r) * (σ * (1 + eta * ((S.card : ℝ) / r))) := by ring
  rw [this, hσval]
  ring

/-- At a maximizer with `0 < a < 1`: `0 < eta`, `0 < λ_max`, and the gap
`eta (N - 1) < beta` with `N = n/r` (the normalization's last bound). -/
lemma positive_maximizer_eta_gap {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) (p : ExtremePair A hA) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    0 < eta ∧ 0 < sSup (Set.range hA.eigenvalues) ∧ eta * (n * (1 / r) - 1) < 1 - a := by
  intro r eta
  obtain ⟨r', L, N, hr', -, -, hL, hs, hS, hN, -, -, -, -, hsmall⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have hb : 1 - a ≠ 0 := by linarith [ha.2]
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr'0 : r' ≠ 0 := hr'.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hrr : r = r' := by
    simp only [r]
    rw [← hs]
    field_simp
  have heta : eta = 1 / L := by
    simp only [eta]
    rw [← hs, ← hS]
    field_simp
  have hNN : (n : ℝ) * (1 / r) = N := by
    rw [hrr, ← hN]
    field_simp
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS]
    positivity
  rw [heta, hNN]
  exact ⟨by positivity, htop, hsmall⟩

/-- **§6.4 on the second side** at a positive-sum maximizer (§10.4): with `q = h Q` the weighted
Perron root of the negative pattern `C` and `R = h^2 (Σ C^2 - Q^2) ≥ 0`, the second cost
satisfies `K_q + (1 - beta) R ≤ K_Q` (the resolvent floor `1 - eta T_Q ≥ 1 - beta`). -/
lemma maximizer_second_cost_remainder {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    0 ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 ∧
      cliqueCost eta (1 / r * Q) +
          (1 - (1 - a)) * ((1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2)) ≤ KQ := by
  intro r eta z H gH KQ Q
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨heta0, htop, hgap0⟩ := positive_maximizer_eta_gap hn a ha A hA hbox hmax p
  have heta : 0 < eta := heta0
  have hgap : eta * (n * (1 / r) - 1) < 1 - a := hgap0
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hres0 := top_vector_resolvent a ha.2 A hA p hbottom htop hX
  have hres : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 := hres0
  have heqn := maximizer_negative_equation hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hnz0, hcut0, -⟩ := heqn
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := hcut0
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hgH0 : ∀ i, 0 < gH i := fun i => mul_pos (div_pos htop hX) (hx i)
  have hKH0 : ∀ i, 0 ≤ kernelAction (fun _ => 1 / r) H gH i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg (hD i j).1 (hgH0 j).le)
  have hgH1 : ∀ i, gH i ≤ 1 := fun i => by
    have := hres i
    have := mul_nonneg heta.le (hKH0 i)
    linarith
  set DN := negativeMask z H with hDN
  set gQ : Fin n → ℝ := fun j => if z j < 0 then gH j else 1 with hgQ
  have hDNval : ∀ i j, DN i j = if z i < 0 ∧ z j < 0 then H i j else 0 := fun i j => rfl
  have heqQ : ∀ i, gQ i + eta * kernelAction (fun _ => 1 / r) DN gQ i = 1 := by
    intro i
    by_cases hzi : z i < 0
    · have hterm : ∀ j, 1 / r * (DN i j * gQ j) = 1 / r * (H i j * gH j) := by
        intro j
        by_cases hzj : z j < 0
        · rw [hDNval, ite_eq_left ⟨hzi, hzj⟩]
          simp only [hgQ, hzj, ite_true]
        · have hzj' : 0 < z j := lt_of_le_of_ne (not_lt.mp hzj) (hnz j).symm
          rw [hDNval, ite_eq_right (fun h => hzj h.2), hcut i j (mul_neg_of_neg_of_pos hzi hzj')]
          ring
      have hK : kernelAction (fun _ => 1 / r) DN gQ i = kernelAction (fun _ => 1 / r) H gH i := by
        simp only [kernelAction]
        exact Finset.sum_congr rfl fun j _ => hterm j
      rw [hK]
      simp only [hgQ, hzi, ite_true]
      exact hres i
    · have hK : kernelAction (fun _ => 1 / r) DN gQ i = 0 := by
        simp only [kernelAction]
        exact Finset.sum_eq_zero fun j _ => by rw [hDNval, ite_eq_right (fun h => hzi h.1)]; ring
      rw [hK]
      simp [hgQ, hzi]
  -- the floor 1 - eta T_Q ≥ a
  have hrep := positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hTPQ0, -, q0, -, hq1, -, hqTP, -⟩ := hrep
  set TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r with hTQ
  have hTPQ : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = n * (1 / r) := hTPQ0
  have hqTP' : q0 ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r := hqTP
  have hTQ0 : 0 ≤ TQ := Finset.sum_nonneg fun _ _ => by positivity
  have hTQlt : TQ < n * (1 / r) - 1 := by linarith
  have hetaTQ : eta * TQ ≤ 1 - a := by
    have := mul_lt_mul_of_pos_left hTQlt heta
    linarith
  have hlo : ∀ i, 1 - (1 - a) ≤ gQ i := by
    intro i
    by_cases hzi : z i < 0
    · have hbound : kernelAction (fun _ => 1 / r) DN gQ i ≤ TQ := by
        have hterm : ∀ j, 1 / r * (DN i j * gQ j) ≤ if z j < 0 then 1 / r else 0 := by
          intro j
          by_cases hzj : z j < 0
          · rw [hDNval, ite_eq_left ⟨hzi, hzj⟩, ite_eq_left hzj]
            simp only [hgQ, hzj, ite_true]
            have h1 : H i j * gH j ≤ 1 := by
              nlinarith [(hD i j).1, (hD i j).2, hgH1 j, (hgH0 j).le]
            have h2 : 0 ≤ 1 / r := by positivity
            nlinarith
          · rw [hDNval, ite_eq_right (fun h => hzj h.2), ite_eq_right hzj]
            ring_nf
            exact le_rfl
        simp only [kernelAction]
        calc ∑ j, 1 / r * (DN i j * gQ j) ≤ ∑ j, (if z j < 0 then 1 / r else 0) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = TQ := by rw [← Finset.sum_filter]
      have := heqQ i
      have := mul_le_mul_of_nonneg_left hbound heta.le
      linarith
    · simp only [hgQ, hzi, ite_false]
      linarith [ha.2]
  -- R ≥ 0 and the weighted quantities
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hentN : ∀ i j, 0 ≤ DN i j ∧ DN i j ≤ 1 := by
    intro i j
    rw [hDNval]
    split_ifs
    · exact hD i j
    · exact ⟨le_rfl, zero_le_one⟩
  have hnnN : ∀ i j, 0 ≤ DN i j := fun i j => (hentN i j).1
  have hbinN : ∀ i j, DN i j = 0 ∨ DN i j = 1 := by
    intro i j
    rw [hDNval]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  obtain ⟨w, -, hw, heig⟩ := nonnegative_top_eigenvector hn0 DN hNh hnnN
  have hR0 : 0 ≤ ∑ i, ∑ j, DN i j ^ 2 - Q ^ 2 := by
    have := eigen_sq_le_frobenius DN w hw Q heig
    linarith
  have hrem := replacement_cost_remainder hn0 (fun _ => 1 / r) (fun _ => by positivity) DN hNh
    hentN eta (1 - (1 - a)) heta.le gQ hlo heqQ
  rw [weighted_top_const hn0 (1 / r) (by positivity) DN hNh hnnN] at hrem
  have hM : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) DN 1) =
      (1 / r) ^ 2 * ∑ i, ∑ j, DN i j ^ 2 := by
    simp only [weightedPair, kernelAction, Pi.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases hbinN i j with h | h <;> rw [h] <;> ring
  rw [hM] at hrem
  refine ⟨hR0, ?_⟩
  have e : (1 / r) ^ 2 * ∑ i, ∑ j, DN i j ^ 2 - (1 / r * Q) ^ 2 =
      (1 / r) ^ 2 * (∑ i, ∑ j, DN i j ^ 2 - Q ^ 2) := by ring
  rw [e] at hrem
  have hKQ : KQ = weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) DN gQ) := rfl
  rw [hKQ]
  linarith

/-- An eigenvalue of a nonnegative matrix with a nonnegative unit eigenvector is nonnegative:
`Q = w ⬝ (D w) ≥ 0`. -/
lemma eigen_nonneg_of_nonneg {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j)
    (w : Fin n → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : w ⬝ᵥ w = 1) (Q : ℝ) (heig : D *ᵥ w = Q • w) :
    0 ≤ Q := by
  have h : Q = w ⬝ᵥ (D *ᵥ w) := by rw [heig, dotProduct_smul, hw, smul_eq_mul, mul_one]
  rw [h]
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw0 i) (Finset.sum_nonneg fun j _ => mul_nonneg (hD i j) (hw0 j))

/-- **(D10.6) at a positive-sum maximizer**, in product form: in the clique case with `0 < b`,
with `Q` the top eigenvalue of the negative pattern `C`, `q = Q/r ≤ b`,
`R_* = Σ C^2 - Q^2 ≥ 0` and `A_*` from the middle root `m0`,
`(1 - beta) R_* - (b^2 - q^2)/h^2 ≤ (1 - beta A_*)/4`. -/
lemma maximizer_clique_D106 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      ∃ m0 : ℝ,
        m0 = twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b) ∧
        0 ≤ m0 ∧ m0 < b ∧ 0 ≤ Q / r ∧ Q / r ≤ b ∧
        0 ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 ∧
        (1 - (1 - a)) * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) -
            (b ^ 2 - (Q / r) ^ 2) / (1 / r) ^ 2 ≤
          (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
            (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := by
  intro r eta z TQ U H gH KQ Q S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have h5 := maximizer_clique_D105 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m0, hm0eq, hm0, hmb, -, -, hk0⟩ := h5
  set KP := weightedPair (fun _ => 1 / r) 1
    (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    with hKPdef
  set Astar := 1 / 4 + ((S.card : ℝ) / r - m0) * (((S.card : ℝ) / r - m0) + (b - m0)) /
    (1 / r) ^ 2 with hAdef
  have hk : (KP - cliqueCost eta ((S.card : ℝ) / r)) + (KQ - cliqueCost eta b) ≤
      (1 / r) ^ 2 * (1 - (1 - a) * Astar) / 4 := hk0
  have hKP0 := maximizer_clique_KP hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  have hKP : KP = cliqueCost eta ((S.card : ℝ) / r) := hKP0
  have hrem0 := maximizer_second_cost_remainder hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨hR0, hrem1⟩ := hrem0
  set Rs := ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 with hRs
  have hrem : cliqueCost eta (1 / r * Q) + (1 - (1 - a)) * ((1 / r) ^ 2 * Rs) ≤ KQ := hrem1
  have hqb0 := maximizer_second_root_le_mass hn0 a ha.2 A hA hbox hmax p hx hbottom hY b hb0.le
    hb1 hbeq
  have hqb : Q / r ≤ b := hqb0
  obtain ⟨heta0, -, -⟩ := positive_maximizer_eta_gap hn a ha A hA hbox hmax p
  have heta : 0 < eta := heta0
  -- Q ≥ 0
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    change 0 ≤ (if z i < 0 ∧ z j < 0 then H i j else 0)
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
    · exact le_rfl
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (negativeMask z H) hNh hnnN
  have hQ0 : 0 ≤ Q := eigen_nonneg_of_nonneg _ hnnN w hw0 hw Q heig
  have hq0 : 0 ≤ Q / r := div_nonneg hQ0 hr.le
  have hqe : 1 / r * Q = Q / r := by ring
  rw [hqe] at hrem
  have hgap := clique_cost_gap_le eta (Q / r) b heta.le hq0 hqb
  have hh : 0 < (1 / r) ^ 2 := by positivity
  refine ⟨m0, hm0eq, hm0, hmb, hq0, hqb, hR0, ?_⟩
  have hmain : (1 / r) ^ 2 * ((1 - (1 - a)) * Rs) - (b ^ 2 - (Q / r) ^ 2) ≤
      (1 / r) ^ 2 * (1 - (1 - a) * Astar) / 4 := by
    rw [hKP, sub_self, zero_add] at hk
    nlinarith
  have key : (1 - (1 - a)) * Rs - (b ^ 2 - (Q / r) ^ 2) / (1 / r) ^ 2 =
      ((1 / r) ^ 2 * ((1 - (1 - a)) * Rs) - (b ^ 2 - (Q / r) ^ 2)) / (1 / r) ^ 2 := by
    field_simp
  rw [key, div_le_iff₀ hh]
  rw [hAdef] at hmain
  linarith

/-- The exact remainder at one, upper half (§6.4): for a kernel `D` with entries in `[0,1]`
supported on `S`, `g ≥ 0` vanishing off `S` with `K g = g - 1` on `S`, and the Perron data
`(q, f)` with `q < 1`: with `G = Σ w g - Σ_S w`, `G - G_q ≤ R (1 + Σ w g)`, `R = ⟨1, K 1⟩ - q^2`. -/
lemma set_resolvent_remainder_upper {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hnn : ∀ i j, 0 ≤ D i j)
    (hle : ∀ i j, D i j ≤ 1)
    (hsymm : ∀ i j, D i j = D j i) (S : Finset (Fin n)) (hout : ∀ i ∉ S, ∀ j, D i j = 0)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (hoff : ∀ i ∉ S, g i = 0)
    (heq : ∀ i ∈ S, kernelAction w D g i = g i - 1) (q : ℝ) (hq : q < 1) (f : Fin n → ℝ)
    (hf : kernelAction w D f = q • f) (hmean : weightedPair w 1 f = q) (hf1 : ∀ i, f i ≤ 1) :
    (∑ i, w i * g i - ∑ i ∈ S, w i) - q ^ 2 / (1 - q) ≤
      (weightedPair w 1 (kernelAction w D 1) - q ^ 2) * (1 + ∑ i, w i * g i) := by
  set g' : Fin n → ℝ := fun i => if i ∈ S then g i else 1 with hg'def
  have hcol : ∀ i j, D i j * g' j = D i j * g j := by
    intro i j
    by_cases hj : j ∈ S
    · simp [hg'def, hj]
    · rw [hsymm i j, hout j hj i]
      ring
  have hKg' : ∀ i, kernelAction w D g' i = kernelAction w D g i := by
    intro i
    simp only [kernelAction]
    exact Finset.sum_congr rfl fun j _ => by rw [hcol i j]
  have hKout : ∀ i ∉ S, kernelAction w D g i = 0 := by
    intro i hi
    simp only [kernelAction]
    exact Finset.sum_eq_zero fun j _ => by rw [hout i hi j]; ring
  have heq' : ∀ i, g' i - 1 * kernelAction w D g' i = 1 := by
    intro i
    rw [hKg' i]
    by_cases hi : i ∈ S
    · simp only [hg'def, hi, ite_true]
      rw [heq i hi]
      ring
    · simp only [hg'def, hi, ite_false]
      rw [hKout i hi]
      ring
  have hsum : 0 ≤ ∑ j, w j * g j := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hg j)
  have hKle : ∀ i, kernelAction w D g i ≤ ∑ j, w j * g j := by
    intro i
    simp only [kernelAction]
    apply Finset.sum_le_sum
    intro j _
    have := mul_le_mul_of_nonneg_right (hle i j) (hg j)
    have := mul_le_mul_of_nonneg_left this (hw j)
    linarith
  have hgb : ∀ i, 0 ≤ g' i ∧ g' i ≤ 1 + ∑ j, w j * g j := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hg'def, hi, ite_true]
      refine ⟨hg i, ?_⟩
      have := heq i hi
      linarith [hKle i]
    · simp only [hg'def, hi, ite_false]
      exact ⟨zero_le_one, by linarith⟩
  have hz : 1 - 1 * q ≠ 0 := by linarith
  have hb := (perron_resolvent_remainder_bounds w hw D hD hnn q 1 0 (1 + ∑ j, w j * g j) hz f g'
    hf hmean hf1 hgb heq').2
  have hterm : ∀ i, w i * 1 * kernelAction w D g' i =
      w i * g i - (if i ∈ S then w i else 0) := by
    intro i
    rw [hKg' i]
    by_cases hi : i ∈ S
    · rw [heq i hi, ite_eq_left_iff.mpr (fun h => absurd hi h)]
      ring
    · rw [hKout i hi, hoff i hi, ite_eq_right_iff.mpr (fun h => absurd h hi)]
      ring
  have hpair : weightedPair w 1 (kernelAction w D g') = ∑ i, w i * g i - ∑ i ∈ S, w i := by
    simp only [weightedPair, Pi.one_apply]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpair, one_mul] at hb
  exact hb

/-- **(D10.7) in scalar form** (§§10.4, 10.9): from the remainder at one,
`G_b - G_q ≤ R (1 + T + G_b)` with `G_x = x^2/(1-x)`, `0 ≤ q ≤ b < 1 ≤ ...`, `b ≤ T`, `R ≥ 0`:
with `W = 1 + (1-b)(T-b)`, both `(b^2-q^2)(b+q-bq) ≤ R W (1-q)(b+q)` and
`b^2 - q^2 ≤ R W (1 - q^2)`. -/
lemma D107_scalar (b q T R : ℝ) (hq0 : 0 ≤ q) (hqb : q ≤ b) (hb1 : b < 1) (hTb : b ≤ T)
    (hR : 0 ≤ R) (h : b ^ 2 / (1 - b) - q ^ 2 / (1 - q) ≤ R * (1 + T + b ^ 2 / (1 - b))) :
    (b ^ 2 - q ^ 2) * (b + q - b * q) ≤ R * (1 + (1 - b) * (T - b)) * ((1 - q) * (b + q)) ∧
      b ^ 2 - q ^ 2 ≤ R * (1 + (1 - b) * (T - b)) * (1 - q ^ 2) := by
  have h1b : 0 < 1 - b := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hW : 1 ≤ 1 + (1 - b) * (T - b) := by nlinarith
  have hRW : 0 ≤ R * (1 + (1 - b) * (T - b)) := mul_nonneg hR (by linarith)
  have hmul : (b - q) * (b + q - b * q) ≤ R * (1 + (1 - b) * (T - b)) * (1 - q) := by
    have e1 : b ^ 2 / (1 - b) - q ^ 2 / (1 - q) =
        (b - q) * (b + q - b * q) / ((1 - b) * (1 - q)) := by
      field_simp
      ring
    have e2 : R * (1 + T + b ^ 2 / (1 - b)) = R * (1 + (1 - b) * (T - b)) / (1 - b) := by
      field_simp
      ring
    rw [e1, e2, div_le_div_iff₀ (mul_pos h1b h1q) h1b] at h
    have h' : ((b - q) * (b + q - b * q)) * (1 - b) ≤
        (R * (1 + (1 - b) * (T - b)) * (1 - q)) * (1 - b) := by linarith
    exact le_of_mul_le_mul_right h' h1b
  have hfirst : (b ^ 2 - q ^ 2) * (b + q - b * q) ≤
      R * (1 + (1 - b) * (T - b)) * ((1 - q) * (b + q)) := by
    have e : (b ^ 2 - q ^ 2) * (b + q - b * q) = ((b - q) * (b + q - b * q)) * (b + q) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hmul (by linarith : (0 : ℝ) ≤ b + q)
    linarith
  refine ⟨hfirst, ?_⟩
  have hc0 : 0 ≤ b + q - b * q := by nlinarith
  rcases eq_or_lt_of_le hc0 with hc | hc
  · have hq : q = 0 := by nlinarith
    have hb : b = 0 := by rw [hq] at hc; linarith
    rw [hq, hb]
    have : (0 : ℝ) ≤ R * (1 + (1 - 0) * (T - 0)) * (1 - 0 ^ 2) := by
      rw [hb] at hRW
      nlinarith
    linarith
  · have hfac : (1 - q) * (b + q) ≤ (1 - q ^ 2) * (b + q - b * q) := by
      have e : (1 - q ^ 2) * (b + q - b * q) - (1 - q) * (b + q) = (1 - q) * (q ^ 2 * (1 - b)) := by
        ring
      have : 0 ≤ (1 - q) * (q ^ 2 * (1 - b)) := by positivity
      linarith
    have h2 : (b ^ 2 - q ^ 2) * (b + q - b * q) ≤
        (R * (1 + (1 - b) * (T - b)) * (1 - q ^ 2)) * (b + q - b * q) := by
      have := mul_le_mul_of_nonneg_left hfac hRW
      nlinarith
    exact le_of_mul_le_mul_right h2 hc

/-- **(D10.7) at a positive-sum maximizer** (§§10.4, 10.9): with `Q` the top eigenvalue of the
negative pattern `C`, `q = Q/r`, `R = h^2 (Σ C^2 - Q^2)` and `T` the active mass `|T|/r` of `C`,
`W = 1 + (1-b)(T-b)`: `(b^2-q^2)(b+q-bq) ≤ R W (1-q)(b+q)` and `b^2 - q^2 ≤ R W (1 - q^2)`. -/
lemma maximizer_second_D107 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      ∀ b : ℝ, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ →
      (b ^ 2 - (Q / r) ^ 2) * (b + Q / r - b * (Q / r)) ≤
          (1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) *
            (1 + (1 - b) * ((T.card : ℝ) / r - b)) * ((1 - Q / r) * (b + Q / r)) ∧
        b ^ 2 - (Q / r) ^ 2 ≤
          (1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) *
            (1 + (1 - b) * ((T.card : ℝ) / r - b)) * (1 - (Q / r) ^ 2) := by
  intro r z H TQ U Q T hT b hb0 hb1 hbeq
  have hn0 : 0 < n := by omega
  have hneg := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hz0, -, hnz0, hq10⟩ := hneg
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  set g : Fin n → ℝ := fun i => if z i < 0 then -z i else 0 with hgdef
  set SQ := Finset.univ.filter (fun i => z i < 0) with hSQ
  have hgeq : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) H g i = g i - 1 := by
    intro i hi
    have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        -kernelAction (fun _ => 1 / r) H g i := by
      simp only [kernelAction, g, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j < 0
      · simp only [hj, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · simp [← h0]
        · simp only [hcut i j (mul_neg_of_neg_of_pos hzi hpos), hj, ite_false]
          ring
    have hzi1 : kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz i
    simp only [g, hzi, ite_true]
    linarith
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hcolN : ∀ i j, negativeMask z H i j * g j = H i j * g j := by
    intro i j
    by_cases hj : z j < 0
    · by_cases hi : z i < 0
      · simp [negativeMask, hi, hj]
      · simp only [negativeMask, hi, false_and, ite_false, zero_mul]
        have hzi : 0 < z i := lt_of_le_of_ne (not_lt.mp hi) (hnz i).symm
        rw [hcut i j (mul_neg_of_pos_of_neg hzi hj)]
        ring
    · simp [hgdef, hj]
  have hgeqN : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) (negativeMask z H) g i = g i - 1 := by
    intro i hi
    rw [← hgeq i hi]
    simp only [kernelAction]
    exact Finset.sum_congr rfl fun j _ => by rw [hcolN i j]
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact (hD i j).1
    · exact le_rfl
  have hentN : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    refine ⟨hnnN i j, ?_⟩
    simp only [negativeMask]
    split_ifs
    · exact (hD i j).2
    · exact zero_le_one
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hTout : ∀ i ∉ T, ∀ j, negativeMask z H i j = 0 := by
    intro i hi j
    rcases hbinN i j with h | h
    · exact h
    · exact absurd ((hT i).mpr ⟨j, h⟩) hi
  have hTneg : ∀ i ∈ T, z i < 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    by_contra hzi
    simp [negativeMask, hzi] at hj
  set gA : Fin n → ℝ := fun i => if i ∈ T then g i else 0 with hgAdef
  have hg0 : ∀ i, 0 ≤ g i := fun i => by simp only [g]; split_ifs with h <;> linarith
  have hgA0 : ∀ i, 0 ≤ gA i := fun i => by simp only [gA]; split_ifs <;> simp [hg0 i]
  have hoffA : ∀ i ∉ T, gA i = 0 := fun i hi => by simp [gA, hi]
  have hKA : ∀ i, kernelAction (fun _ => 1 / r) (negativeMask z H) gA i =
      kernelAction (fun _ => 1 / r) (negativeMask z H) g i := by
    intro i
    simp only [kernelAction]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [gA, hj]
    · rw [hsymmN i j, hTout j hj i]
      ring
  have heqA : ∀ i ∈ T, kernelAction (fun _ => 1 / r) (negativeMask z H) gA i = gA i - 1 := by
    intro i hi
    rw [hKA i, hgeqN i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTneg i hi⟩)]
    simp [gA, hi]
  obtain ⟨f, hf01, hf, hmean⟩ := weighted_perron_normalization hn0 (fun _ => 1 / r)
    (fun _ => by positivity) (negativeMask z H) hNh hentN
  set q := sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
    hNh).eigenvalues) with hqdef
  have hq1 : q < 1 := hq10
  have hup := set_resolvent_remainder_upper (fun _ => 1 / r) (fun _ => by positivity)
    (negativeMask z H) hNh hnnN (fun i j => (hentN i j).2) hsymmN T hTout gA hgA0 hoffA heqA q
    hq1 f hf hmean (fun i => (hf01 i).2)
  -- the active sums
  have hterm : ∀ i, 1 / r * gA i - (if i ∈ T then 1 / r else 0) =
      1 / r * g i - (if z i < 0 then 1 / r else 0) := by
    intro i
    by_cases hi : i ∈ T
    · simp [gA, hi, hTneg i hi]
    · by_cases hzi : z i < 0
      · have hrow : kernelAction (fun _ => 1 / r) (negativeMask z H) g i = 0 := by
          simp only [kernelAction]
          exact Finset.sum_eq_zero fun j _ => by rw [hTout i hi j]; ring
        have h1 := hgeqN i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩)
        rw [hrow] at h1
        have hg1 : g i = 1 := by linarith
        simp [gA, hi, hzi, hg1]
      · simp [gA, hi, hzi, g]
  have hGA : ∑ i, 1 / r * gA i - ∑ i ∈ T, 1 / r = U - TQ := by
    have h1 : ∑ i, 1 / r * gA i - ∑ i ∈ T, 1 / r =
        ∑ i, (1 / r * gA i - (if i ∈ T then 1 / r else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have h2 : U - TQ = ∑ i, (1 / r * g i - (if z i < 0 then 1 / r else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hTsum : ∑ i ∈ T, 1 / r = (T.card : ℝ) / r := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hM : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (negativeMask z H) 1) =
      (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2 := by
    simp only [weightedPair, kernelAction, Pi.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases hbinN i j with h | h <;> rw [h] <;> ring
  have hqQ : q = Q / r := by
    rw [hqdef, weighted_top_const hn0 (1 / r) (by positivity) (negativeMask z H) hNh hnnN]
    ring
  rw [hM, hqQ] at hup
  rw [hqQ] at hq1
  rw [show (∑ i, 1 / r * gA i) = (T.card : ℝ) / r + (U - TQ) by linarith] at hup
  rw [hTsum] at hup
  rw [← hbeq] at hup
  -- the scalar inputs
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (negativeMask z H) hNh hnnN
  have hQ0 : 0 ≤ Q := eigen_nonneg_of_nonneg _ hnnN w hw0 hw Q heig
  have hRs : 0 ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 := by
    have := eigen_sq_le_frobenius (negativeMask z H) w hw Q heig
    linarith
  have hqb0 := maximizer_second_root_le_mass hn0 a ha.2 A hA hbox hmax p hx hbottom hY b hb0 hb1
    hbeq
  have hqb : Q / r ≤ b := hqb0
  have hTb0 := maximizer_second_active_mass hn a ha A hA hbox hmax p hx hbottom hY T hT b hb0 hb1
    hbeq
  have hTb : b ≤ (T.card : ℝ) / r := hTb0
  have hR : (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2 - (Q / r) ^ 2 =
      (1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) := by ring
  rw [hR] at hup
  have hsc := D107_scalar b (Q / r) ((T.card : ℝ) / r)
    ((1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2)) (div_nonneg hQ0 hr.le) hqb hb1
    hTb (by positivity) (by linarith)
  exact hsc

/-- A kernel with entries in `[0,1]` supported on `T × T` has `Σ C^2 ≤ |T|^2`. -/
lemma frobenius_le_card_sq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Fin n))
    (hsupp : ∀ i j, C i j ≠ 0 → i ∈ T ∧ j ∈ T) (hent : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    ∑ i, ∑ j, C i j ^ 2 ≤ (T.card : ℝ) ^ 2 := by
  set ind : Fin n → ℝ := fun i => if i ∈ T then 1 else 0 with hind
  have hle : ∀ i j, C i j ^ 2 ≤ ind i * ind j := by
    intro i j
    by_cases hc : C i j = 0
    · rw [hc]
      simp only [ind]
      split_ifs <;> norm_num
    · obtain ⟨hi, hj⟩ := hsupp i j hc
      simp only [ind, ite_eq_left hi, ite_eq_left hj]
      nlinarith [hent i j]
  have hcard : ∑ i, ind i = T.card := by
    simp only [ind]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  calc ∑ i, ∑ j, C i j ^ 2 ≤ ∑ i, ∑ j, ind i * ind j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
    _ = (∑ i, ind i) * (∑ j, ind j) := (sum_mul_sum ind ind).symm
    _ = (T.card : ℝ) ^ 2 := by rw [hcard, sq]

/-- **The second component is not a clique** at a positive-sum maximizer (§10.1): in the
clique case with `0 < b`, `R_* = Σ C^2 - Q^2 > 0`. Otherwise (D10.7) forces `b = Q/r`, and the
trace and Frobenius bounds force `Q = |T|`, so `b = |T| h`, which the location excludes. -/
lemma maximizer_second_Rs_pos {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      0 < ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 := by
  intro r eta z TQ U H gH KQ Q S hS hcl b hb0 hb1 hbT hbeq hKQ
  classical
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hloc := maximizer_clique_location hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  obtain ⟨-, -, -, hnotint, -⟩ := hloc
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hval : ∀ i j, negativeMask z H i j = if z i < 0 ∧ z j < 0 then H i j else 0 :=
    fun i j => rfl
  have hentN : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hD i j
    · exact ⟨le_rfl, zero_le_one⟩
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  set T := Finset.univ.filter (fun i => ∃ j, negativeMask z H i j = 1) with hTdef
  have hT : ∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1 := fun i => by simp [hTdef]
  have hsupp : ∀ i j, negativeMask z H i j ≠ 0 → i ∈ T ∧ j ∈ T := by
    intro i j hne
    have h1 : negativeMask z H i j = 1 := (hbinN i j).resolve_left hne
    refine ⟨(hT i).mpr ⟨j, h1⟩, (hT j).mpr ⟨i, by rw [hsymmN]; exact h1⟩⟩
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (negativeMask z H) hNh
    (fun i j => (hentN i j).1)
  have hQ0 : 0 ≤ Q := eigen_nonneg_of_nonneg _ (fun i j => (hentN i j).1) w hw0 hw Q heig
  have hQsq := eigen_sq_le_frobenius (negativeMask z H) w hw Q heig
  by_contra hle
  push Not at hle
  have hR0 : ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 = 0 := by linarith
  -- b = Q / r from (D10.7)
  have h7 := maximizer_second_D107 hn a ha A hA hbox hmax p hx hbottom hY T hT b hb0.le hb1 hbeq
  obtain ⟨-, h72⟩ := h7
  have h72' : b ^ 2 - (Q / r) ^ 2 ≤ (1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) *
      (1 + (1 - b) * ((T.card : ℝ) / r - b)) * (1 - (Q / r) ^ 2) := h72
  rw [hR0, mul_zero, zero_mul, zero_mul] at h72'
  have hqb0 := maximizer_second_root_le_mass hn0 a ha.2 A hA hbox hmax p hx hbottom hY b hb0.le
    hb1 hbeq
  have hqb : Q / r ≤ b := hqb0
  have hq0 : 0 ≤ Q / r := div_nonneg hQ0 hr.le
  have hbq : b = Q / r := by nlinarith
  -- Q = |T|
  have hwsum : 0 < ∑ i, w i := by
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hw0 i).lt_or_eq with h | h
    · exact h
    · exfalso
      have hall : ∀ i, w i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw0 j).mp h.symm i (Finset.mem_univ i)
      have : w ⬝ᵥ w = 0 := by simp [dotProduct, hall]
      linarith
  have hdeg : ∀ i ∈ T, 1 ≤ ∑ j, negativeMask z H i j := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    rw [← hj]
    exact Finset.single_le_sum (fun k _ => (hentN i k).1) (Finset.mem_univ j)
  have htr := active_support_perron_trace (negativeMask z H) hsymmN hbinN T
    (fun i j h => (hsupp i j h).1) hdeg w hw0 hwsum Q heig
  have hfro := frobenius_le_card_sq (negativeMask z H) T hsupp hentN
  have hTQ : (T.card : ℝ) ≤ Q := by linarith
  have hQT : Q ≤ (T.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have := mul_self_lt_mul_self (Nat.cast_nonneg _) hlt
    nlinarith
  have hQeq : Q = (T.card : ℝ) := le_antisymm hQT hTQ
  apply hnotint (T.card : ℤ)
  rw [hbq, hQeq]
  push_cast
  ring

/-- **§10.9 in scalar form**: from the sharp form of (D10.7), when `T ≤ 3q/2`,
`b^2 - q^2 ≤ R (1 - q^2)` (so `1 - lambda ≥ q^2`). -/
lemma small_component_scalar (b q T R : ℝ) (hq0 : 0 ≤ q) (hqb : q ≤ b) (hb1 : b < 1)
    (hR : 0 ≤ R)
    (hsharp : (b ^ 2 - q ^ 2) * (b + q - b * q) ≤
      R * (1 + (1 - b) * (T - b)) * ((1 - q) * (b + q)))
    (hT : T ≤ 3 / 2 * q) : b ^ 2 - q ^ 2 ≤ R * (1 - q ^ 2) := by
  have h1b : 0 < 1 - b := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hTq : (T - b) * (b + q) ≤ q ^ 2 := by
    have e : (T - q) * (2 * q) - (T - b) * (b + q) = (b - q) * (b + 2 * q - T) := by ring
    have h1 : 0 ≤ (b - q) * (b + 2 * q - T) := mul_nonneg (by linarith) (by linarith)
    have h2 : (T - q) * (2 * q) ≤ q ^ 2 := by nlinarith
    linarith
  have hfac : (1 + (1 - b) * (T - b)) * ((1 - q) * (b + q)) ≤ (1 - q ^ 2) * (b + q - b * q) := by
    have e : (1 - q ^ 2) * (b + q - b * q) - (1 + (1 - b) * (T - b)) * ((1 - q) * (b + q)) =
        (1 - q) * ((1 - b) * (q ^ 2 - (T - b) * (b + q))) := by ring
    have : 0 ≤ (1 - q) * ((1 - b) * (q ^ 2 - (T - b) * (b + q))) :=
      mul_nonneg h1q.le (mul_nonneg h1b.le (by linarith))
    linarith
  have h2 : (b ^ 2 - q ^ 2) * (b + q - b * q) ≤ (R * (1 - q ^ 2)) * (b + q - b * q) := by
    have := mul_le_mul_of_nonneg_left hfac hR
    nlinarith
  have hc0 : 0 ≤ b + q - b * q := by nlinarith
  rcases eq_or_lt_of_le hc0 with hc | hc
  · have hq : q = 0 := by nlinarith
    have hb : b = 0 := by rw [hq] at hc; linarith
    rw [hq, hb]
    nlinarith
  · exact le_of_mul_le_mul_right h2 hc

/-- **The two bounds on `lambda` at a positive-sum maximizer** (§10.4, §10.9): in the clique case
with `0 < b`, there is `lambda` with `(1 - lambda - beta) R_* ≤ (1 - beta A_*)/4` (D10.6),
`lambda ≤ (1 + (1-b)(T-b))(1 - q^2)` on the active mass `T` (D10.7), and `q^2 ≤ 1 - lambda`
when `T ≤ 3q/2` (§10.9); here `q = Q/r ≤ b`, `R_* > 0` and `A_*` comes from `m0`. -/
lemma maximizer_clique_lambda {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      ∃ m0 lam : ℝ,
        m0 = twoCliqueMiddle a ((S.card : ℝ) / r) b ((n : ℝ) * (1 / r) - (S.card : ℝ) / r - b) ∧
        0 ≤ m0 ∧ m0 < b ∧ 0 ≤ Q / r ∧ Q / r ≤ b ∧
        0 < ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 ∧
        lam * ((1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2)) = b ^ 2 - (Q / r) ^ 2 ∧
        0 ≤ lam ∧
        (1 - lam - (1 - a)) * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) ≤
          (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
            (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 ∧
        ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
          lam ≤ (1 + (1 - b) * ((T.card : ℝ) / r - b)) * (1 - (Q / r) ^ 2) ∧
          ((T.card : ℝ) / r ≤ 3 / 2 * (Q / r) → (Q / r) ^ 2 ≤ 1 - lam) := by
  intro r eta z TQ U H gH KQ Q S hS hcl b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have h6 := maximizer_clique_D106 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m0, hm0eq, hm0, hmb, hq0, hqb, -, hD6⟩ := h6
  have hRpos0 := maximizer_second_Rs_pos hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1
    hbT hbeq hKQ
  set Rs := ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 with hRsdef
  have hRpos : 0 < Rs := hRpos0
  have hh : 0 < (1 / r) ^ 2 * Rs := by positivity
  refine ⟨m0, (b ^ 2 - (Q / r) ^ 2) / ((1 / r) ^ 2 * Rs), hm0eq, hm0, hmb, hq0, hqb, hRpos,
    div_mul_cancel₀ _ hh.ne', div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq0 hqb 2)) hh.le,
    ?_, ?_⟩
  · have e : (b ^ 2 - (Q / r) ^ 2) / ((1 / r) ^ 2 * Rs) * Rs =
        (b ^ 2 - (Q / r) ^ 2) / (1 / r) ^ 2 := by
      field_simp
    have e2 : (1 - (b ^ 2 - (Q / r) ^ 2) / ((1 / r) ^ 2 * Rs) - (1 - a)) * Rs =
        (1 - (1 - a)) * Rs - (b ^ 2 - (Q / r) ^ 2) / (1 / r) ^ 2 := by
      rw [← e]
      ring
    rw [e2]
    exact hD6
  · intro T hT
    have h7 := maximizer_second_D107 hn a ha A hA hbox hmax p hx hbottom hY T hT b hb0.le hb1 hbeq
    obtain ⟨h7a, h7b⟩ := h7
    have h7b' : b ^ 2 - (Q / r) ^ 2 ≤ (1 / r) ^ 2 * Rs *
        (1 + (1 - b) * ((T.card : ℝ) / r - b)) * (1 - (Q / r) ^ 2) := h7b
    have h7a' : (b ^ 2 - (Q / r) ^ 2) * (b + Q / r - b * (Q / r)) ≤ (1 / r) ^ 2 * Rs *
        (1 + (1 - b) * ((T.card : ℝ) / r - b)) * ((1 - Q / r) * (b + Q / r)) := h7a
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hh]
      linarith
    · intro hTq
      have hs := small_component_scalar b (Q / r) ((T.card : ℝ) / r) ((1 / r) ^ 2 * Rs) hq0 hqb
        hb1 hh.le h7a' hTq
      have : (b ^ 2 - (Q / r) ^ 2) / ((1 / r) ^ 2 * Rs) ≤ 1 - (Q / r) ^ 2 := by
        rw [div_le_iff₀ hh]
        linarith
      linarith

/-- The missing-loop pattern on `T` (all ones on `T × T` except at `(u,u)`, zero elsewhere) has
`Σ C^2 = |T|^2 - 1`. -/
lemma missing_loop_frobenius {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Fin n))
    (u : Fin n) (hu : u ∈ T) (hsupp : ∀ i j, C i j ≠ 0 → i ∈ T ∧ j ∈ T)
    (hpat : ∀ i ∈ T, ∀ j ∈ T, C i j = if i = u ∧ j = u then 0 else 1) :
    ∑ i, ∑ j, C i j ^ 2 = (T.card : ℝ) ^ 2 - 1 := by
  set ind : Fin n → ℝ := fun i => if i ∈ T then 1 else 0 with hind
  set del : Fin n → ℝ := fun i => if i = u then 1 else 0 with hdel
  have hentry : ∀ i j, C i j ^ 2 = ind i * ind j - del i * del j := by
    intro i j
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · rw [hpat i hi j hj]
        by_cases hiu : i = u
        · by_cases hju : j = u
          · rw [hiu, hju]
            simp [ind, del, hu]
          · rw [hiu]
            simp [ind, del, hu, hj, hju]
        · simp [ind, del, hi, hj, hiu]
      · have h0 : C i j = 0 := by
          by_contra h
          exact hj (hsupp i j h).2
        have hju : j ≠ u := fun h => hj (h ▸ hu)
        simp [ind, del, h0, hj, hju]
    · have h0 : C i j = 0 := by
        by_contra h
        exact hi (hsupp i j h).1
      have hiu : i ≠ u := fun h => hi (h ▸ hu)
      simp [ind, del, h0, hi, hiu]
  have hcard : ∑ i, ind i = T.card := by
    simp only [ind]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hone : ∑ i, del i = 1 := by simp [del]
  calc ∑ i, ∑ j, C i j ^ 2 = ∑ i, ∑ j, (ind i * ind j - del i * del j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hentry i j
    _ = (∑ i, ind i) * (∑ j, ind j) - (∑ i, del i) * (∑ j, del j) := by
        rw [sum_mul_sum, sum_mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]
    _ = (T.card : ℝ) ^ 2 - 1 := by rw [hcard, hone]; ring

/-- **The second pattern at a positive-sum maximizer** (§9.1, §10.10): if `R_* > 0` on the
negative pattern with active set `T`, then `|T| - Q ≤ R_*`; `R_* ≥ 5/8` when `|T| ≥ 4`;
`R_* > 1/2` when `|T| ≥ 3`; for `|T| = 3`, `R_* ≥ 15/16` or `Q^2 R_* = 4`; and for `|T| = 2`,
`R_* ≥ 2 - φ` with `φ = (1 + √5)/2`. -/
lemma maximizer_second_pattern {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      0 < ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 →
      (T.card : ℝ) - Q ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 ∧
      (4 ≤ T.card → 5 / 8 ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) ∧
      (3 ≤ T.card → 1 / 2 < ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) ∧
      (T.card = 3 → 15 / 16 ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 ∨
        Q ^ 2 * (∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) = 4) ∧
      (T.card = 2 → 2 - (1 + Real.sqrt 5) / 2 ≤ ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2) := by
  intro r z H Q T hT hRpos
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hz : ∀ i, z i < 0 ↔ p.y i < 0 := by
    intro i
    constructor
    · intro h
      by_contra h'
      push Not at h'
      have : 0 ≤ (1 - a) * r / (∑ j, p.y j) * p.y i := mul_nonneg hc.le h'
      exact absurd h (not_lt.mpr this)
    · intro h
      exact mul_neg_of_pos_of_neg hc h
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hval : ∀ i j, negativeMask z H i j = if z i < 0 ∧ z j < 0 then H i j else 0 :=
    fun i j => rfl
  have hentN : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hD i j
    · exact ⟨le_rfl, zero_le_one⟩
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hsupp : ∀ i j, negativeMask z H i j ≠ 0 → i ∈ T ∧ j ∈ T := by
    intro i j hne
    have h1 : negativeMask z H i j = 1 := (hbinN i j).resolve_left hne
    exact ⟨(hT i).mpr ⟨j, h1⟩, (hT j).mpr ⟨i, by rw [hsymmN]; exact h1⟩⟩
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (negativeMask z H) hNh
    (fun i j => (hentN i j).1)
  have hQ0 : 0 ≤ Q := eigen_nonneg_of_nonneg _ (fun i j => (hentN i j).1) w hw0 hw Q heig
  have hfro := frobenius_le_card_sq (negativeMask z H) T hsupp hentN
  have hnon : ∃ i ∈ T, ∃ j ∈ T, negativeMask z H i j = 0 := by
    by_contra hall
    push Not at hall
    have hcl : ∀ i ∈ T, ∀ j ∈ T, negativeMask z H i j = 1 :=
      fun i hi j hj => (hbinN i j).resolve_left (hall i hi j hj)
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · have h0 : ∀ i j, negativeMask z H i j = 0 := by
        intro i j
        by_contra h
        have := (hsupp i j h).1
        rw [hTe] at this
        exact absurd this (Finset.notMem_empty i)
      have : ∑ i, ∑ j, negativeMask z H i j ^ 2 = 0 := by simp [h0]
      nlinarith
    · have hle := card_le_clique_root (negativeMask z H) hNh (fun i j => (hentN i j).1) T hTne hcl
      have hle' : (T.card : ℝ) ≤ Q := hle
      have : (T.card : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle' 2
      linarith
  have hin := maximizer_second_component_inputs hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p
    hx z hz T hT w hw0 hw heig hnon
  obtain ⟨h1, h2, h3, h4⟩ := hin
  refine ⟨h1, h3, h4, fun h3card => ?_, fun h2card => ?_⟩
  · rcases h2 with h | ⟨u, hu, hpat, hQeq⟩
    · exact Or.inl h
    · right
      have hsum := missing_loop_frobenius (negativeMask z H) T u hu hsupp hpat
      rw [h3card] at hsum hQeq
      have hQeq' : Q ^ 2 = (((3 : ℕ) : ℝ) - 1) * (Q + 1) := hQeq
      have hQ2 : Q ^ 2 = 2 * (Q + 1) := by rw [hQeq']; norm_num
      rw [hsum]
      norm_num
      linear_combination (-(Q ^ 2 + 2 * Q - 2)) * hQ2
  · have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h52 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    rcases h2 with h | ⟨u, hu, hpat, hQeq⟩
    · linarith
    · have hsum := missing_loop_frobenius (negativeMask z H) T u hu hsupp hpat
      rw [h2card] at hsum hQeq
      have hQeq' : Q ^ 2 = (((2 : ℕ) : ℝ) - 1) * (Q + 1) := hQeq
      have hQ2 : Q ^ 2 = Q + 1 := by rw [hQeq']; norm_num
      have hfac : (Q - (1 + Real.sqrt 5) / 2) * (Q - (1 - Real.sqrt 5) / 2) = 0 := by
        linear_combination hQ2 - (1 / 4) * h5
      have hpos : 0 < Q - (1 - Real.sqrt 5) / 2 := by linarith
      have hQphi : Q = (1 + Real.sqrt 5) / 2 := by
        rcases mul_eq_zero.mp hfac with h | h
        · linarith
        · linarith
      rw [hsum]
      norm_num
      nlinarith

/-- **Case `k = 3`, `m = 3` excluded at a positive-sum maximizer** (§10.10): a three-vertex
clique first component with a three-vertex second pattern and `0 < b` is impossible. -/
lemma maximizer_k3_three_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → S.card = 3 →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card = 3 →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl hk T hT hm b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hk3 : (S.card : ℝ) = 3 := by exact_mod_cast hk
  have hm3 : (T.card : ℝ) = 3 := by exact_mod_cast hm
  set Q := sSup (Set.range (negativeMask_isHermitian z H
    (endpointDeficit_isHermitian a A hA)).eigenvalues) with hQdef
  set Rs := ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 with hRsdef
  have h3 := maximizer_clique_D103 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨hs, ht, hbp0, -, -, hD103b0⟩ := h3
  have h4 := maximizer_clique_D104 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  have h5 := maximizer_clique_D105 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m0, hm0eq, -, -, hbA, -, -⟩ := h5
  have hl := maximizer_clique_lambda hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m1, lam, hm1eq, -, -, -, -, hRpos0, -, -, hD60, hlamT⟩ := hl
  have hm10 : m1 = m0 := hm1eq.trans hm0eq.symm
  rw [hm10] at hD60
  rw [← hm0eq] at h4
  have hRpos : 0 < Rs := hRpos0
  have hD6 : (1 - lam - (1 - a)) * Rs ≤ (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
      (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := hD60
  obtain ⟨-, hsmall0⟩ := hlamT T hT
  have hsmall : (T.card : ℝ) / r ≤ 3 / 2 * (Q / r) → (Q / r) ^ 2 ≤ 1 - lam := hsmall0
  -- Q ≥ 2 from the universal vertex
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hroot0 := maximizer_second_universal_root hn a ha A hA hbox hmax p hx hbottom hY T hT hTne
  have hroot : (1 + Real.sqrt (4 * (T.card : ℝ) - 3)) / 2 ≤ Q := hroot0
  rw [hm3, show (4 : ℝ) * 3 - 3 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hroot
  have hlam : (Q / r) ^ 2 ≤ 1 - lam := by
    apply hsmall
    rw [hm3, show 3 / 2 * (Q / r) = (3 / 2 * Q) / r by ring]
    exact (div_le_div_iff_of_pos_right hr).mpr (by linarith)
  -- r < 3 and q^2 > 4/9
  have hr30 := maximizer_clique_r_lt_card hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  have hr3 : r < 3 := by
    have : r < (S.card : ℝ) := hr30
    linarith
  have hq0 := maximizer_three_second_ratio hn a ha A hA hbox hmax p hx hbottom hY T hT hm hr3
  have hq : 4 / 9 < (Q / r) ^ 2 := hq0
  -- the pattern split
  have hpat := maximizer_second_pattern hn a ha A hA hbox hmax p hx hbottom hY T hT hRpos
  obtain ⟨-, -, -, h3case0, -⟩ := hpat
  have h3case : 15 / 16 ≤ Rs ∨ Q ^ 2 * Rs = 4 := h3case0 hm
  have hcase : 15 / 16 ≤ Rs ∨ ((Q / r) ^ 2 * Rs = 4 / r ^ 2 ∧ 0 < r ∧ r < 3) := by
    rcases h3case with h | h
    · exact Or.inl h
    · right
      refine ⟨?_, hr, hr3⟩
      rw [div_pow, div_mul_eq_mul_div, h]
  rw [hk3] at hbp0 hD103b0 h4 hD6
  have hbp : 2 / 3 < (1 - (1 - b)) / (1 + (3 / r - 1)) := by
    have e : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [← e]
    exact hbp0
  exact k3_three_case_excluded (3 / r - 1) (1 - b) (1 - a) lam Rs
    (1 / 4 + (3 / r - m0) * ((3 / r - m0) + (b - m0)) / (1 / r) ^ 2) ((Q / r) ^ 2) r
    (by rw [← hk3]; exact hs) ht ⟨hb, by linarith [ha.1]⟩ hbp hD103b0 h4
    (by rw [← hk3]; exact hbA) hq hlam hRpos.le hcase hD6

/-- **Case `k = 3`, `m ≥ 4` excluded at a positive-sum maximizer** (§10.10): a three-vertex
clique first component with a second pattern on at least four vertices and `0 < b` is
impossible. -/
lemma maximizer_k3_large_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → S.card = 3 →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → 4 ≤ T.card →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl hk T hT hm b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hk3 : (S.card : ℝ) = 3 := by exact_mod_cast hk
  set Q := sSup (Set.range (negativeMask_isHermitian z H
    (endpointDeficit_isHermitian a A hA)).eigenvalues) with hQdef
  set Rs := ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 with hRsdef
  have h3 := maximizer_clique_D103 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨hs, ht, hbp0, -, -, hD103b0⟩ := h3
  have h4 := maximizer_clique_D104 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  have h5 := maximizer_clique_D105 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m0, hm0eq, -, -, hbA, -, -⟩ := h5
  have hl := maximizer_clique_lambda hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m1, lam, hm1eq, -, -, -, hqb0, hRpos0, -, -, hD60, hlamT⟩ := hl
  have hm10 : m1 = m0 := hm1eq.trans hm0eq.symm
  rw [hm10] at hD60
  rw [← hm0eq] at h4
  have hRpos : 0 < Rs := hRpos0
  have hqb : Q / r ≤ b := hqb0
  have hD6 : (1 - lam - (1 - a)) * Rs ≤ (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
      (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := hD60
  obtain ⟨hD70, -⟩ := hlamT T hT
  have hD7 : lam ≤ (1 + (1 - b) * ((T.card : ℝ) / r - b)) * (1 - (Q / r) ^ 2) := hD70
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hroot0 := maximizer_second_universal_root hn a ha A hA hbox hmax p hx hbottom hY T hT hTne
  have hroot : (1 + Real.sqrt (4 * (T.card : ℝ) - 3)) / 2 ≤ Q := hroot0
  have hr30 := maximizer_clique_r_lt_card hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  have hr3 : r < 3 := by
    have : r < (S.card : ℝ) := hr30
    linarith
  have hQr : Q < r := by
    have : Q / r < 1 := by linarith
    rwa [div_lt_one hr] at this
  have hpat := maximizer_second_pattern hn a ha A hA hbox hmax p hx hbottom hY T hT hRpos
  obtain ⟨-, h58, -, -, -⟩ := hpat
  have hRs : 5 / 8 ≤ Rs := h58 hm
  rw [hk3] at hbp0 hD103b0 h4 hD6
  have hbp : 2 / 3 < (1 - (1 - b)) / (1 + (3 / r - 1)) := by
    have e : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [← e]
    exact hbp0
  have hD7' : lam ≤ (1 + (1 - (1 - (1 - b))) * ((T.card : ℝ) / r - (1 - (1 - b)))) *
      (1 - (Q / r) ^ 2) := by
    rw [show 1 - (1 - (1 - b)) = 1 - b by ring, show 1 - (1 - b) = b by ring]
    exact hD7
  exact k3_large_case_excluded T.card (3 / r - 1) (1 - b) (1 - a) lam Rs
    (1 / 4 + (3 / r - m0) * ((3 / r - m0) + (b - m0)) / (1 / r) ^ 2) Q r hm
    (by rw [← hk3]; exact hs) ht ⟨hb, by linarith [ha.1]⟩ hbp hD103b0 h4
    (by rw [← hk3]; exact hbA) hroot hQr hr3 (by rw [show 1 - (1 - b) = b by ring]; exact hqb)
    hD7' hRs hD6

/-- The golden ratio `φ = (1 + √5)/2` satisfies `8/5 < φ < 2`. -/
lemma golden_bounds : 8 / 5 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 < 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

/-- A lower bound on a factor transfers through a product bounded by a nonnegative quantity:
`f R ≤ X`, `0 ≤ R0 ≤ R`, `0 ≤ X` give `f R0 ≤ X`, whatever the sign of `f`. -/
lemma factor_lower_scalar (f R R0 X : ℝ) (hR : R0 ≤ R) (hR0 : 0 ≤ R0) (hX : 0 ≤ X)
    (h : f * R ≤ X) : f * R0 ≤ X := by
  rcases le_or_gt 0 f with hf | hf
  · nlinarith
  · nlinarith

/-- **Case `k = 2` excluded at a positive-sum maximizer** (§10.10): a two-vertex clique first
component with `0 < b` is impossible. Here `Q < r < 2` forces exactly two active vertices on
the second side, so `Q ≥ φ`, `R_* ≥ 2 - φ` and §10.9 applies. -/
lemma maximizer_k2_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → S.card = 2 →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl hk b hb0 hb1 hbT hbeq hKQ
  classical
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hk2 : (S.card : ℝ) = 2 := by exact_mod_cast hk
  set Q := sSup (Set.range (negativeMask_isHermitian z H
    (endpointDeficit_isHermitian a A hA)).eigenvalues) with hQdef
  set Rs := ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 with hRsdef
  set T := Finset.univ.filter (fun i => ∃ j, negativeMask z H i j = 1) with hTdef
  have hT : ∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1 := fun i => by simp [hTdef]
  have h3 := maximizer_clique_D103 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨hs, ht, -, -, -, hD103b0⟩ := h3
  have h4 := maximizer_clique_D104 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  have h5 := maximizer_clique_D105 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m0, hm0eq, -, -, hbA, -, -⟩ := h5
  have hl := maximizer_clique_lambda hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m1, lam, hm1eq, -, -, hq00, hqb0, hRpos0, -, -, hD60, hlamT⟩ := hl
  have hm10 : m1 = m0 := hm1eq.trans hm0eq.symm
  rw [hm10] at hD60
  rw [← hm0eq] at h4
  have hRpos : 0 < Rs := hRpos0
  have hqb : Q / r ≤ b := hqb0
  have hq0 : 0 ≤ Q / r := hq00
  have hD6 : (1 - lam - (1 - a)) * Rs ≤ (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
      (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := hD60
  obtain ⟨-, hsmall0⟩ := hlamT T hT
  have hsmall : (T.card : ℝ) / r ≤ 3 / 2 * (Q / r) → (Q / r) ^ 2 ≤ 1 - lam := hsmall0
  -- r < 2 and Q < r
  have hr20 := maximizer_clique_r_lt_card hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  have hr2 : r < 2 := by
    have : r < (S.card : ℝ) := hr20
    linarith
  have hQr : Q < r := by
    have : Q / r < 1 := by linarith
    rwa [div_lt_one hr] at this
  -- exactly two active vertices
  have hmge0 := maximizer_second_count_ge hn a ha A hA hbox hmax p hx hbottom hY S hS hcl T hT b
    hb0 hb1 hbT hbeq hKQ
  have hmge : 2 ≤ T.card := by rw [← hk]; exact hmge0
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hroot0 := maximizer_second_universal_root hn a ha A hA hbox hmax p hx hbottom hY T hT hTne
  have hroot : (1 + Real.sqrt (4 * (T.card : ℝ) - 3)) / 2 ≤ Q := hroot0
  have hm2 : T.card = 2 := by
    by_contra hne
    have h3le : (3 : ℝ) ≤ T.card := by exact_mod_cast (by omega : 3 ≤ T.card)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsq : Real.sqrt 9 ≤ Real.sqrt (4 * (T.card : ℝ) - 3) := Real.sqrt_le_sqrt (by linarith)
    rw [h9] at hsq
    linarith
  have hm2r : (T.card : ℝ) = 2 := by exact_mod_cast hm2
  rw [hm2r, show (4 : ℝ) * 2 - 3 = 5 by norm_num] at hroot
  obtain ⟨hphi, hphi2⟩ := golden_bounds
  have hrphi : 8 / 5 < r := by linarith
  -- the scalar inputs
  have hs4 : 2 / r - 1 < 1 / 4 := by
    have : 2 / r < 5 / 4 := by
      rw [div_lt_iff₀ hr]
      linarith
    linarith
  have hbp : 4 / 5 < (1 - (1 - b)) / (1 + (2 / r - 1)) := by
    rw [show (1 - (1 - b)) / (1 + (2 / r - 1)) = b * r / 2 by field_simp; ring]
    have hbr : Q ≤ b * r := by
      have := mul_le_mul_of_nonneg_right hqb hr.le
      rwa [div_mul_cancel₀ _ hr.ne'] at this
    linarith
  have hlam : ((1 + Real.sqrt 5) / 2 / r) ^ 2 ≤ 1 - lam := by
    have hq2 : (Q / r) ^ 2 ≤ 1 - lam := by
      apply hsmall
      rw [hm2r, show 3 / 2 * (Q / r) = (3 / 2 * Q) / r by ring]
      exact (div_le_div_iff_of_pos_right hr).mpr (by linarith)
    have hle : (1 + Real.sqrt 5) / 2 / r ≤ Q / r := (div_le_div_iff_of_pos_right hr).mpr hroot
    have : ((1 + Real.sqrt 5) / 2 / r) ^ 2 ≤ (Q / r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    linarith
  have hpat := maximizer_second_pattern hn a ha A hA hbox hmax p hx hbottom hY T hT hRpos
  obtain ⟨-, -, -, -, h2case⟩ := hpat
  have hR2 : 2 - (1 + Real.sqrt 5) / 2 ≤ Rs := h2case hm2
  have hbA' : (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) * (((S.card : ℝ) / r - m0) + (b - m0)) /
      (1 / r) ^ 2) ≤ 1 := hbA
  rw [hk2] at hD103b0 h4 hD6 hbA'
  have hD106 : (1 - lam - (1 - a)) * (2 - (1 + Real.sqrt 5) / 2) ≤
      (1 - (1 - a) * (1 / 4 + (2 / r - m0) * ((2 / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := by
    have hRHS : 0 ≤ (1 - (1 - a) * (1 / 4 + (2 / r - m0) * ((2 / r - m0) + (b - m0)) /
        (1 / r) ^ 2)) / 4 := by linarith
    exact factor_lower_scalar _ Rs _ _ hR2 (by linarith) hRHS hD6
  exact k2_case_excluded (2 / r - 1) (1 - b) (1 - a) lam
    (1 / 4 + (2 / r - m0) * ((2 / r - m0) + (b - m0)) / (1 / r) ^ 2) r
    (by rw [← hk2]; exact hs) hs4 ht ⟨hb, by linarith [ha.1]⟩ hbp hD103b0 h4 hbA' hr hr2 hlam hD106

/-- **Case `k = 3` excluded at a positive-sum maximizer** (§§10.11–10.12): the second pattern
has `m ≥ k = 3` active vertices, and both `m = 3` and `m ≥ 4` are excluded. -/
lemma maximizer_k3_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → S.card = 3 →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl hk b hb0 hb1 hbT hbeq hKQ
  classical
  set T := Finset.univ.filter (fun i => ∃ j, negativeMask z H i j = 1) with hTdef
  have hT : ∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1 := fun i => by simp [hTdef]
  have hmge0 := maximizer_second_count_ge hn a ha A hA hbox hmax p hx hbottom hY S hS hcl T hT b
    hb0 hb1 hbT hbeq hKQ
  have hmge : 3 ≤ T.card := by rw [← hk]; exact hmge0
  rcases (by omega : T.card = 3 ∨ 4 ≤ T.card) with hm | hm
  · exact maximizer_k3_three_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl hk T hT hm b
      hb0 hb1 hbT hbeq hKQ
  · exact maximizer_k3_large_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl hk T hT hm b
      hb0 hb1 hbT hbeq hKQ

/-- **The third moment** (§10.7): for weights `w ≥ 0` and a kernel `D` with entries in `[0,1]`,
`T_3 = ⟨D1, D(D1)⟩ ≤ ⟨1, D1⟩^2 = M^2`. -/
lemma third_moment_le_sq {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hent : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    weightedPair w (kernelAction w D 1) (kernelAction w D (kernelAction w D 1)) ≤
      weightedPair w 1 (kernelAction w D 1) ^ 2 := by
  set v := kernelAction w D 1 with hv
  set M := weightedPair w 1 v with hM
  have hv0 : ∀ i, 0 ≤ v i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (mul_nonneg (hent i j).1 zero_le_one)
  have hMsum : M = ∑ j, w j * v j := by
    simp only [hM, weightedPair, Pi.one_apply, mul_one]
  have hKv : ∀ i, kernelAction w D v i ≤ M := by
    intro i
    rw [hMsum]
    simp only [kernelAction]
    apply Finset.sum_le_sum
    intro j _
    have := mul_le_mul_of_nonneg_right (hent i j).2 (hv0 j)
    have := mul_le_mul_of_nonneg_left this (hw j)
    linarith
  calc weightedPair w v (kernelAction w D v) = ∑ i, w i * v i * kernelAction w D v i := rfl
    _ ≤ ∑ i, w i * v i * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hKv i) (mul_nonneg (hw i) (hv0 i))
    _ = M ^ 2 := by rw [← Finset.sum_mul, ← hMsum, sq]

/-- **(D10.6) in mass units, scalar form** (§10.6): from
`(1 - beta)(F - Q^2) - (b^2 - q^2)/h^2 ≤ X/4` with `q^2 = h^2 Q^2`, `0 ≤ beta`, `0 < h^2`:
`(1 - beta)(h^2 F) ≤ b^2 + (h^2/4) X`. -/
lemma D106_mass_scalar (beta F Q b q h X : ℝ) (hbeta : 0 ≤ beta) (hh : 0 < h)
    (hq : q = h * Q) (hD6 : (1 - beta) * (F - Q ^ 2) - (b ^ 2 - q ^ 2) / h ^ 2 ≤ X / 4) :
    (1 - beta) * (h ^ 2 * F) ≤ b ^ 2 + h ^ 2 / 4 * X := by
  have hh2 : 0 < h ^ 2 := by positivity
  have e : (1 - beta) * (F - Q ^ 2) - (b ^ 2 - q ^ 2) / h ^ 2 =
      ((1 - beta) * (h ^ 2 * F) - b ^ 2 + beta * q ^ 2) / h ^ 2 := by
    rw [hq]
    field_simp
    ring
  rw [e, div_le_iff₀ hh2] at hD6
  have : 0 ≤ beta * q ^ 2 := mul_nonneg hbeta (sq_nonneg q)
  nlinarith

/-- **`M ≤ T^2` at a positive-sum maximizer** (§10.7): on the active set `T` of the negative
pattern, `h^2 Σ C^2 ≤ (|T|/r)^2`. -/
lemma maximizer_second_mass_le {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    ∀ z : Fin n → ℝ, ∀ T : Finset (Fin n),
      (∀ i, i ∈ T ↔ ∃ j, negativeMask z (endpointDeficit a A) i j = 1) →
      (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z (endpointDeficit a A) i j ^ 2 ≤
        ((T.card : ℝ) / r) ^ 2 := by
  intro r z T hT
  set H := endpointDeficit a A with hHdef
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hNh := negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hval : ∀ i j, negativeMask z H i j = if z i < 0 ∧ z j < 0 then H i j else 0 :=
    fun i j => rfl
  have hentN : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hD i j
    · exact ⟨le_rfl, zero_le_one⟩
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hsupp : ∀ i j, negativeMask z H i j ≠ 0 → i ∈ T ∧ j ∈ T := by
    intro i j hne
    have h1 : negativeMask z H i j = 1 := (hbinN i j).resolve_left hne
    exact ⟨(hT i).mpr ⟨j, h1⟩, (hT j).mpr ⟨i, by rw [hsymmN]; exact h1⟩⟩
  have hfro := frobenius_le_card_sq (negativeMask z H) T hsupp hentN
  have e : ((T.card : ℝ) / r) ^ 2 = (1 / r) ^ 2 * (T.card : ℝ) ^ 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hfro (by positivity)

/-- **`T < 4 b` for `k ≥ 4` at a positive-sum maximizer** (§10.7): in the clique case with
`|S| ≥ 4` and `0 < b`, the active mass of the negative pattern satisfies
`0 < |T|/r ≤ N - p < 3p < 4b`. -/
lemma maximizer_large_k_active_lt {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → 4 ≤ S.card →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      0 < (T.card : ℝ) / r ∧ (T.card : ℝ) / r < 4 * b := by
  intro r eta z TQ U H gH KQ S hS hcl hk T hT b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hmge0 := maximizer_second_count_ge hn a ha A hA hbox hmax p hx hbottom hY S hS hcl T hT b
    hb0 hb1 hbT hbeq hKQ
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast (by omega : 0 < T.card)
  refine ⟨by positivity, ?_⟩
  have hTneg : ∀ i ∈ T, z i < 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    by_contra hzi
    have h0 : negativeMask z H i j = 0 := by
      change (if z i < 0 ∧ z j < 0 then H i j else 0) = 0
      exact ite_eq_right_iff.mpr fun h => absurd h.1 hzi
    rw [h0] at hj
    exact zero_ne_one hj
  have hsub : T ⊆ Finset.univ.filter (fun i => z i < 0) := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTneg i hi⟩
  have hTle0 : ∑ _i ∈ T, 1 / r ≤ TQ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hTsum : ∑ _i ∈ T, 1 / r = (T.card : ℝ) / r := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hTle : (T.card : ℝ) / r ≤ TQ := hTsum ▸ hTle0
  have hcp := maximizer_clique_pressure hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  obtain ⟨-, hTP0, -⟩ := hcp
  have hrep := positive_maximizer_replacement (by omega) a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hTPQ0, -⟩ := hrep
  have hTPQ : (S.card : ℝ) / r + TQ = n * (1 / r) := by
    have h1 : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = n * (1 / r) := hTPQ0
    have h2 : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r = (S.card : ℝ) / r := hTP0
    linarith
  have hloc := maximizer_clique_location hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0
    hb1 hbT hbeq hKQ
  obtain ⟨-, hxP0, -⟩ := hloc
  have hxP : (n : ℝ) * (1 / r) / (3 + a) < (S.card : ℝ) / r := hxP0
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hN : (n : ℝ) * (1 / r) < (3 + a) * ((S.card : ℝ) / r) := by
    have := (div_lt_iff₀ hc).mp hxP
    linarith
  have h3 := maximizer_clique_D103 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨-, -, hratio0, -⟩ := h3
  have hpos : 0 < (S.card : ℝ) / r := by
    have : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    positivity
  have hratio : 1 - 1 / (S.card : ℝ) < b / ((S.card : ℝ) / r) := by
    have e1 : 1 - (1 - b) = b := by ring
    have e2 : 1 + ((S.card : ℝ) / r - 1) = (S.card : ℝ) / r := by ring
    rw [e1, e2] at hratio0
    exact hratio0
  have hk4 : (4 : ℝ) ≤ S.card := by exact_mod_cast hk
  have h34 : 3 / 4 ≤ 1 - 1 / (S.card : ℝ) := by
    have : 1 / (S.card : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk4
    linarith
  have hbp : 3 / 4 * ((S.card : ℝ) / r) < b := by
    have := (lt_div_iff₀ hpos).mp (lt_of_le_of_lt h34 hratio)
    linarith
  have hap : a * ((S.card : ℝ) / r) < (S.card : ℝ) / r := by nlinarith [ha.2]
  linarith

/-- **Small cliques excluded at a positive-sum maximizer** (§10.2, §§10.10–10.12): a clique
first component on at most three vertices with `0 < b` is impossible. `k = 1` fails as
`1 ≤ Q < r < k` (the second pattern is nonempty, its universal-vertex root is at least `1`, and
`Q/r ≤ b < 1`); `k = 2` and `k = 3` are excluded. -/
lemma maximizer_clique_small_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → S.card ≤ 3 →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl hk3 b hb0 hb1 hbT hbeq hKQ
  classical
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  set Q := sSup (Set.range (negativeMask_isHermitian z H
    (endpointDeficit_isHermitian a A hA)).eigenvalues) with hQdef
  set T := Finset.univ.filter (fun i => ∃ j, negativeMask z H i j = 1) with hTdef
  have hT : ∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1 := fun i => by simp [hTdef]
  have hTb0 := maximizer_second_active_mass hn a ha A hA hbox hmax p hx hbottom hY T hT b hb0.le hb1
    hbeq
  have hTb : b ≤ (T.card : ℝ) / r := hTb0
  have hTpos : 0 < T.card := by
    by_contra h0
    have h0' : T.card = 0 := by omega
    rw [h0'] at hTb
    simp at hTb
    linarith
  have hTne : T.Nonempty := Finset.card_pos.mp hTpos
  have hroot0 := maximizer_second_universal_root hn a ha A hA hbox hmax p hx hbottom hY T hT hTne
  have hroot : (1 + Real.sqrt (4 * (T.card : ℝ) - 3)) / 2 ≤ Q := hroot0
  have hT1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hTpos
  have hsq : (1 : ℝ) ≤ Real.sqrt (4 * (T.card : ℝ) - 3) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 4 * (T.card : ℝ) - 3 by linarith)
    rwa [Real.sqrt_one] at this
  have hQ1 : 1 ≤ Q := by linarith
  have hqb0 := maximizer_second_root_le_mass (by omega) a ha.2 A hA hbox hmax p hx hbottom hY b
    hb0.le hb1 hbeq
  have hqb : Q / r ≤ b := hqb0
  have hQr : Q < r := by
    have : Q / r < 1 := by linarith
    rwa [div_lt_one hr] at this
  have hrk0 := maximizer_clique_r_lt_card hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  have hrk : r < (S.card : ℝ) := hrk0
  have hk2 : 2 ≤ S.card := by
    have : (1 : ℝ) < S.card := by linarith
    exact_mod_cast this
  rcases (by omega : S.card = 2 ∨ S.card = 3) with hk | hk
  · exact maximizer_k2_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl hk b hb0 hb1 hbT
      hbeq hKQ
  · exact maximizer_k3_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl hk b hb0 hb1 hbT
      hbeq hKQ

/-- **The second moment** (§10.7), unweighted core: for a symmetric `C` supported on `S × S`
with `m = |S| > 0`, row sums `d` and `e = Σ d`, `2 m Σ d_i^2 ≤ m^2 Σ C^2 + e^2`. This is
`Σ E^2 ≥ 0` for `E = m C - d 1_Sᵀ - 1_S dᵀ + (e/m) 1_S 1_Sᵀ`, whose rows and columns are
orthogonal to `1_S`. -/
lemma second_moment_core {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hsymm : ∀ i j, C i j = C j i)
    (S : Finset (Fin n)) (hsupp : ∀ i j, C i j ≠ 0 → i ∈ S ∧ j ∈ S) (hS : 0 < S.card) :
    2 * (S.card : ℝ) * ∑ i, (∑ j, C i j) ^ 2 ≤
      (S.card : ℝ) ^ 2 * ∑ i, ∑ j, C i j ^ 2 + (∑ i, ∑ j, C i j) ^ 2 := by
  set m : ℝ := (S.card : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hS
  set u : Fin n → ℝ := fun i => if i ∈ S then 1 else 0 with hu
  set d : Fin n → ℝ := fun i => ∑ j, C i j with hd
  set e : ℝ := ∑ i, d i with he
  set E : Fin n → Fin n → ℝ := fun i j => m * C i j - d i * u j - u i * d j + e / m * u i * u j
    with hE
  have hEij : ∀ i j, E i j = m * C i j - d i * u j - u i * d j + e / m * u i * u j :=
    fun i j => rfl
  have hCu : ∀ i j, C i j * u j = C i j := by
    intro i j
    by_cases h : C i j = 0
    · rw [h]; ring
    · simp [u, (hsupp i j h).2]
  have huC : ∀ i j, u i * C i j = C i j := by
    intro i j
    by_cases h : C i j = 0
    · rw [h]; ring
    · simp [u, (hsupp i j h).1]
  have huu : ∀ j, u j * u j = u j := fun j => by simp only [u]; split_ifs <;> norm_num
  have hsu : ∑ j, u j = m := by
    simp only [u]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hrowC : ∀ i, ∑ j, C i j * u j = d i := fun i => Finset.sum_congr rfl fun j _ => hCu i j
  have hcolC : ∀ j, ∑ i, u i * C i j = d j := by
    intro j
    rw [Finset.sum_congr rfl fun i _ => huC i j]
    exact Finset.sum_congr rfl fun i _ => hsymm i j
  have hud : ∀ i, u i * d i = d i := by
    intro i
    change u i * (∑ k, C i k) = ∑ k, C i k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => huC i k
  have hdu : ∑ j, d j * u j = e := by
    rw [Finset.sum_congr rfl fun j _ => by rw [mul_comm, hud j]]
  have huu_sum : ∑ j, u j * u j = m := by
    rw [Finset.sum_congr rfl fun j _ => huu j]
    exact hsu
  -- rows and columns of E are orthogonal to u
  have hrow : ∀ i, ∑ j, E i j * u j = 0 := by
    intro i
    have h1 : ∑ j, E i j * u j = ∑ j, (m * (C i j * u j) - d i * (u j * u j) -
        u i * (d j * u j) + e / m * u i * (u j * u j)) :=
      Finset.sum_congr rfl fun j _ => by rw [hEij]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hrowC, huu_sum, hdu]
    linear_combination (u i) * (div_mul_cancel₀ e hm0.ne')
  have hEsymm : ∀ i j, E i j = E j i := fun i j => by rw [hEij, hEij, hsymm i j]; ring
  have hcol : ∀ j, ∑ i, E i j * u i = 0 := by
    intro j
    have : ∀ i, E i j * u i = E j i * u i := fun i => by rw [hEsymm i j]
    rw [Finset.sum_congr rfl fun i _ => this i]
    exact hrow j
  -- Σ E^2 = m Σ E C
  have h1 : ∀ i j, E i j ^ 2 = m * (E i j * C i j) - d i * (E i j * u j) - d j * (E i j * u i) +
      e / m * u i * (E i j * u j) := by
    intro i j
    calc E i j ^ 2 = E i j * (m * C i j - d i * u j - u i * d j + e / m * u i * u j) := by
          rw [← hEij, sq]
      _ = _ := by ring
  have z1i : ∀ i, ∑ j, d i * (E i j * u j) = 0 := fun i => by rw [← Finset.mul_sum, hrow, mul_zero]
  have z3i : ∀ i, ∑ j, e / m * u i * (E i j * u j) = 0 := fun i => by
    rw [← Finset.mul_sum, hrow, mul_zero]
  have z2 : ∑ i, ∑ j, d j * (E i j * u i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hcol, mul_zero]
  have hsq : ∑ i, ∑ j, E i j ^ 2 = m * ∑ i, ∑ j, E i j * C i j := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => z1i i, Finset.sum_congr rfl fun i _ => z3i i, z2,
      Finset.mul_sum]
    simp only [Finset.mul_sum, Finset.sum_const_zero]
    ring
  -- Σ E C
  have h2 : ∀ i j, E i j * C i j = m * C i j ^ 2 - d i * (C i j * u j) - d j * (u i * C i j) +
      e / m * u i * (C i j * u j) := fun i j => by rw [hEij]; ring
  have y1i : ∀ i, ∑ j, d i * (C i j * u j) = d i ^ 2 := fun i => by
    rw [← Finset.mul_sum, hrowC, sq]
  have y3i : ∀ i, ∑ j, e / m * u i * (C i j * u j) = e / m * d i := fun i => by
    rw [← Finset.mul_sum, hrowC, mul_assoc, hud]
  have y2 : ∑ i, ∑ j, d j * (u i * C i j) = ∑ j, d j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hcolC, sq]
  have hEC : ∑ i, ∑ j, E i j * C i j =
      m * ∑ i, ∑ j, C i j ^ 2 - 2 * ∑ i, d i ^ 2 + e / m * e := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => y1i i, Finset.sum_congr rfl fun i _ => y3i i, y2,
      ← Finset.mul_sum, ← he]
    simp only [← Finset.mul_sum]
    ring
  have hnn : 0 ≤ ∑ i, ∑ j, E i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hsq, hEC] at hnn
  have e3 : m * (e / m * e) = e ^ 2 := by
    have := div_mul_cancel₀ e hm0.ne'
    calc m * (e / m * e) = (e / m * m) * e := by ring
      _ = e ^ 2 := by rw [this, sq]
  change 2 * m * ∑ i, d i ^ 2 ≤ m ^ 2 * ∑ i, ∑ j, C i j ^ 2 + e ^ 2
  nlinarith [hnn, e3]

/-- **`hT2` at a positive-sum maximizer** (§10.7): on the active set `T` of the negative
pattern `C`, with cell mass `h = 1/r`, `T_2 = ⟨K1, K1⟩`, `M = h^2 Σ C^2` and `T_m = |T|/r > 0`:
`T_2 ≤ M (T_m + M/T_m)/2`. -/
lemma maximizer_second_moment {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    ∀ z : Fin n → ℝ, ∀ T : Finset (Fin n),
      (∀ i, i ∈ T ↔ ∃ j, negativeMask z (endpointDeficit a A) i j = 1) → 0 < T.card →
      weightedPair (fun _ => 1 / r) (kernelAction (fun _ => 1 / r) (negativeMask z
          (endpointDeficit a A)) 1) (kernelAction (fun _ => 1 / r) (negativeMask z
          (endpointDeficit a A)) 1) ≤
        (1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z (endpointDeficit a A) i j ^ 2) *
          (((T.card : ℝ) / r +
            (1 / r) ^ 2 * (∑ i, ∑ j, negativeMask z (endpointDeficit a A) i j ^ 2) /
              ((T.card : ℝ) / r)) / 2) := by
  intro r z T hT hTpos
  set H := endpointDeficit a A with hHdef
  set C := negativeMask z H with hCdef
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hNh := negativeMask_isHermitian z H (endpointDeficit_isHermitian a A hA)
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hval : ∀ i j, C i j = if z i < 0 ∧ z j < 0 then H i j else 0 := fun i j => rfl
  have hbinN : ∀ i j, C i j = 0 ∨ C i j = 1 := by
    intro i j
    rw [hval]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, C i j = C j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hsupp : ∀ i j, C i j ≠ 0 → i ∈ T ∧ j ∈ T := by
    intro i j hne
    have h1 : C i j = 1 := (hbinN i j).resolve_left hne
    exact ⟨(hT i).mpr ⟨j, h1⟩, (hT j).mpr ⟨i, by rw [hsymmN]; exact h1⟩⟩
  have hcore := second_moment_core C hsymmN T hsupp hTpos
  set m : ℝ := (T.card : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hTpos
  set e := ∑ i, ∑ j, C i j with he
  set D2 := ∑ i, (∑ j, C i j) ^ 2 with hD2
  have hsq : ∑ i, ∑ j, C i j ^ 2 = e := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases hbinN i j with h | h <;> rw [h] <;> norm_num
  have hv : ∀ i, kernelAction (fun _ => 1 / r) C 1 i = 1 / r * ∑ j, C i j := by
    intro i
    simp only [kernelAction, Pi.one_apply, mul_one, Finset.mul_sum]
  have hT2 : weightedPair (fun _ => 1 / r) (kernelAction (fun _ => 1 / r) C 1)
      (kernelAction (fun _ => 1 / r) C 1) = (1 / r) ^ 3 * D2 := by
    have hterm : ∀ i, 1 / r * kernelAction (fun _ => 1 / r) C 1 i *
        kernelAction (fun _ => 1 / r) C 1 i = (1 / r) ^ 3 * (∑ j, C i j) ^ 2 :=
      fun i => by rw [hv i]; ring
    simp only [weightedPair]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  rw [hT2, hsq]
  rw [hsq] at hcore
  have h1r : 0 < 1 / r := by positivity
  have key : (1 / r) ^ 2 * e * ((m / r + (1 / r) ^ 2 * e / (m / r)) / 2) =
      (1 / r) ^ 3 * ((m ^ 2 * e + e ^ 2) / (2 * m)) := by
    field_simp
  rw [key]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Parseval in the ordered eigenbasis of a Hermitian matrix: `x ⬝ y = Σ (e_i ⬝ x)(e_i ⬝ y)`. -/
lemma ordered_parseval {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (x y : Fin n → ℝ) :
    x ⬝ᵥ y = ∑ i, (orderedVector hB i ⬝ᵥ x) * (orderedVector hB i ⬝ᵥ y) := by
  have h1 := ordered_norm hB (x + y)
  have h2 := ordered_norm hB (x - y)
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct] at h1 h2
  have hc : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm x y
  have key : ∑ i, (orderedVector hB i ⬝ᵥ x + orderedVector hB i ⬝ᵥ y) ^ 2 -
      ∑ i, (orderedVector hB i ⬝ᵥ x - orderedVector hB i ⬝ᵥ y) ^ 2 =
      4 * ∑ i, (orderedVector hB i ⬝ᵥ x) * (orderedVector hB i ⬝ᵥ y) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- In the ordered eigenbasis, `e_i ⬝ (B x) = λ_i (e_i ⬝ x)`. -/
lemma ordered_coord_mulVec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (x : Fin n → ℝ) (i : Fin n) :
    orderedVector hB i ⬝ᵥ (B *ᵥ x) = orderedValue hB i * (orderedVector hB i ⬝ᵥ x) := by
  rw [dotProduct_mulVec]
  have hT : orderedVector hB i ᵥ* B = B *ᵥ orderedVector hB i := by
    rw [← Matrix.mulVec_transpose]
    congr 1
  rw [hT, orderedVector_eigen, smul_dotProduct, smul_eq_mul]

/-- **(D10.9) in spectral form** (§10.7): for a Hermitian `B` whose eigenvalues satisfy
`|λ| ≤ q < 1`, and `ψ - B ψ = φ`:
`(1 - q^2)(⟨φ, Bψ⟩ - ⟨φ, Bφ⟩) ≤ ⟨Bφ, Bφ⟩ + ⟨Bφ, B(Bφ)⟩`. -/
lemma spectral_resolvent_moment {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (q : ℝ) (hq1 : q < 1) (hlam : ∀ i, |orderedValue hB i| ≤ q) (φ ψ : Fin n → ℝ)
    (hψ : ψ - B *ᵥ ψ = φ) :
    (1 - q ^ 2) * (φ ⬝ᵥ (B *ᵥ ψ) - φ ⬝ᵥ (B *ᵥ φ)) ≤
      (B *ᵥ φ) ⬝ᵥ (B *ᵥ φ) + (B *ᵥ φ) ⬝ᵥ (B *ᵥ (B *ᵥ φ)) := by
  set c : Fin n → ℝ := fun i => orderedVector hB i ⬝ᵥ φ with hc
  set d : Fin n → ℝ := fun i => orderedVector hB i ⬝ᵥ ψ with hd
  set l : Fin n → ℝ := fun i => orderedValue hB i with hl
  have hcd : ∀ i, d i - l i * d i = c i := by
    intro i
    have := congrArg (fun v => orderedVector hB i ⬝ᵥ v) hψ
    simp only [dotProduct_sub] at this
    rw [ordered_coord_mulVec] at this
    exact this
  have hBφ : ∀ i, orderedVector hB i ⬝ᵥ (B *ᵥ φ) = l i * c i := fun i => ordered_coord_mulVec hB φ i
  have hBψ : ∀ i, orderedVector hB i ⬝ᵥ (B *ᵥ ψ) = l i * d i := fun i => ordered_coord_mulVec hB ψ i
  have hBBφ : ∀ i, orderedVector hB i ⬝ᵥ (B *ᵥ (B *ᵥ φ)) = l i * (l i * c i) := fun i => by
    rw [ordered_coord_mulVec, hBφ]
  rw [ordered_parseval hB φ (B *ᵥ ψ), ordered_parseval hB φ (B *ᵥ φ),
    ordered_parseval hB (B *ᵥ φ) (B *ᵥ φ), ordered_parseval hB (B *ᵥ φ) (B *ᵥ (B *ᵥ φ))]
  simp only [hBφ, hBψ, hBBφ]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hli : |l i| ≤ q := hlam i
  have hl1 : l i < 1 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hli hq1)
  have hl2 : l i ^ 2 ≤ q ^ 2 := by
    have := sq_abs (l i)
    nlinarith [abs_nonneg (l i)]
  have hci : c i = d i * (1 - l i) := by linarith [hcd i]
  have hci' : orderedVector hB i ⬝ᵥ φ = d i * (1 - l i) := hci
  simp only [hci, hci']
  have key : (l i * (d i * (1 - l i)) * (l i * (d i * (1 - l i))) + l i * (d i * (1 - l i)) *
      (l i * (l i * (d i * (1 - l i))))) - (1 - q ^ 2) * (d i * (1 - l i) * (l i * d i) -
      d i * (1 - l i) * (l i * (d i * (1 - l i))))
      = (l i * d i) ^ 2 * (1 - l i) * (q ^ 2 - l i ^ 2) := by ring
  have : 0 ≤ (l i * d i) ^ 2 * (1 - l i) * (q ^ 2 - l i ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  linarith

/-- `|λ| ≤ top` in the ordered eigenbasis of a nonnegative symmetric matrix. -/
lemma ordered_abs_le_sSup {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hnn : ∀ i j, 0 ≤ D i j) (i : Fin n) :
    |orderedValue hD i| ≤ sSup (Set.range hD.eigenvalues) :=
  nonnegative_spectral_abs_le_top D hD hnn (orderedIndex n i)

/-- **(D10.9) at a positive-sum maximizer** (§10.7): with `w = 1/r`, `K` the weighted second
pattern, `M = h^2 Σ C^2`, `T_2 = ⟨K1, K1⟩`, `T_3 = ⟨K1, K(K1)⟩` and `q = Q/r`:
`(1 - q^2)(b^2/(1-b) - M) ≤ T_2 + T_3`. The resolvent vector is `g'` (`gA` on the active set,
`1` off it), which solves `g' - K g' = 1`. -/
lemma maximizer_second_D109 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let Q := sSup (Set.range (negativeMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      ∀ b : ℝ, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ →
      (1 - (Q / r) ^ 2) * (b ^ 2 / (1 - b) - (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2) ≤
        weightedPair (fun _ => 1 / r) (kernelAction (fun _ => 1 / r) (negativeMask z H) 1)
            (kernelAction (fun _ => 1 / r) (negativeMask z H) 1) +
          weightedPair (fun _ => 1 / r) (kernelAction (fun _ => 1 / r) (negativeMask z H) 1)
            (kernelAction (fun _ => 1 / r) (negativeMask z H)
              (kernelAction (fun _ => 1 / r) (negativeMask z H) 1)) := by
  intro r z H TQ U Q T hT b hb0 hb1 hbeq
  have hn0 : 0 < n := by omega
  have hneg := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hz0, -, hnz0, hq10⟩ := hneg
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  set g : Fin n → ℝ := fun i => if z i < 0 then -z i else 0 with hgdef
  set SQ := Finset.univ.filter (fun i => z i < 0) with hSQ
  have hgeq : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) H g i = g i - 1 := by
    intro i hi
    have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        -kernelAction (fun _ => 1 / r) H g i := by
      simp only [kernelAction, g, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j < 0
      · simp only [hj, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · simp [← h0]
        · simp only [hcut i j (mul_neg_of_neg_of_pos hzi hpos), hj, ite_false]
          ring
    have hzi1 : kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz i
    simp only [g, hzi, ite_true]
    linarith
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hcolN : ∀ i j, negativeMask z H i j * g j = H i j * g j := by
    intro i j
    by_cases hj : z j < 0
    · by_cases hi : z i < 0
      · simp [negativeMask, hi, hj]
      · simp only [negativeMask, hi, false_and, ite_false, zero_mul]
        have hzi : 0 < z i := lt_of_le_of_ne (not_lt.mp hi) (hnz i).symm
        rw [hcut i j (mul_neg_of_pos_of_neg hzi hj)]
        ring
    · simp [hgdef, hj]
  have hgeqN : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) (negativeMask z H) g i = g i - 1 := by
    intro i hi
    rw [← hgeq i hi]
    simp only [kernelAction]
    exact Finset.sum_congr rfl fun j _ => by rw [hcolN i j]
  have hnnN : ∀ i j, 0 ≤ negativeMask z H i j := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact (hD i j).1
    · exact le_rfl
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hTout : ∀ i ∉ T, ∀ j, negativeMask z H i j = 0 := by
    intro i hi j
    rcases hbinN i j with h | h
    · exact h
    · exact absurd ((hT i).mpr ⟨j, h⟩) hi
  have hTneg : ∀ i ∈ T, z i < 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    by_contra hzi
    simp [negativeMask, hzi] at hj
  set gA : Fin n → ℝ := fun i => if i ∈ T then g i else 0 with hgAdef
  have hg0 : ∀ i, 0 ≤ g i := fun i => by simp only [g]; split_ifs with h <;> linarith
  have hgA0 : ∀ i, 0 ≤ gA i := fun i => by simp only [gA]; split_ifs <;> simp [hg0 i]
  have hoffA : ∀ i ∉ T, gA i = 0 := fun i hi => by simp [gA, hi]
  have hKA : ∀ i, kernelAction (fun _ => 1 / r) (negativeMask z H) gA i =
      kernelAction (fun _ => 1 / r) (negativeMask z H) g i := by
    intro i
    simp only [kernelAction]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [gA, hj]
    · rw [hsymmN i j, hTout j hj i]
      ring
  have heqA : ∀ i ∈ T, kernelAction (fun _ => 1 / r) (negativeMask z H) gA i = gA i - 1 := by
    intro i hi
    rw [hKA i, hgeqN i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTneg i hi⟩)]
    simp [gA, hi]
  set q := sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
    hNh).eigenvalues) with hqdef
  have hq1 : q < 1 := hq10
  -- the active sums
  have hterm : ∀ i, 1 / r * gA i - (if i ∈ T then 1 / r else 0) =
      1 / r * g i - (if z i < 0 then 1 / r else 0) := by
    intro i
    by_cases hi : i ∈ T
    · simp [gA, hi, hTneg i hi]
    · by_cases hzi : z i < 0
      · have hrow : kernelAction (fun _ => 1 / r) (negativeMask z H) g i = 0 := by
          simp only [kernelAction]
          exact Finset.sum_eq_zero fun j _ => by rw [hTout i hi j]; ring
        have h1 := hgeqN i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩)
        rw [hrow] at h1
        have hg1 : g i = 1 := by linarith
        simp [gA, hi, hzi, hg1]
      · simp [gA, hi, hzi, g]
  have hGA : ∑ i, 1 / r * gA i - ∑ i ∈ T, 1 / r = U - TQ := by
    have h1 : ∑ i, 1 / r * gA i - ∑ i ∈ T, 1 / r =
        ∑ i, (1 / r * gA i - (if i ∈ T then 1 / r else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have h2 : U - TQ = ∑ i, (1 / r * g i - (if z i < 0 then 1 / r else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hTsum : ∑ i ∈ T, 1 / r = (T.card : ℝ) / r := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hM : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (negativeMask z H) 1) =
      (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2 := by
    simp only [weightedPair, kernelAction, Pi.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases hbinN i j with h | h <;> rw [h] <;> ring
  have hqQ : q = Q / r := by
    rw [hqdef, weighted_top_const hn0 (1 / r) (by positivity) (negativeMask z H) hNh hnnN]
    ring
  have hqQ : q = Q / r := by
    rw [hqdef, weighted_top_const hn0 (1 / r) (by positivity) (negativeMask z H) hNh hnnN]
    ring
  -- the resolvent vector
  set K := kernelAction (fun _ => 1 / r) (negativeMask z H) with hKdef
  set g' : Fin n → ℝ := fun i => if i ∈ T then gA i else 1 with hg'def
  have hKg' : ∀ i, K g' i = K gA i := by
    intro i
    simp only [hKdef, kernelAction]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [g', hj]
    · rw [hsymmN i j, hTout j hj i]
      ring
  have hrow0 : ∀ i ∉ T, K gA i = 0 := by
    intro i hi
    simp only [hKdef, kernelAction]
    exact Finset.sum_eq_zero fun j _ => by rw [hTout i hi j]; ring
  have hres : ∀ i, K g' i = g' i - 1 := by
    intro i
    rw [hKg' i]
    by_cases hi : i ∈ T
    · rw [heqA i hi]
      simp [g', gA, hi]
    · rw [hrow0 i hi]
      simp [g', hi]
  set B := weightedArray (fun _ => 1 / r) (negativeMask z H) with hBdef
  have hBK : ∀ x : Fin n → ℝ, B *ᵥ x = K x := fun x =>
    funext fun i => weightedArray_const_mulVec (1 / r) (by positivity) (negativeMask z H) x i
  have hψ : g' - B *ᵥ g' = 1 := by
    rw [hBK]
    funext i
    simp only [Pi.sub_apply, Pi.one_apply, hres i]
    ring
  have hBnn := weightedArray_nonneg (fun _ => 1 / r) (negativeMask z H) hnnN
  have hlam : ∀ i, |orderedValue (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
      hNh) i| ≤ q := fun i => ordered_abs_le_sSup _ _ hBnn i
  have hsp := spectral_resolvent_moment (weightedArray_isHermitian (fun _ => 1 / r)
    (negativeMask z H) hNh) q hq1 hlam 1 g' hψ
  rw [hBK, hBK, hBK] at hsp
  -- the four sums
  have hG : 1 / r * (1 ⬝ᵥ K g') = b ^ 2 / (1 - b) := by
    rw [hbeq, ← hGA]
    have h1 : ∑ i, 1 / r * gA i - ∑ i ∈ T, 1 / r =
        ∑ i, (1 / r * gA i - (if i ∈ T then 1 / r else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [h1, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.one_apply, one_mul, hres i]
    by_cases hi : i ∈ T
    · simp [g', hi]
      ring
    · simp [g', gA, hi]
  have hM1 : 1 / r * (1 ⬝ᵥ K 1) = (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2 := by
    rw [← hM]
    simp only [dotProduct, weightedPair, Pi.one_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT2 : 1 / r * (K 1 ⬝ᵥ K 1) = weightedPair (fun _ => 1 / r) (K 1) (K 1) := by
    simp only [dotProduct, weightedPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT3 : 1 / r * (K 1 ⬝ᵥ K (K 1)) = weightedPair (fun _ => 1 / r) (K 1) (K (K 1)) := by
    simp only [dotProduct, weightedPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← hG, ← hM1, ← hT2, ← hT3, ← hqQ]
  have h1r : 0 < 1 / r := by positivity
  have := mul_le_mul_of_nonneg_left hsp h1r.le
  nlinarith [this]

/-- **The clique case with `k ≥ 4` is excluded at a positive-sum maximizer** (§10.10): every
input of `large_k_case_excluded` is supplied at the maximizer. -/
lemma maximizer_large_k_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) → 4 ≤ S.card →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl hk T hT b hb0 hb1 hbT hbeq hKQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hk4 : (4 : ℝ) ≤ S.card := by exact_mod_cast hk
  set Q := sSup (Set.range (negativeMask_isHermitian z H
    (endpointDeficit_isHermitian a A hA)).eigenvalues) with hQdef
  set Rs := ∑ i, ∑ j, negativeMask z H i j ^ 2 - Q ^ 2 with hRsdef
  have h3 := maximizer_clique_D103 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨hs, ht, hbp0, hgrid, hD103a, hD103b⟩ := h3
  have h4 := maximizer_clique_D104 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  have h5 := maximizer_clique_D105 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m0, hm0eq, -, -, hbA, -, -⟩ := h5
  have hl := maximizer_clique_lambda hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m1, lam, hm1eq, -, -, -, -, hRpos0, hlamid0, hlam0, hD60, hlamT⟩ := hl
  have hm10 : m1 = m0 := hm1eq.trans hm0eq.symm
  rw [hm10] at hD60
  rw [← hm0eq] at h4
  have hRpos : 0 < Rs := hRpos0
  have hlamid : lam * ((1 / r) ^ 2 * Rs) = b ^ 2 - (Q / r) ^ 2 := hlamid0
  have hD6 : (1 - lam - (1 - a)) * Rs ≤ (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) *
      (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)) / 4 := hD60
  obtain ⟨hD70, -⟩ := hlamT T hT
  have hD7 : lam ≤ (1 + (1 - b) * ((T.card : ℝ) / r - b)) * (1 - (Q / r) ^ 2) := hD70
  have hcount := maximizer_second_count_ge hn a ha A hA hbox hmax p hx hbottom hY S hS hcl T hT b
    hb0 hb1 hbT hbeq hKQ
  have hm : 4 ≤ T.card := le_trans hk hcount
  have hpat := maximizer_second_pattern hn a ha A hA hbox hmax p hx hbottom hY T hT hRpos
  obtain ⟨-, h58, -, -, -⟩ := hpat
  have hRs : 5 / 8 ≤ Rs := h58 hm
  have hact := maximizer_large_k_active_lt hn a ha A hA hbox hmax p hx hbottom hY S hS hcl hk T hT
    b hb0 hb1 hbT hbeq hKQ
  have hmass := maximizer_second_mass_le hn a ha A hA hbox hmax z T hT
  have h6 := maximizer_clique_D106 hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hb0 hb1 hbT
    hbeq hKQ
  obtain ⟨m2, hm2eq, -, -, -, -, -, hD6m0⟩ := h6
  have hm20 : m2 = m0 := hm2eq.trans hm0eq.symm
  rw [hm20] at hD6m0
  have hD106m := D106_mass_scalar (1 - a) (∑ i, ∑ j, negativeMask z H i j ^ 2) Q b (Q / r) (1 / r)
    (1 - (1 - a) * (1 / 4 + ((S.card : ℝ) / r - m0) * (((S.card : ℝ) / r - m0) + (b - m0)) /
      (1 / r) ^ 2)) hb.le (by positivity) (by ring) hD6m0
  have hT2 := maximizer_second_moment hn a ha A hA hbox hmax hbottom z T hT (by omega)
  -- the third moment
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hentN : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hD i j
    · exact ⟨le_rfl, zero_le_one⟩
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hM : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (negativeMask z H) 1) =
      (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2 := by
    simp only [weightedPair, kernelAction, Pi.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases hbinN i j with h | h <;> rw [h] <;> ring
  have hT3 := third_moment_le_sq (fun _ => 1 / r) (fun _ => by positivity) (negativeMask z H) hentN
  rw [hM] at hT3
  have hD109 := maximizer_second_D109 hn a ha A hA hbox hmax p hx hbottom hY T hT b hb0.le hb1 hbeq
  have hM0 : 0 ≤ (1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _)
  have hratio : 3 / 4 < (1 - (1 - b)) / (1 + ((S.card : ℝ) / r - 1)) := by
    have : 1 / (S.card : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk4
    have hbp : 1 - 1 / (S.card : ℝ) < (1 - (1 - b)) / (1 + ((S.card : ℝ) / r - 1)) := hbp0
    linarith
  have e1 : (1 : ℝ) - (1 - b) = b := by ring
  have e2 : (1 : ℝ) - (1 - (1 - b)) = 1 - b := by ring
  exact large_k_case_excluded S.card ((S.card : ℝ) / r - 1) (1 - b) (1 - a) lam Rs
    (1 / 4 + ((S.card : ℝ) / r - m0) * (((S.card : ℝ) / r - m0) + (b - m0)) / (1 / r) ^ 2)
    ((1 / r) ^ 2 * ∑ i, ∑ j, negativeMask z H i j ^ 2) ((Q / r) ^ 2) ((T.card : ℝ) / r)
    _ _ (1 / r) hk4 hs ht ⟨hb, by linarith [ha.1]⟩ hratio hD103a hD103b h4 hbA (by positivity)
    hgrid (by rw [e1]; exact hD106m) hact.1 hmass (by rw [e1]; exact hact.2) hM0 hT2 hT3
    (by rw [e2, e1]; exact hD109) (by rw [e2, e1]; exact hD7)
    (by rw [e1]; linear_combination hlamid) hlam0 hRs hD6

/-- **The clique case with a nonzero second component is excluded** (§10): at a positive-sum
maximizer whose positive pattern is a clique `S`, no `b` with `0 < b` meets the hypotheses. -/
lemma maximizer_clique_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      ∀ b : ℝ, 0 < b → b < 1 → b ≤ TQ → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ →
      False := by
  intro r eta z TQ U H gH KQ S hS hcl b hb0 hb1 hbT hbeq hKQ
  classical
  rcases le_or_gt S.card 3 with hk | hk
  · exact maximizer_clique_small_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl hk b hb0
      hb1 hbT hbeq hKQ
  · set T := Finset.univ.filter (fun i => ∃ j, negativeMask z H i j = 1) with hTdef
    have hT : ∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1 := fun i => by simp [T]
    exact maximizer_large_k_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl (by omega) T
      hT b hb0 hb1 hbT hbeq hKQ

/-- **`hbound` on the clique branch** (§10): at a positive-sum maximizer with `K_b ≤ K_Q` whose
positive pattern `S` is a clique, the spread bound holds. The second-side mass `b` of the
replacement step is `0` (the target, `maximizer_zero_second_bound`) or positive (excluded by
`maximizer_clique_excluded`). -/
lemma maximizer_positive_clique_bound {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = 1) →
      spread A hA ^ 2 ≤ maxSpreadSq n a := by
  intro r eta z TQ U H gH KQ S hS hKb hcl
  have hn0 : 0 < n := by omega
  obtain ⟨-, -, q, b, -, -, -, -, -, hb0, hb1, hbT, hbeq, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hSne := maximizer_first_component_nonempty hn a ha A hA hbox hmax p hx hbottom hY S hS
  rcases eq_or_lt_of_le hb0 with h0 | hpos
  · have hU : U - TQ = 0 := by
      have e : U - TQ = b ^ 2 / (1 - b) := hbeq.symm
      rw [e, ← h0]
      norm_num
    exact maximizer_zero_second_bound hn a ha A hA hbox hmax p hx hbottom hY S hS hSne hcl hU
  · exact (maximizer_clique_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hcl b hpos hb1
      hbT hbeq (hKb b hb0 hb1 hbeq)).elim

/-- A matrix `B = w wᵀ - u uᵀ` has quadratic form at most `(w ⬝ x)^2`. -/
lemma quadratic_le_of_rank_one_sub {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (w u : Fin n → ℝ)
    (hB : ∀ i j, B i j = w i * w j - u i * u j) (x : Fin n → ℝ) :
    x ⬝ᵥ (B *ᵥ x) ≤ (w ⬝ᵥ x) ^ 2 := by
  have h1 : ∀ i, x i * (B *ᵥ x) i =
      (w i * x i) * (w ⬝ᵥ x) - (u i * x i) * (u ⬝ᵥ x) := by
    intro i
    simp only [mulVec, dotProduct, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : x ⬝ᵥ (B *ᵥ x) = (w ⬝ᵥ x) ^ 2 - (u ⬝ᵥ x) ^ 2 := by
    rw [dotProduct, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    have hw : ∑ i, w i * x i = w ⬝ᵥ x := rfl
    have hu : ∑ i, u i * x i = u ⬝ᵥ x := rfl
    rw [hw, hu]
    ring
  rw [h2]
  nlinarith [sq_nonneg (u ⬝ᵥ x)]

/-- **Below a rank-one form, only the top eigenvalue is positive**: if `xᵀBx ≤ (w ⬝ x)^2` for
every `x`, every ordered eigenvalue after the first is at most `0`. -/
lemma tail_nonpos_of_le_rank_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian)
    (w : Fin n → ℝ) (hle : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤ (w ⬝ᵥ x) ^ 2) (i j : Fin n) (hij : i < j) :
    orderedValue hB j ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hanti : orderedValue hB j ≤ orderedValue hB i := orderedValue_antitone hB hij.le
  have hne : i ≠ j := hij.ne
  set ei := orderedVector hB i
  set ej := orderedVector hB j
  have hii : ei ⬝ᵥ ei = 1 := by rw [orderedVector_dot]; simp
  have hjj : ej ⬝ᵥ ej = 1 := by rw [orderedVector_dot]; simp
  have hij' : ei ⬝ᵥ ej = 0 := by rw [orderedVector_dot]; simp [hne]
  have hji : ej ⬝ᵥ ei = 0 := by rw [dotProduct_comm]; exact hij'
  set al := w ⬝ᵥ ej
  set ga := -(w ⬝ᵥ ei)
  by_cases h0 : al = 0
  · have := hle ej
    rw [orderedVector_eigen, dotProduct_smul, hjj, smul_eq_mul, mul_one] at this
    have hal : w ⬝ᵥ ej = 0 := h0
    rw [hal] at this
    linarith
  · set x := al • ei + ga • ej
    have hwx : w ⬝ᵥ x = 0 := by
      simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul, al, ga]
      ring
    have hBx : B *ᵥ x = (al * orderedValue hB i) • ei + (ga * orderedValue hB j) • ej := by
      simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, ei, ej, orderedVector_eigen, smul_smul]
    have hq : x ⬝ᵥ (B *ᵥ x) = al ^ 2 * orderedValue hB i + ga ^ 2 * orderedValue hB j := by
      rw [hBx]
      simp only [x, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hii, hjj, hij', hji]
      ring
    have := hle x
    rw [hq, hwx] at this
    have hal2 : 0 < al ^ 2 := by positivity
    nlinarith [sq_nonneg ga, mul_pos hal2 hpos]

/-- Equal Hermitian matrices have equal top eigenvalue. -/
lemma top_congr {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (h : X = Y) :
    sSup (Set.range hX.eigenvalues) = sSup (Set.range hY.eigenvalues) := by
  subst h
  rfl

/-- **§9.6, positive sum with empty second side, at the maximizer**: if the positive pattern is
the exceptional pair and the negative pattern is empty, the deficit pattern `H` is the pair
`w wᵀ - e_u e_uᵀ`. Its non-Perron eigenvalues are at most `0`, so `0 ≤ q ≤ phi`,
`t = |H|^2 - q^2 ≥ 2 - phi > 3/8`, and the deficit identity exceeds the allowance. -/
lemma maximizer_empty_second_side_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
        ∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = if i = u ∧ j = u then 0 else 1) →
      Qs ^ 2 = Qs + 1 → ∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2 = 2 - Qs →
      (∀ i j, negativeMask z H i j = 0) → False := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  intro r z H Qs S hS hpair hQs hR hneg0
  obtain ⟨u, hu, v, hv, hvu, hSeq, hpat⟩ := hpair
  have hn0 : 0 < k + 2 := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨-, -, hnz0, -⟩ := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx
    hbottom hY
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hH := endpointDeficit_isHermitian a A hA
  have hPh := positiveMask_isHermitian z H hH
  -- H is its positive pattern
  have hHpos : ∀ i j, H i j = positiveMask z H i j := by
    intro i j
    by_cases hpp : 0 < z i ∧ 0 < z j
    · simp [positiveMask, hpp]
    · have hP0 : positiveMask z H i j = 0 := by simp [positiveMask, hpp]
      rw [hP0]
      by_cases hnn : z i < 0 ∧ z j < 0
      · have := hneg0 i j
        simpa [negativeMask, hnn] using this
      · apply hcut
        rcases lt_or_gt_of_ne (hnz i) with hi | hi <;> rcases lt_or_gt_of_ne (hnz j) with hj | hj
        · exact absurd ⟨hi, hj⟩ hnn
        · exact mul_neg_of_neg_of_pos hi hj
        · exact mul_neg_of_pos_of_neg hi hj
        · exact absurd ⟨hi, hj⟩ hpp
  have hHP : H = positiveMask z H := Matrix.ext fun i j => hHpos i j
  have hbinP : ∀ i j, positiveMask z H i j = 0 ∨ positiveMask z H i j = 1 := by
    intro i j
    rw [← hHpos]
    exact hbinH i j
  have hsymmP : ∀ i j, positiveMask z H i j = positiveMask z H j i := by
    intro i j
    simpa using (hPh.apply i j).symm
  have hrow0 : ∀ i ∉ S, ∀ j, positiveMask z H i j = 0 := by
    intro i hi j
    rcases hbinP i j with h | h
    · exact h
    · exact absurd ((hS i).mpr ⟨j, h⟩) hi
  -- H = w wᵀ - e_u e_uᵀ
  set w : Fin (k + 2) → ℝ := fun i => if i ∈ S then 1 else 0 with hwdef
  set e : Fin (k + 2) → ℝ := fun i => if i = u then 1 else 0 with hedef
  have hform : ∀ i j, H i j = w i * w j - e i * e j := by
    intro i j
    rw [hHpos]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [hpat i hi j hj]
        by_cases hij : i = u ∧ j = u
        · obtain ⟨rfl, rfl⟩ := hij
          simp [w, e, hu]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
          have : e i * e j = 0 := by
            by_cases h1 : i = u
            · have h2 : j ≠ u := fun h2 => hij ⟨h1, h2⟩
              simp [e, h2]
            · simp [e, h1]
          simp [w, hi, hj, this]
      · have hju : j ≠ u := fun h => hj (h ▸ hu)
        rw [hsymmP, hrow0 j hj i]
        simp [w, e, hj, hju]
    · have hiu : i ≠ u := fun h => hi (h ▸ hu)
      rw [hrow0 i hi j]
      simp [w, e, hi, hiu]
  have hquad := quadratic_le_of_rank_one_sub H w e hform
  have htail := tail_nonpos_of_le_rank_one hH w hquad
  -- the top eigenvalue is Qs
  have hQs0 : 0 ≤ Qs := by
    have hPnn : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
      rcases hbinP i j with h | h <;> rw [h]
      norm_num
    obtain ⟨x, hx0, hxx, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hPh hPnn
    exact eigen_nonneg_of_nonneg _ hPnn x hx0 hxx Qs heig
  have hQs1 : 1 < Qs := by nlinarith
  have hp0 : orderedValue hH 0 = Qs := by
    rw [← orderedValue_zero_eq_sSup]
    exact top_congr hH hPh hHP
  have hp : 0 < orderedValue hH 0 := by rw [hp0]; linarith
  have hfrob : frobeniusSq H = 3 := by
    have : frobeniusSq H = ∑ i, ∑ j, positiveMask z H i j ^ 2 := by
      simp only [frobeniusSq, hHpos]
    rw [this]
    nlinarith
  -- the padded endpoint data and the deficit identity
  set beta := 1 - a with hbeta
  have hb1 : 0 < beta := hb
  obtain ⟨D⟩ := rank_one_padded_endpoints H (rankOneComplement H beta) hH
    (rankOneComplement_isHermitian H hH beta) 1 (1 / beta) (div_nonneg (by norm_num) hb1.le) rfl
  have hcpd := complement_padded_data H hH hbinH beta hb1 hp D
  obtain ⟨⟨hlo1, -⟩, -, ⟨hd1, hd2⟩, -, hrho, htau⟩ := hcpd
  have hDhi : D.hi ≤ 0 := by
    have hm := D.hi_mem
    rcases (insertDescending_mem 0 D.hi _).mp hm with h | h
    · rw [h]
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      rw [← hi]
      exact htail 0 _ (by simp [Fin.lt_def])
  have hdef := matrix_deficit_identity H hH hbinH beta hb1 (by linarith) D
  dsimp only at hdef
  have hAeq : binaryComplement (1 - beta) H = A := by
    ext i j
    simp only [binaryComplement, H, endpointDeficit, hbeta]
    rw [show (1 : ℝ) - (1 - (1 - a)) = 1 - a by ring, mul_div_cancel₀ _ hb.ne']
    ring
  rw [spread_congr hAeq _ hA] at hdef
  have hallow := maximizer_rounding_allowance hn a ⟨by linarith [ha.1], ha.2⟩ A hA hmax
  set q := orderedValue hH 0 + D.delta with hqdef
  set tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
    (fun x => x ^ 2)).sum with htaudef
  have htau0 : 0 ≤ tau := by nlinarith [sq_nonneg D.survivor]
  have hq0 : 0 ≤ q := by linarith
  have hqQ : q ≤ Qs := by linarith
  have hq2 : q ^ 2 ≤ Qs ^ 2 := pow_le_pow_left₀ hq0 hqQ 2
  have h138 : Qs < 13 / 8 := by nlinarith
  have ht : 3 / 8 < frobeniusSq H - q ^ 2 := by
    rw [hfrob]
    linarith
  have hc : (4 : ℝ) - beta = 3 + a := by rw [hbeta]; ring
  apply empty_second_side_excluded beta (frobeniusSq H - q ^ 2)
    ((4 * ((k + 2 : ℕ) : ℝ) ^ 2 / (4 - beta) - spread A hA ^ 2) / beta)
    ⟨hb1, by linarith [ha.1]⟩ ht
  · rw [hdef]
    nlinarith [sq_nonneg (q - ((k + 2 : ℕ) : ℝ) / (4 - beta))]
  · rw [hc, hbeta]
    linarith [hallow.1, hallow.2]

/-- **§9.6, positive sum: the second side of the exceptional pair has at most one vertex.** Its
root satisfies `Q < r < phi`: `Q/r < 1` for the negative side, and `1 < q ≤ Q_*/r` with
`Q_* = phi` for the positive side. A pattern on two or more vertices has root at least `phi`. -/
lemma maximizer_exceptional_second_card {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    Qs ^ 2 = Qs + 1 → 0 ≤ Qs →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card ≤ 1 := by
  intro r z H Qs hQs hQs0 T hT
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨-, -, -, hq10⟩ := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx
    hbottom hY
  obtain ⟨-, -, q, b, hq1, -, -, hqP, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hH := endpointDeficit_isHermitian a A hA
  have hD : ∀ i j, 0 ≤ H i j := fun i j => div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
  have hPnn : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    simp only [positiveMask]
    split_ifs
    · exact hD i j
    · exact le_rfl
  have hNnn : ∀ i j, 0 ≤ negativeMask z H i j := fun i j => by
    simp only [negativeMask]
    split_ifs
    · exact hD i j
    · exact le_rfl
  have hPh := positiveMask_isHermitian z H hH
  have hNh := negativeMask_isHermitian z H hH
  have hwP := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hPh hPnn
  have hwN := weighted_top_const hn0 (1 / r) (by positivity) (negativeMask z H) hNh hNnn
  have hqQs : q ≤ 1 / r * Qs := by
    have : q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
        hPh).eigenvalues) := hqP
    rw [hwP] at this
    exact this
  have hQr : 1 / r * sSup (Set.range hNh.eigenvalues) < 1 := by
    have : sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask z H)
        hNh).eigenvalues) < 1 := hq10
    rw [hwN] at this
    exact this
  have hrQs : r < Qs := by
    have h1 : 1 < 1 / r * Qs := lt_of_lt_of_le hq1 hqQs
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hr, one_mul] at h1
    exact h1
  have hQlt : sSup (Set.range hNh.eigenvalues) < r := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hr] at hQr
    exact hQr
  by_contra hcard
  push Not at hcard
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hroot0 := maximizer_second_universal_root hn a ha A hA hbox hmax p hx hbottom hY T hT hTne
  have hroot : (1 + Real.sqrt (4 * (T.card : ℝ) - 3)) / 2 ≤ sSup (Set.range hNh.eigenvalues) :=
    hroot0
  have hc2 : (2 : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hs5 : Real.sqrt 5 ≤ Real.sqrt (4 * (T.card : ℝ) - 3) := Real.sqrt_le_sqrt (by linarith)
  have hphi : Qs = (1 + Real.sqrt 5) / 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hfac : (Qs - (1 + Real.sqrt 5) / 2) * (Qs - (1 - Real.sqrt 5) / 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · nlinarith
  linarith

/-- **§9.8, the cost quotient**, scalar form in vertex units: with `C(x) = x^2/(1 + e x)`,
`1 < r ≤ P ≤ phi < 2`, `B = beta/n` and `e ≤ B (1 + e r)` (that is, `e/(1 + e r) ≤ beta/n`):
`(1 + e r)[C(phi) - C(P)] ≥ (1 - 2B)(phi^2 - P^2)`. The two factors of the exact quotient lose at
most `B (phi - r)` and `B P/2`. -/
lemma singleton_cost_quotient (e r P phi B : ℝ) (he : 0 < e) (hr : 1 < r) (hrP : r ≤ P)
    (hPphi : P ≤ phi) (hphi2 : phi < 2) (hB : 0 ≤ B) (hB1 : B * 2 ≤ 1)
    (hk : e ≤ B * (1 + e * r)) :
    (1 - 2 * B) * (phi ^ 2 - P ^ 2) ≤
      (1 + e * r) * (phi ^ 2 / (1 + e * phi) - P ^ 2 / (1 + e * P)) := by
  have hP0 : 0 < P := by linarith
  have hphi0 : 0 < phi := by linarith
  have h1 : 0 < 1 + e * phi := by positivity
  have h2 : 0 < 1 + e * P := by positivity
  have h3 : 0 < phi + P := by positivity
  set F1 := (1 + e * r) / (1 + e * phi) with hF1def
  set F2 := (phi + P + e * phi * P) / ((phi + P) * (1 + e * P)) with hF2def
  have hid : (1 + e * r) * (phi ^ 2 / (1 + e * phi) - P ^ 2 / (1 + e * P)) =
      (phi ^ 2 - P ^ 2) * (F1 * F2) := by
    rw [hF1def, hF2def]
    field_simp
    ring
  have hF1 : 1 - (phi - r) * B ≤ F1 := by
    rw [hF1def, le_div_iff₀ h1]
    have hk' : e ≤ B * (1 + e * phi) := by
      nlinarith [mul_nonneg hB (mul_nonneg he.le (sub_nonneg.mpr (hrP.trans hPphi)))]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hrP.trans hPphi)) (sub_nonneg.mpr hk')]
  have hF2 : 1 - B * P / 2 ≤ F2 := by
    rw [hF2def, le_div_iff₀ (by positivity)]
    have hk2 : e ≤ B * (1 + e * P) := by
      nlinarith [mul_nonneg hB (mul_nonneg he.le (sub_nonneg.mpr hrP))]
    have key : e * P ≤ B / 2 * (1 + e * P) * (phi + P) := by
      nlinarith [mul_nonneg (mul_nonneg hB h2.le) (sub_nonneg.mpr hPphi)]
    nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr key)]
  have hu0 : 0 ≤ 1 - (phi - r) * B := by nlinarith
  have hv0 : 0 ≤ 1 - B * P / 2 := by nlinarith
  have hprod : (1 - (phi - r) * B) * (1 - B * P / 2) ≤ F1 * F2 :=
    mul_le_mul hF1 hF2 hv0 (hu0.trans hF1)
  have hlow : 1 - 2 * B ≤ (1 - (phi - r) * B) * (1 - B * P / 2) := by
    nlinarith [mul_nonneg (mul_nonneg hB (sub_nonneg.mpr (hrP.trans hPphi)))
      (mul_nonneg hB hP0.le)]
  have hsq : 0 ≤ phi ^ 2 - P ^ 2 := by nlinarith
  rw [hid]
  nlinarith [mul_le_mul_of_nonneg_left (hlow.trans hprod) hsq]

/-- **The two-clique saving at a positive-sum maximizer** (§§9.2, 9.8), in vertex units: for a
replacement mass `0 < q ≤ q_P` and `K_b ≤ K_Q`, with `e = eta/r`, `m = |S|`, `beta = 1 - a`:
`(1 - beta m/n) R_* + (1 + eta)[C(Q_*) - C(q r)] ≤ (1 + eta) r^2 kappa`, where
`kappa = (K_P - K_q) + (K_Q - K_b)`. This is (D9.2) with the exact remainder, without (D9.1). -/
lemma maximizer_two_clique_saving {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) (q b : ℝ) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
    0 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    cliqueCost eta b ≤ KQ →
    (1 - (1 - a) * S.card / n) * Rs +
        (1 + eta) * (Qs ^ 2 / (1 + eta / r * Qs) - (q * r) ^ 2 / (1 + eta / r * (q * r))) ≤
      (1 + eta) * (r ^ 2 * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b))) := by
  intro r eta z H gH KP KQ Qs Rs S hS hq hqP hKQ
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  have hfloor := maximizer_resolvent_floor hn a ha A hA hbox hmax p hx hbottom hY S hS
  obtain ⟨heqP, -, -⟩ :=
    positive_maximizer_positive_side_cost hn a ha A hA hbox hmax p hx hbottom hY
  set T := 1 - (1 - a) * S.card / n with hT
  set lo := T / (1 + eta) with hlo
  have hlo_le : ∀ i, lo ≤ (if 0 < z i then gH i else 1) := fun i => by
    rw [hlo, div_le_iff₀ (by linarith)]
    linarith [hfloor i]
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian z H hH
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbinP : ∀ i j, positiveMask z H i j = 0 ∨ positiveMask z H i j = 1 := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hentriesP : ∀ i j, 0 ≤ positiveMask z H i j ∧ positiveMask z H i j ≤ 1 := by
    intro i j
    rcases hbinP i j with h | h <;> rw [h] <;> norm_num
  have hrem := replacement_cost_remainder hn0 (fun _ => 1 / r) (fun _ => by positivity)
    (positiveMask z H) hDP hentriesP eta lo heta'.le (fun j => if 0 < z j then gH j else 1)
    hlo_le heqP
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP
    (fun i j => (hentriesP i j).1)
  have hmass := kernel_mass_binary (1 / r) (positiveMask z H) hbinP
  rw [hqP', hmass] at hrem
  rw [hqP'] at hqP
  have hQs : 0 < Qs := by
    have : 0 < 1 / r * Qs := lt_of_lt_of_le hq hqP
    have h1r : 0 < 1 / r := by positivity
    exact pos_of_mul_pos_right this h1r.le
  set e := eta / r with he
  have hX1 : r ^ 2 * cliqueCost eta (1 / r * Qs) = Qs ^ 2 / (1 + e * Qs) := by
    have hd : 0 < 1 + e * Qs := by positivity
    simp only [cliqueCost]
    rw [he]
    field_simp
  have hX2 : r ^ 2 * cliqueCost eta q = (q * r) ^ 2 / (1 + e * (q * r)) := by
    have hd : 0 < 1 + eta * q := by positivity
    simp only [cliqueCost]
    rw [he]
    field_simp
  have hRs : r ^ 2 * ((1 / r) ^ 2 * ∑ i, ∑ j, positiveMask z H i j ^ 2 - (1 / r * Qs) ^ 2) =
      Rs := by
    simp only [Rs]
    field_simp
  have hA1 : Qs ^ 2 / (1 + e * Qs) + Rs * lo ≤ r ^ 2 * KP := by
    have := mul_le_mul_of_nonneg_left hrem (sq_nonneg r)
    rw [mul_add, hX1, ← mul_assoc, hRs] at this
    exact this
  have hA3 : 0 ≤ r ^ 2 * (KQ - cliqueCost eta b) :=
    mul_nonneg (sq_nonneg r) (by linarith)
  have hTlo : T * Rs = (1 + eta) * (Rs * lo) := by
    rw [hlo]
    field_simp
  have hB : (1 + eta) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r)) + Rs * lo) ≤
      (1 + eta) * (r ^ 2 * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b))) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [← hX2]
    nlinarith [hA1, hA3]
  calc T * Rs + (1 + eta) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r))) =
      (1 + eta) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r)) + Rs * lo) := by
        rw [hTlo]; ring
    _ ≤ _ := hB

/-- **(D2.1) and (D6.1) for a general replacement** at a positive-sum maximizer: for masses
`0 < b ≤ q ≤ q_P`, `q + b ≤ N`, `K_b ≤ K_Q` and the replacement's bottom eigenvalue `-1`, with
`m0` the middle magnitude: both squares, the middle term and the saving fit the allowance. -/
lemma maximizer_replacement_D21_D61 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) (q b : ℝ) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    0 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    0 < b → b ≤ q → q + b ≤ N → cliqueCost eta b ≤ KQ →
    orderedValue (weightedComplement_isHermitian (diagonal ![q, b, 0])
      (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg (Fin.last 2) = -1 →
    ∃ m0 : ℝ, m0 = twoCliqueMiddle a q b (N - q - b) ∧ 0 ≤ m0 ∧ m0 < b ∧
      0 ≤ (KP - cliqueCost eta q) + (KQ - cliqueCost eta b) ∧
      (3 + a) * ((q - m0) / (q + b - 2 * m0) * (q - N / (3 + a)) ^ 2 +
          (b - m0) / (q + b - 2 * m0) * (b - N / (3 + a)) ^ 2) +
        (1 - a) * (q - m0) * (b - m0) +
        2 * (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) ≤
      (3 + a) * ((1 / r) * integerDistance ((n : ℝ) / (3 + a))) ^ 2 := by
  intro r eta N z H gH KP KQ hq hqP hb0 hbq hqbN hKQ hbot
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hD61 := two_clique_D61_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY q b
    hq hqP hb0.le hqbN hKQ
  obtain ⟨hk0, hD⟩ := hD61
  set Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![q, b, 0])
    (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg.eigenvalues) with hLhat
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  set kappa := (KP - cliqueCost eta q) + (KQ - cliqueCost eta b) with hkappa
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
      2 * (1 + eta) * kappa ≤ (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hk0' : 0 ≤ kappa := hk0
  have ha' : -1 < a ∧ a < 1 := ⟨by linarith [ha.1], ha.2⟩
  have hspread := twoCliqueCompression_spread_of_bottom a q b (N - q - b) ha.2 hq.le hb0.le hbot
  have hdef := twoCliqueCompression_deficit a q b (N - q - b) ha' hq.le hb0.le (by linarith)
  obtain ⟨hm0, hmb⟩ := twoCliqueMiddle_bounds a q b (N - q - b) ha' hq hb0 hbq (by linarith)
  have hsec := twoCliqueMiddle_secular a q b (N - q - b) ha' hq hb0 hbq (by linarith)
  set m0 := twoCliqueMiddle a q b (N - q - b) with hm0def
  have hN' : q + b + (N - q - b) = q + b + (2 - (1 - a)) * m0 + m0 ^ 2 / (q - m0) +
      m0 ^ 2 / (b - m0) := by linear_combination hsec
  have hid := two_cliques_deficit (1 - a) ⟨hb, by linarith [ha.1]⟩ (q + b + (N - q - b)) q b m0
    (by linarith) hmb hN'
  rw [hid] at hdef
  have hNsum : q + b + (N - q - b) = N := by ring
  have h4 : (4 : ℝ) - (1 - a) = 3 + a := by ring
  rw [hNsum, hspread, h4] at hdef
  have hsq : ((1 - a) * (Lhat + 1)) ^ 2 = (1 - a) ^ 2 * (Lhat + 1) ^ 2 := by ring
  rw [hsq] at hdef
  refine ⟨m0, hm0def, hm0, hmb, hk0', ?_⟩
  linarith

/-- **§9.7, the exceptional pair's pressure** at a positive-sum maximizer: every positive vertex
is in the pair `S = {v, u}` (`u` unlooped), so `T_P = 2/r`; `r < Q_* = phi`, `1 + r - r^2 > 0`,
and the pair's weighted integral `(2r + 1)/(1 + r - r^2)` (from
`t_loop + t_pendant = r (t_loop + 1)`, `t_loop = r (t_pendant + 1)`) equals `beta + U`. -/
lemma maximizer_exceptional_pair_pressure {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
        ∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = if i = u ∧ j = u then 0 else 1) →
      Qs ^ 2 = Qs + 1 → 0 ≤ Qs →
      r < Qs ∧ 0 < 1 + r - r ^ 2 ∧
        ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r = 2 / r ∧
        (2 * r + 1) / (1 + r - r ^ 2) = (1 - a) + U := by
  intro r z H U Qs S hS hpair hQs hQs0
  obtain ⟨u, hu, v, hv, hvu, hSeq, hpat⟩ := hpair
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨hz0, hsum0, hnz0, -⟩ := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx
    hbottom hY
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hsum : ∑ i, (1 / r) * z i = 1 - a := hsum0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  obtain ⟨-, -, q, b, hq1, -, -, hqP, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hH := endpointDeficit_isHermitian a A hA
  have hD : ∀ i j, 0 ≤ H i j := fun i j => div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
  have hPnn : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    simp only [positiveMask]
    split_ifs
    · exact hD i j
    · exact le_rfl
  have hPh := positiveMask_isHermitian z H hH
  have hwP := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hPh hPnn
  have hqQs : q ≤ 1 / r * Qs := by
    have : q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
        hPh).eigenvalues) := hqP
    rw [hwP] at this
    exact this
  have hrQs : r < Qs := by
    have h1 : 1 < 1 / r * Qs := lt_of_lt_of_le hq1 hqQs
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hr, one_mul] at h1
    exact h1
  have hQs1 : 1 < Qs := by nlinarith
  have hA0 : 0 < 1 + r - r ^ 2 := by nlinarith
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hSpos : ∀ i ∈ S, 0 < z i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    by_contra hneg'
    simp [positiveMask, hneg'] at hj
  have hposS : ∀ i, 0 < z i → i ∈ S := by
    intro i hi
    by_contra hiS
    have hrow : ∀ j, H i j * z j = 0 := by
      intro j
      rcases lt_or_gt_of_ne (hnz j) with hj | hj
      · rw [hcut i j (mul_neg_of_pos_of_neg hi hj)]
        ring
      · have hP : positiveMask z H i j ≠ 1 := fun h => hiS ((hS i).mpr ⟨j, h⟩)
        have hPH : positiveMask z H i j = H i j := by simp [positiveMask, hi, hj]
        rcases hbinH i j with h | h
        · rw [h]
          ring
        · exact absurd (hPH.trans h) hP
    have hK : kernelAction (fun _ => 1 / r) H z i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hrow j]; ring
    linarith [hz i]
  have hfilt : Finset.univ.filter (fun i => 0 < z i) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hposS i, hSpos i⟩
  -- the kernel on the pair
  have hKS : ∀ i ∈ S, kernelAction (fun _ => 1 / r) H z i =
      1 / r * (positiveMask z H i v * z v + positiveMask z H i u * z u) := by
    intro i hi
    have hterm : ∀ j, 1 / r * (H i j * z j) =
        if j ∈ S then 1 / r * (positiveMask z H i j * z j) else 0 := by
      intro j
      by_cases hj : j ∈ S
      · have hPH : positiveMask z H i j = H i j := by
          simp [positiveMask, hSpos i hi, hSpos j hj]
        rw [ite_eq_left hj, hPH]
      · have hzj : z j < 0 := lt_of_le_of_ne (not_lt.mp fun h => hj (hposS j h)) (hnz j)
        rw [ite_eq_right hj, hcut i j (mul_neg_of_pos_of_neg (hSpos i hi) hzj)]
        ring
    simp only [kernelAction]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hSeq, Finset.sum_pair hvu]
    ring
  have hvS : v ∈ S := hv
  have huS : u ∈ S := hu
  have hvv := hpat v hvS v hvS
  have hvu' := hpat v hvS u huS
  have huv := hpat u huS v hvS
  have huu := hpat u huS u huS
  rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hvu)] at hvv hvu'
  rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hvu)] at huv
  rw [ite_eq_left ⟨rfl, rfl⟩] at huu
  have heqv := hz v
  have hequ := hz u
  rw [hKS v hvS, hvv, hvu'] at heqv
  rw [hKS u huS, huv, huu] at hequ
  have h1 : z v + z u = r * (z v + 1) := by
    field_simp at heqv
    linarith
  have h2 : z v = r * (z u + 1) := by
    field_simp at hequ
    linarith
  obtain ⟨-, -, hint⟩ := exceptional_pair_solution r (z v) (z u) hA0 hr h1 h2
  -- the positive integral equals beta + U
  have hsplit : ∑ i, (1 / r) * z i = 1 / r * (z v + z u) - U := by
    have hterm : ∀ i, (1 / r) * z i =
        (if i ∈ S then 1 / r * z i else 0) - 1 / r * (if z i < 0 then -z i else 0) := by
      intro i
      by_cases hi : i ∈ S
      · have : ¬ z i < 0 := not_lt.mpr (hSpos i hi).le
        rw [ite_eq_left hi, ite_eq_right this]
        ring
      · have hzi : z i < 0 := lt_of_le_of_ne (not_lt.mp fun h => hi (hposS i h)) (hnz i)
        rw [ite_eq_right hi, ite_eq_left hzi]
        ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hSeq, Finset.sum_pair hvu]
    ring
  refine ⟨hrQs, hA0, ?_, ?_⟩
  · rw [hfilt, Finset.sum_const, nsmul_eq_mul, hSeq, Finset.card_pair hvu]
    push_cast
    ring
  · rw [← hint]
    have : (z v + z u) / r = 1 / r * (z v + z u) := by ring
    linarith

/-- **§9.7, a singleton second side** at a positive-sum maximizer: if the negative pattern has one
active vertex `t` (a loop), its solution value is `g_t = 1/(1 - h)`, so `h < 1`, that is `1 < r`,
and `U - T_Q = h^2/(1 - h)` with `h = 1/r`. -/
lemma maximizer_singleton_second_mass {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card = 1 →
      1 < r ∧ U - TQ = (1 / r) ^ 2 / (1 - 1 / r) := by
  intro r z H TQ U T hT hcard
  have hn0 : 0 < n := by omega
  have hneg := positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨hz0, -, hnz0, hq10⟩ := hneg
  have hz : ∀ i, kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz0
  have hnz : ∀ i, z i ≠ 0 := hnz0
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  set g : Fin n → ℝ := fun i => if z i < 0 then -z i else 0 with hgdef
  set SQ := Finset.univ.filter (fun i => z i < 0) with hSQ
  have hgeq : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) H g i = g i - 1 := by
    intro i hi
    have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        -kernelAction (fun _ => 1 / r) H g i := by
      simp only [kernelAction, g, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j < 0
      · simp only [hj, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · simp [← h0]
        · simp only [hcut i j (mul_neg_of_neg_of_pos hzi hpos), hj, ite_false]
          ring
    have hzi1 : kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz i
    simp only [g, hzi, ite_true]
    linarith
  have hH := endpointDeficit_isHermitian a A hA
  have hNh := negativeMask_isHermitian z H hH
  have hcolN : ∀ i j, negativeMask z H i j * g j = H i j * g j := by
    intro i j
    by_cases hj : z j < 0
    · by_cases hi : z i < 0
      · simp [negativeMask, hi, hj]
      · simp only [negativeMask, hi, false_and, ite_false, zero_mul]
        have hzi : 0 < z i := lt_of_le_of_ne (not_lt.mp hi) (hnz i).symm
        rw [hcut i j (mul_neg_of_pos_of_neg hzi hj)]
        ring
    · simp [hgdef, hj]
  have hgeqN : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) (negativeMask z H) g i = g i - 1 := by
    intro i hi
    rw [← hgeq i hi]
    simp only [kernelAction]
    exact Finset.sum_congr rfl fun j _ => by rw [hcolN i j]
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hsymmN : ∀ i j, negativeMask z H i j = negativeMask z H j i := by
    intro i j
    simpa using (hNh.apply i j).symm
  have hTout : ∀ i ∉ T, ∀ j, negativeMask z H i j = 0 := by
    intro i hi j
    rcases hbinN i j with h | h
    · exact h
    · exact absurd ((hT i).mpr ⟨j, h⟩) hi
  have hTneg : ∀ i ∈ T, z i < 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    by_contra hzi
    simp [negativeMask, hzi] at hj
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  have htT : t ∈ ({t} : Finset (Fin n)) := Finset.mem_singleton_self t
  have hCtt : negativeMask z H t t = 1 := by
    obtain ⟨j, hj⟩ := (hT t).mp htT
    have hjT : j ∈ ({t} : Finset (Fin n)) := (hT j).mpr ⟨t, by rw [hsymmN]; exact hj⟩
    rw [Finset.mem_singleton.mp hjT] at hj
    exact hj
  have hzt : z t < 0 := hTneg t htT
  have hKt : kernelAction (fun _ => 1 / r) (negativeMask z H) g t = 1 / r * g t := by
    simp only [kernelAction]
    rw [Finset.sum_eq_single t]
    · rw [hCtt]
      ring
    · intro j _ hjt
      have : negativeMask z H t j = 0 := by
        rcases hbinN t j with h | h
        · exact h
        · have hjT : j ∈ ({t} : Finset (Fin n)) := (hT j).mpr ⟨t, by rw [hsymmN]; exact h⟩
          exact absurd (Finset.mem_singleton.mp hjT) hjt
      rw [this]
      ring
    · intro h
      exact absurd (Finset.mem_univ t) h
  have heqt := hgeqN t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt⟩)
  rw [hKt] at heqt
  have hgt : g t = -z t := by simp [g, hzt]
  have hgt0 : 0 < g t := by rw [hgt]; linarith
  have hh1 : 1 / r < 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  have hr1 : 1 < r := by
    rw [div_lt_one hr] at hh1
    exact hh1
  refine ⟨hr1, ?_⟩
  have hother : ∀ i, z i < 0 → i ≠ t → g i = 1 := by
    intro i hzi hit
    have hiT : i ∉ ({t} : Finset (Fin n)) := fun h => hit (Finset.mem_singleton.mp h)
    have hrow : kernelAction (fun _ => 1 / r) (negativeMask z H) g i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hTout i hiT j]; ring
    have h1 := hgeqN i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩)
    rw [hrow] at h1
    linarith
  have h2 : U - TQ = ∑ i, (1 / r * g i - (if z i < 0 then 1 / r else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  rw [h2, Finset.sum_eq_single t]
  · rw [ite_eq_left hzt]
    have hne : (1 : ℝ) - 1 / r ≠ 0 := by linarith
    have hmul : g t * (1 - 1 / r) = 1 := by
      rw [mul_sub, mul_one, mul_comm (g t) (1 / r), heqt]
      ring
    have hgv : g t = 1 / (1 - 1 / r) := eq_div_of_mul_eq hne hmul
    rw [hgv]
    field_simp
    ring
  · intro i _ hit
    by_cases hzi : z i < 0
    · rw [hother i hzi hit, ite_eq_left hzi]
      ring
    · rw [ite_eq_right hzi]
      simp [g, hzi]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **§6.1, `eta < beta/(N - beta)`** at a positive-sum maximizer, as `eta (N - beta) < beta`;
in vertex units `e = eta/r` this is `e (n - beta r) < beta`, that is `e/(1 + e r) < beta/n`. -/
lemma positive_maximizer_eta_beta {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) (p : ExtremePair A hA) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    0 < eta ∧ eta * (n * (1 / r) - (1 - a)) < 1 - a := by
  intro r eta
  obtain ⟨r', L, N, hr', -, hN2, hL, hs, hS, hN, -, hlt, -, -, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have hb : 1 - a ≠ 0 := by linarith [ha.2]
  have hr'0 : r' ≠ 0 := hr'.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have hrr : r = r' := by
    simp only [r]
    rw [← hs]
    field_simp
  have heta : eta = 1 / L := by
    simp only [eta]
    rw [← hs, ← hS]
    field_simp
  have hNN : (n : ℝ) * (1 / r) = N := by
    rw [hrr, ← hN]
    field_simp
  rw [heta, hNN]
  have hNb : 0 < N - (1 - a) := by linarith [ha.1]
  refine ⟨by positivity, ?_⟩
  have := mul_lt_mul_of_pos_right hlt hNb
  rwa [div_mul_cancel₀ _ hNb.ne'] at this

/-- §9.7, scalar form: the exceptional pair's pressure in vertex units. With `T_P = 2/r`
(`n = 2 + r T_Q`), the pair's integral `(2r+1)/(1+r-r^2) = beta + U`, the singleton's
`U - T_Q = h^2/(1-h)` and the replacement root `q^2/(q-1) = 2/r + (2r+1)/(1+r-r^2)` with
`1 < q ≤ 2`: (D9.6), the root equation for `P = q r`, and `P` below the vertex. -/
lemma singleton_pressure_vertex (n r q a TQ U : ℝ) (hr1 : 1 < r) (hA0 : 0 < 1 + r - r ^ 2)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hn : n = 2 + r * TQ)
    (hU : (2 * r + 1) / (1 + r - r ^ 2) = (1 - a) + U)
    (hG : U - TQ = (1 / r) ^ 2 / (1 - 1 / r))
    (hX : q ^ 2 / (q - 1) = 2 / r + (2 * r + 1) / (1 + r - r ^ 2)) :
    n + (1 - a) * r + 1 / (r - 1) = (2 + 3 * r) / (1 + r - r ^ 2) ∧
      (q * r) ^ 2 * (1 + r - r ^ 2) = (2 + 3 * r) * (q * r - r) ∧
      q * r ≤ (2 + 3 * r) / (2 * (1 + r - r ^ 2)) := by
  have hr : 0 < r := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  have hr10 : r - 1 ≠ 0 := by linarith
  have hA0' : 1 + r - r ^ 2 ≠ 0 := hA0.ne'
  have hh10 : 1 - 1 / r ≠ 0 := by
    have : 1 / r < 1 := by rw [div_lt_one hr]; exact hr1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have eU : U = (2 * r + 1) / (1 + r - r ^ 2) - (1 - a) := by linarith [hU]
    have eTQ : TQ = U - (1 / r) ^ 2 / (1 - 1 / r) := by linarith [hG]
    rw [hn, eTQ, eU]
    field_simp
    ring
  · have hq10 : q - 1 ≠ 0 := by linarith
    have hq2' : q ^ 2 = (2 / r + (2 * r + 1) / (1 + r - r ^ 2)) * (q - 1) :=
      (div_eq_iff hq10).mp hX
    have e : (q * r) ^ 2 * (1 + r - r ^ 2) = r ^ 2 * (1 + r - r ^ 2) * q ^ 2 := by ring
    rw [e, hq2']
    field_simp
    ring
  · have hX4 : 4 ≤ q ^ 2 / (q - 1) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (q - 2)]
    have hrX : r * (2 / r + (2 * r + 1) / (1 + r - r ^ 2)) = (2 + 3 * r) / (1 + r - r ^ 2) := by
      field_simp
      ring
    have hqX : q ≤ (2 / r + (2 * r + 1) / (1 + r - r ^ 2)) / 2 := by
      rw [← hX]
      linarith
    calc q * r ≤ (2 / r + (2 * r + 1) / (1 + r - r ^ 2)) / 2 * r :=
          mul_le_mul_of_nonneg_right hqX hr.le
      _ = r * (2 / r + (2 * r + 1) / (1 + r - r ^ 2)) / 2 := by ring
      _ = (2 + 3 * r) / (1 + r - r ^ 2) / 2 := by rw [hrX]
      _ = (2 + 3 * r) / (2 * (1 + r - r ^ 2)) := by rw [div_div, mul_comm (1 + r - r ^ 2) 2]

/-- §9.8, scalar form: the middle magnitude in vertex units. With `b = h = 1/r`, the two-clique
secular equation in mass units gives `n = P + 1 + (1+a) mu + mu^2/(P-mu) + mu^2/(1-mu)` for
`P = q r`, `mu = m0 r`, and the weight `w = (1-mu)/(P+1-2mu)` has `0 < w ≤ 1`,
`1/w = 2 + (P-1)/(1-mu)`. -/
lemma singleton_middle_vertex (n r q m0 a N : ℝ) (hr1 : 1 < r) (hnN : n = r * N)
    (hm00 : 0 ≤ m0) (hm0b : m0 < 1 / r) (hq1 : 1 < q)
    (hN : N = q + 1 / r + (1 + a) * m0 + m0 ^ 2 / (q - m0) + m0 ^ 2 / (1 / r - m0)) :
    0 ≤ m0 * r ∧ m0 * r < 1 ∧
      n = q * r + 1 + (1 + a) * (m0 * r) + (m0 * r) ^ 2 / (q * r - m0 * r) +
        (m0 * r) ^ 2 / (1 - m0 * r) ∧
      0 < (1 - m0 * r) / (q * r + 1 - 2 * (m0 * r)) ∧
      (1 - m0 * r) / (q * r + 1 - 2 * (m0 * r)) ≤ 1 ∧
      1 / ((1 - m0 * r) / (q * r + 1 - 2 * (m0 * r))) = 2 + (q * r - 1) / (1 - m0 * r) := by
  have hr : 0 < r := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  have hmu1 : m0 * r < 1 := by rwa [lt_div_iff₀ hr] at hm0b
  have hmu0 : 0 ≤ m0 * r := mul_nonneg hm00 hr.le
  have hh1 : 1 / r < 1 := by rw [div_lt_one hr]; exact hr1
  have hqm : q - m0 ≠ 0 := by linarith
  have hbm : 1 / r - m0 ≠ 0 := by linarith
  have hP1 : 1 < q * r := one_lt_mul hq1.le hr1
  have hden : 0 < q * r + 1 - 2 * (m0 * r) := by linarith
  have hmu10 : 1 - m0 * r ≠ 0 := by linarith
  refine ⟨hmu0, hmu1, ?_, div_pos (by linarith) hden, ?_, ?_⟩
  · have k1 : (m0 * r) ^ 2 / (q * r - m0 * r) = r * (m0 ^ 2 / (q - m0)) := by
      rw [show q * r - m0 * r = (q - m0) * r by ring]
      field_simp
    have k2 : (m0 * r) ^ 2 / (1 - m0 * r) = r * (m0 ^ 2 / (1 / r - m0)) := by
      rw [show (1 : ℝ) - m0 * r = (1 / r - m0) * r by field_simp]
      field_simp
    rw [k1, k2, hnN, hN]
    field_simp
  · rw [div_le_one hden]
    linarith
  · rw [one_div_div, show q * r + 1 - 2 * (m0 * r) = 2 * (1 - m0 * r) + (q * r - 1) by ring,
      add_div, mul_div_assoc, div_self hmu10, mul_one]

/-- §9.8, scalar form: (D2.1) and (D6.1) with the singleton square. With `b = h = 1/r` a grid
point, `(b - N/c)^2 ≥ (h d)^2`; keeping that square and dropping the first gives, in vertex units,
`2K + beta (P-mu)(1-mu) ≤ c (1-w) d^2` with `K = (1+eta) r^2 kappa`. -/
lemma singleton_D21_vertex (q b m0 r a eta kap d N : ℝ) (hr : 0 < r) (hbh : b = 1 / r)
    (hm0b : m0 < b) (hbq : b ≤ q) (ha : 0 < a ∧ a < 1)
    (hD21 : (3 + a) * ((q - m0) / (q + b - 2 * m0) * (q - N / (3 + a)) ^ 2 +
        (b - m0) / (q + b - 2 * m0) * (b - N / (3 + a)) ^ 2) + (1 - a) * (q - m0) * (b - m0) +
        2 * (1 + eta) * kap ≤ (3 + a) * ((1 / r) * d) ^ 2)
    (hsqb : ((1 / r) * d) ^ 2 ≤ (b - N / (3 + a)) ^ 2) :
    2 * ((1 + eta) * (r ^ 2 * kap)) + (1 - a) * ((q * r - m0 * r) * (1 - m0 * r)) ≤
      (4 - (1 - a)) * (1 - (1 - m0 * r) / (q * r + 1 - 2 * (m0 * r))) * d ^ 2 := by
  have hr0 : r ≠ 0 := hr.ne'
  have hqbm : 0 < q + b - 2 * m0 := by linarith
  set wm := (b - m0) / (q + b - 2 * m0) with hwm
  have hw1m : 0 ≤ (q - m0) / (q + b - 2 * m0) := div_nonneg (by linarith) hqbm.le
  have hwm0 : 0 ≤ wm := div_nonneg (by linarith) hqbm.le
  have hmass : (1 - a) * (q - m0) * (b - m0) + 2 * (1 + eta) * kap ≤
      (3 + a) * (1 - wm) * ((1 / r) * d) ^ 2 := by
    have h1 : 0 ≤ (3 + a) * ((q - m0) / (q + b - 2 * m0) * (q - N / (3 + a)) ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hw1m (sq_nonneg _))
    have h2 : (3 + a) * (wm * ((1 / r) * d) ^ 2) ≤ (3 + a) * (wm * (b - N / (3 + a)) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqb hwm0) (by linarith)
    nlinarith [hD21, h1, h2]
  have hwmw : wm = (1 - m0 * r) / (q * r + 1 - 2 * (m0 * r)) := by
    rw [hwm, hbh]
    rw [show (1 : ℝ) / r - m0 = (1 - m0 * r) / r by field_simp,
      show q + 1 / r - 2 * m0 = (q * r + 1 - 2 * (m0 * r)) / r by field_simp]
    rw [div_div_div_cancel_right₀ hr0]
  have e1 : (q * r - m0 * r) * (1 - m0 * r) = r ^ 2 * ((q - m0) * (b - m0)) := by
    rw [hbh]
    field_simp
  have e2 : d ^ 2 = r ^ 2 * ((1 / r) * d) ^ 2 := by field_simp
  have := mul_le_mul_of_nonneg_left hmass (sq_nonneg r)
  rw [← hwmw, e1, e2, show (4 : ℝ) - (1 - a) = 3 + a by ring]
  calc 2 * ((1 + eta) * (r ^ 2 * kap)) + (1 - a) * (r ^ 2 * ((q - m0) * (b - m0))) =
      r ^ 2 * ((1 - a) * (q - m0) * (b - m0) + 2 * (1 + eta) * kap) := by ring
    _ ≤ r ^ 2 * ((3 + a) * (1 - wm) * ((1 / r) * d) ^ 2) := this
    _ = (3 + a) * (1 - wm) * (r ^ 2 * ((1 / r) * d) ^ 2) := by ring

/-- §9.7, scalar form: the exceptional pair's saving. The two-clique saving with `|S| = 2`,
`R = 2 - phi`, plus the quotient bound at `B = beta/n` (allowed by `eta (N - beta) < beta`), gives
`(1 - 2 beta/n)(3 - P^2) ≤ K` for `P = q r`. -/
lemma singleton_saving_vertex (n r eta a q Qs K : ℝ) (hn : 3 ≤ n) (ha : 0 < a ∧ a < 1)
    (hr1 : 1 < r) (heta : 0 < eta) (hetaB : eta * (n * (1 / r) - (1 - a)) < 1 - a)
    (hq1 : 1 < q) (hqQs : q * r ≤ Qs) (hQs : Qs ^ 2 = Qs + 1)
    (hsave : (1 - (1 - a) * 2 / n) * (2 - Qs) +
      (1 + eta) * (Qs ^ 2 / (1 + eta / r * Qs) - (q * r) ^ 2 / (1 + eta / r * (q * r))) ≤ K) :
    (1 - 2 * (1 - a) / n) * (3 - (q * r) ^ 2) ≤ K := by
  have hr : 0 < r := by linarith
  have hn0 : 0 < n := by linarith
  have hQs2 : Qs < 2 := by nlinarith
  have hrP : r ≤ q * r := by nlinarith
  have hk : eta / r ≤ (1 - a) / n * (1 + eta / r * r) := by
    have e : eta / r * r = eta := by field_simp
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hn0]
    have e2 : eta / r * n = eta * (n * (1 / r)) := by ring
    rw [e2]
    nlinarith [hetaB]
  have hquot := singleton_cost_quotient (eta / r) r (q * r) Qs ((1 - a) / n) (div_pos heta hr)
    hr1 hrP hqQs hQs2 (div_nonneg (by linarith) hn0.le)
    (by rw [div_mul_eq_mul_div, div_le_one hn0]; linarith) hk
  have e1r : 1 + eta / r * r = 1 + eta := by field_simp
  rw [e1r] at hquot
  have h3 : (3 : ℝ) - (q * r) ^ 2 = (2 - Qs) + (Qs ^ 2 - (q * r) ^ 2) := by rw [hQs]; ring
  calc (1 - 2 * (1 - a) / n) * (3 - (q * r) ^ 2) =
      (1 - (1 - a) * 2 / n) * (2 - Qs) + (1 - 2 * ((1 - a) / n)) * (Qs ^ 2 - (q * r) ^ 2) := by
        rw [h3]; ring
    _ ≤ (1 - (1 - a) * 2 / n) * (2 - Qs) +
        (1 + eta) * (Qs ^ 2 / (1 + eta / r * Qs) - (q * r) ^ 2 / (1 + eta / r * (q * r))) := by
        linarith [hquot]
    _ ≤ K := hsave

/-- **§§9.7–9.8 at a positive-sum maximizer: the exceptional pair with a singleton second side is
excluded.** Every input of `exceptional_singleton_case_excluded` is supplied at the maximizer, in
vertex units `P = q r`, `mu = m0 r`, `K = (1 + eta) r^2 kappa`, `b = h = 1/r`. -/
lemma maximizer_exceptional_singleton_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
        ∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = if i = u ∧ j = u then 0 else 1) →
      Qs ^ 2 = Qs + 1 → ∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2 = 2 - Qs →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) →
      ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1) → T.card = 1 →
      False := by
  intro r eta z TQ U H gH KQ Qs S hS hpair hQs hR hKb T hT hT1
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨u, hu, v, hv, hvu, hSeq, hpat⟩ := hpair
  have hS2 : S.card = 2 := by rw [hSeq]; exact Finset.card_pair hvu
  -- the replacement masses
  obtain ⟨hsumT, -, q, b, hq1, hq2, hqT, hqP, hqeq, hb0, hb1, hbT, hbeq, hbot⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  set TP := ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r with hTPdef
  set N := (n : ℝ) * (1 / r) with hNdef
  have hsumT' : TP + TQ = N := hsumT
  have hvec : (![Real.sqrt q, Real.sqrt b, Real.sqrt (TP + TQ - q - b)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![q, b, N - q - b] i) := by
    funext i
    fin_cases i <;> simp [hsumT']
  rw [hvec] at hbot
  -- the top root of the pair
  have hH := endpointDeficit_isHermitian a A hA
  have hPh := positiveMask_isHermitian z H hH
  have hD0 : ∀ i j, 0 ≤ H i j := fun i j => div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
  have hPnn : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    simp only [positiveMask]
    split_ifs
    · exact hD0 i j
    · exact le_rfl
  have hQs0 : 0 ≤ Qs := by
    obtain ⟨x, hx0, hxx, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hPh hPnn
    exact eigen_nonneg_of_nonneg _ hPnn x hx0 hxx Qs heig
  have hQs1 : 1 < Qs := by nlinarith
  have hQs2 : Qs < 2 := by nlinarith
  have hwP := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hPh hPnn
  have hqQs : q * r ≤ Qs := by
    have h0 : q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
        hPh).eigenvalues) := hqP
    rw [hwP] at h0
    have := mul_le_mul_of_nonneg_right h0 hr.le
    rwa [show 1 / r * Qs * r = Qs by field_simp] at this
  -- the pair's pressure and the singleton
  obtain ⟨-, hA0, hTP, hint⟩ := maximizer_exceptional_pair_pressure hn2 a ha A hA hbox hmax p hx
    hbottom hY S hS ⟨u, hu, v, hv, hvu, hSeq, hpat⟩ hQs hQs0
  obtain ⟨hr1, hG⟩ := maximizer_singleton_second_mass hn2 a ha A hA hbox hmax p hx hbottom hY T hT
    hT1
  have hTP' : TP = 2 / r := hTP
  have hint' : (2 * r + 1) / (1 + r - r ^ 2) = (1 - a) + U := hint
  have hG' : U - TQ = (1 / r) ^ 2 / (1 - 1 / r) := hG
  have hh0 : 0 < 1 / r := by positivity
  have hh1 : 1 / r < 1 := by rw [div_lt_one hr]; exact hr1
  have hbeq' : b ^ 2 / (1 - b) = U - TQ := hbeq
  have hbh : b = 1 / r := by
    rcases lt_trichotomy b (1 / r) with h | h | h
    · have := clique_pressure_strict_mono b (1 / r) hb0 h hh1
      rw [hbeq', hG'] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := clique_pressure_strict_mono (1 / r) b hh0.le h hb1
      rw [hbeq', hG'] at this
      exact absurd this (lt_irrefl _)
  have hKb' := hKb b hb0 hb1 hbeq
  obtain ⟨hPphi, hrphi, -⟩ := maximizer_pair_root_bounds hn2 a ha A hA hbox hmax p hbottom q hQs
    hq1 hqP
  -- (D9.1) and (D2.1)+(D6.1)
  have hbq : b ≤ q := by rw [hbh]; linarith
  have hqbN : q + b ≤ N := by linarith [hsumT', hqT, hbT]
  have hbpos : 0 < b := by rw [hbh]; exact hh0
  obtain ⟨hD91m, -, -⟩ := two_clique_D91_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY q b
    (by linarith) hqP hb0 hbq hqbN hKb' hbot
  obtain ⟨m0, hm0eq, hm00, hm0b, -, hD21⟩ := maximizer_replacement_D21_D61 hn2 a ha A hA hbox hmax
    p hx hbottom hY q b (by linarith) hqP hbpos hbq hqbN hKb' hbot
  have hsec0 := twoCliqueMiddle_secular a q b (N - q - b) ⟨by linarith [ha.1], ha.2⟩
    (by linarith) hbpos hbq (by linarith)
  rw [← hm0eq] at hsec0
  have hsave := maximizer_two_clique_saving hn2 a ha A hA hbox hmax p hx hbottom hY q b S hS
    (by linarith) hqP hKb'
  obtain ⟨heta0, hetaB⟩ := positive_maximizer_eta_beta hn2 a ha A hA hbox hmax p
  -- vertex units
  set KP := weightedPair (fun _ => 1 / r) 1
    (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    with hKPdef
  set kap := (KP - cliqueCost eta q) + (KQ - cliqueCost eta b) with hkap
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  have hnN : (n : ℝ) = r * N := by rw [hNdef]; field_simp
  have hP1 : 1 < q * r := one_lt_mul hq1.le hr1
  have hrP : r < q * r := lt_mul_of_one_lt_left hr hq1
  -- (D9.1) in vertex units
  have hD91v : (q * r - n / (4 - (1 - a))) ^ 2 ≤ 1 / 2 := by
    have e : q * r - n / (4 - (1 - a)) = r * (q - N / (3 + a)) := by
      rw [hnN, show (4 : ℝ) - (1 - a) = 3 + a by ring]
      ring
    have h0 : (q - N / (3 + a)) ^ 2 ≤ (1 / r) ^ 2 / 2 := hD91m
    rw [e, mul_pow]
    have := mul_le_mul_of_nonneg_left h0 (sq_nonneg r)
    rwa [show r ^ 2 * ((1 / r) ^ 2 / 2) = 1 / 2 by field_simp] at this
  -- the pressure
  have hn2TQ : (n : ℝ) = 2 + r * TQ := by
    rw [hnN, ← hsumT', hTP']
    field_simp
  have hX : q ^ 2 / (q - 1) = 2 / r + (2 * r + 1) / (1 + r - r ^ 2) := by
    have h0 : q ^ 2 / (q - 1) = (TP + TQ) + (1 - a) + (U - TQ) := hqeq
    rw [h0, hTP']
    linarith [hint']
  obtain ⟨hD96v, hrootv, hvertexv⟩ := singleton_pressure_vertex n r q a TQ U hr1 hA0 hq1 hq2
    hn2TQ hint' hG' hX
  -- the middle magnitude
  rw [hbh] at hsec0
  have hN' : N = q + 1 / r + (1 + a) * m0 + m0 ^ 2 / (q - m0) + m0 ^ 2 / (1 / r - m0) := by
    linarith [hsec0]
  obtain ⟨hmu0, hmu1, hsecv, hw0, hw1, hwv⟩ := singleton_middle_vertex n r q m0 a N hr1 hnN hm00
    (by rw [← hbh]; exact hm0b) hq1 hN'
  -- the saving
  have hsave' : (1 - (1 - a) * S.card / n) * (∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2) +
      (1 + eta) * (Qs ^ 2 / (1 + eta / r * Qs) - (q * r) ^ 2 / (1 + eta / r * (q * r))) ≤
      (1 + eta) * (r ^ 2 * kap) := hsave
  have hcard : ((S.card : ℕ) : ℝ) = 2 := by rw [hS2]; norm_num
  rw [hcard, hR] at hsave'
  have hKv := singleton_saving_vertex n r eta a q Qs _ hnR ha hr1 heta0 hetaB hq1 hqQs hQs
    hsave'
  have hds : d ^ 2 ≤ 1 / 4 := by
    have h1 := integerDistance_le_half ((n : ℝ) / (3 + a))
    have h0 := integerDistance_nonneg ((n : ℝ) / (3 + a))
    calc d ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 / 4 := by norm_num
  -- (D2.1)+(D6.1) with the singleton square
  have hgrid := grid_distance_lower (3 + a) (1 / r) hh0 n 1
  have hsqb : ((1 / r) * d) ^ 2 ≤ (b - N / (3 + a)) ^ 2 := by
    have e : b - N / (3 + a) = ((1 : ℤ) : ℝ) * (1 / r) - (n : ℝ) / (3 + a) * (1 / r) := by
      rw [hbh, hNdef]
      push_cast
      ring
    rw [e, ← sq_abs (((1 : ℤ) : ℝ) * (1 / r) - (n : ℝ) / (3 + a) * (1 / r))]
    exact pow_le_pow_left₀ (mul_nonneg hh0.le (integerDistance_nonneg _)) hgrid 2
  have hDv := singleton_D21_vertex q b m0 r a eta kap d N hr hbh hm0b hbq ha hD21 hsqb
  exact exceptional_singleton_case_excluded n (1 - a) r (q * r) (m0 * r) a
    ((1 - m0 * r) / (q * r + 1 - 2 * (m0 * r))) ((1 + eta) * (r ^ 2 * kap)) d hnR
    ⟨hb, by linarith [ha.1]⟩ hPphi hr1 hrphi hA0 hrP hD91v hD96v hrootv hvertexv ha.1.le
    ⟨hmu0, hmu1⟩ hsecv hw0 hw1 hwv hKv hds hDv

/-- **§9 at a positive-sum maximizer, the two-clique case `K_b ≤ K_Q`**: the spread bound. The
positive active part is a clique (`maximizer_positive_clique_bound`) or the exceptional pair; for
the pair the negative active part has at most one vertex, and both the empty and the singleton
second side are excluded (§§9.7–9.8). -/
lemma maximizer_positive_two_clique_bound {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) →
      spread A hA ^ 2 ≤ maxSpreadSq n a := by
  intro r eta z TQ U H gH KQ S hS hKb
  classical
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  rcases positive_first_component_cases hn a ha A hA hbox hmax p hx hbottom hY S hS hKb with
    hcl | ⟨-, hpair, hQs, hR⟩
  · exact maximizer_positive_clique_bound hn2 a ha A hA hbox hmax p hx hbottom hY S hS hKb hcl
  exfalso
  have hH := endpointDeficit_isHermitian a A hA
  have hPh := positiveMask_isHermitian z H hH
  have hD0 : ∀ i j, 0 ≤ H i j := fun i j => div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
  have hPnn : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    simp only [positiveMask]
    split_ifs
    · exact hD0 i j
    · exact le_rfl
  have hQs0 : 0 ≤ sSup (Set.range hPh.eigenvalues) := by
    obtain ⟨x, hx0, hxx, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hPh hPnn
    exact eigen_nonneg_of_nonneg _ hPnn x hx0 hxx _ heig
  have hends := maximizer_entries_endpoints hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbinN : ∀ i j, negativeMask z H i j = 0 ∨ negativeMask z H i j = 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  set T := Finset.univ.filter (fun i => ∃ j, negativeMask z H i j = 1) with hTdef
  have hT : ∀ i, i ∈ T ↔ ∃ j, negativeMask z H i j = 1 := fun i => by simp [hTdef]
  have hcard := maximizer_exceptional_second_card hn2 a ha A hA hbox hmax p hx hbottom hY hQs
    hQs0 T hT
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · refine maximizer_empty_second_side_excluded hn2 a ha A hA hbox hmax p hx hbottom hY S hS
      hpair hQs hR fun i j => ?_
    rcases hbinN i j with h | h
    · exact h
    · have hiT : i ∈ T := (hT i).mpr ⟨j, h⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hiT
      exact absurd hiT (Finset.notMem_empty i)
  · exact maximizer_exceptional_singleton_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS
      hpair hQs hR hKb T hT h1

/-- **(D2.1) and (D6.1) at a zero-sum maximizer** (§§6.6, 10.1): with `p = b = 1` the two-clique
deficit is written by its middle root `m0`, `0 ≤ m0 < 1`, and with `kappa ≥ 0`
`c (w (1 - N/c)^2 + w (1 - N/c)^2) + beta (1 - m0)^2 + 2(1+eta) kappa ≤ c (h d_*)^2`. -/
lemma zero_sum_D21_D61 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask p.y H)
      (fun j => if 0 < p.y j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (negativeMask p.y H)
      (fun j => if p.y j < 0 then gH j else 1))
    ∃ m0 : ℝ, 0 ≤ m0 ∧ m0 < 1 ∧ 0 ≤ (KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1) ∧
      (3 + a) * ((1 - m0) / (1 + 1 - 2 * m0) * (1 - N / (3 + a)) ^ 2 +
        (1 - m0) / (1 + 1 - 2 * m0) * (1 - N / (3 + a)) ^ 2) + (1 - a) * (1 - m0) * (1 - m0) +
        2 * (1 + eta) * ((KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1)) ≤
      (3 + a) * ((1 / r) * integerDistance ((n : ℝ) / (3 + a))) ^ 2 := by
  intro r eta N H gH KP KQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨hk0, hD⟩ := zero_sum_D61_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨hP1, hQ1, hPQ, hbot⟩ := zero_sum_maximizer_replacement a ha.2 A hA hbox hmax p hx
    hbottom hY
  have hR : 0 ≤ N - 2 := by
    have h1 : (1 : ℝ) + 1 ≤ (n : ℝ) * (1 / (-sInf (Set.range hA.eigenvalues) / (1 - a))) := by
      linarith
    change 0 ≤ (n : ℝ) * (1 / (-sInf (Set.range hA.eigenvalues) / (1 - a))) - 2
    linarith
  have hvec : (![1, 1, Real.sqrt (n * (1 / r) - 2)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![(1 : ℝ), 1, N - 2] i) := by
    funext i
    fin_cases i <;> simp [N]
  rw [hvec] at hbot
  set Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![(1 : ℝ), 1, 0])
    (isHermitian_diagonal_of_self_adjoint ![(1 : ℝ), 1, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (1 - a) (fun i => Real.sqrt (![(1 : ℝ), 1, N - 2] i))).neg.eigenvalues) with hLhat
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  set kappa := (KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1) with hkappa
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
      2 * (1 + eta) * kappa ≤ (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hk0' : 0 ≤ kappa := hk0
  have ha' : -1 < a ∧ a < 1 := ⟨by linarith [ha.1], ha.2⟩
  have hspread := twoCliqueCompression_spread_of_bottom a 1 1 (N - 2) ha.2 zero_le_one
    zero_le_one hbot
  have hdef := twoCliqueCompression_deficit a 1 1 (N - 2) ha' zero_le_one zero_le_one hR
  obtain ⟨hm0, hmb⟩ := twoCliqueMiddle_bounds a 1 1 (N - 2) ha' one_pos one_pos le_rfl hR
  have hsec := twoCliqueMiddle_secular a 1 1 (N - 2) ha' one_pos one_pos le_rfl hR
  set m0 := twoCliqueMiddle a 1 1 (N - 2) with hm0def
  have hN' : 1 + 1 + (N - 2) = 1 + 1 + (2 - (1 - a)) * m0 + m0 ^ 2 / (1 - m0) +
      m0 ^ 2 / (1 - m0) := by linear_combination hsec
  have hid := two_cliques_deficit (1 - a) ⟨hb, by linarith [ha.1]⟩ (1 + 1 + (N - 2)) 1 1 m0
    (by linarith) hmb hN'
  rw [hid] at hdef
  have hNsum : 1 + 1 + (N - 2) = N := by ring
  have h4 : (4 : ℝ) - (1 - a) = 3 + a := by ring
  rw [hNsum, hspread, h4] at hdef
  have hsq : ((1 - a) * (Lhat + 1)) ^ 2 = (1 - a) ^ 2 * (Lhat + 1) ^ 2 := by ring
  rw [hsq] at hdef
  refine ⟨m0, hm0, hmb, hk0', ?_⟩
  linarith

/-- §10.1 at a zero-sum maximizer: if the positive active part `S` is a clique, `y` is constant on
`S` by the fixed-point equation `K y = y`, so `|S| = r`: the unit mass is a grid point. -/
lemma zero_sum_clique_card {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = 1) → (S.card : ℝ) = r := by
  intro r H S hS hcl
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hfix : ∀ i, kernelAction (fun _ => 1 / r) H p.y i = p.y i :=
    zero_sum_kernel_fixed a ha.2 A hA p hbottom hY
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hHs : ∀ i j, H i j = H j i := fun i j => by
    simpa using ((endpointDeficit_isHermitian a A hA).apply i j).symm
  have hSpos : ∀ i ∈ S, 0 < p.y i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    by_contra hneg'
    simp [positiveMask, hneg'] at hj
  -- on `S`, `y i = Σ_{j ∈ S} y j / r`
  set B := ∑ j ∈ S, 1 / r * p.y j with hBdef
  have hrowS : ∀ i ∈ S, p.y i = B := by
    intro i hi
    have hterm : ∀ j, 1 / r * (H i j * p.y j) = if j ∈ S then 1 / r * p.y j else 0 := by
      intro j
      by_cases hj : j ∈ S
      · have h1 := hcl i hi j hj
        have hPH : positiveMask p.y H i j = H i j := by
          simp [positiveMask, hSpos i hi, hSpos j hj]
        rw [ite_eq_left hj, ← hPH, h1]
        ring
      · rw [ite_eq_right hj]
        rcases lt_trichotomy (p.y j) 0 with hyj | hyj | hyj
        · rw [hcut i j (mul_neg_of_pos_of_neg (hSpos i hi) hyj)]
          ring
        · rw [hyj]
          ring
        · rcases hbinH i j with h | h
          · rw [h]
            ring
          · exfalso
            apply hj
            refine (hS j).mpr ⟨i, ?_⟩
            simp [positiveMask, hyj, hSpos i hi, hHs j i, h]
    have hK : kernelAction (fun _ => 1 / r) H p.y i = B := by
      simp only [kernelAction]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← hK, hfix i]
  -- `S` is nonempty
  obtain ⟨⟨i0, hi0⟩, -⟩ := orthogonal_both_signs p.x p.y hx p.perpendicular
    (fun h => by have := p.y_unit; rw [h, dotProduct_zero] at this; exact zero_ne_one this)
  have hi0S : i0 ∈ S := by
    by_contra hiS
    have hrow : ∀ j, 1 / r * (H i0 j * p.y j) ≤ 0 := by
      intro j
      rcases lt_trichotomy (p.y j) 0 with hyj | hyj | hyj
      · rw [hcut i0 j (mul_neg_of_pos_of_neg hi0 hyj)]
        simp
      · rw [hyj]
        simp
      · rcases hbinH i0 j with h | h
        · rw [h]
          simp
        · exfalso
          apply hiS
          refine (hS i0).mpr ⟨j, ?_⟩
          simp [positiveMask, hyj, hi0, h]
    have hK : kernelAction (fun _ => 1 / r) H p.y i0 ≤ 0 := Finset.sum_nonpos fun j _ => hrow j
    rw [hfix i0] at hK
    linarith
  have hB0 : 0 < B := by rw [← hrowS i0 hi0S]; exact hi0
  have hBsum : ∑ j ∈ S, 1 / r * p.y j = ∑ j ∈ S, 1 / r * B :=
    Finset.sum_congr rfl fun j hj => by rw [hrowS j hj]
  rw [Finset.sum_const, nsmul_eq_mul] at hBsum
  have h0 : B = (S.card : ℝ) * (1 / r * B) := hBsum
  have h1 : B * ((S.card : ℝ) - r) = 0 := by
    have e : (S.card : ℝ) * (1 / r * B) = (S.card : ℝ) * B / r := by ring
    rw [e, eq_div_iff hr.ne'] at h0
    linear_combination -h0
  rcases mul_eq_zero.mp h1 with h | h
  · linarith
  · linarith

/-- §10.1, scalar form of the zero-sum grid contradiction: equal weights `1/2`, a grid square
`X ≥ Y`, `beta (1 - m0)^2 > 0` and a nonnegative saving cannot satisfy (D2.1)+(D6.1). -/
lemma zero_sum_grid_contradiction (c beta e kap m0 X Y : ℝ) (hc : 0 < c) (hb : 0 < beta)
    (he : 0 ≤ 1 + e) (hk : 0 ≤ kap) (hm : m0 < 1) (hXY : Y ≤ X)
    (hD : c * (1 / 2 * X + 1 / 2 * X) + beta * (1 - m0) * (1 - m0) + 2 * (1 + e) * kap ≤
      c * Y) : False := by
  have h1 : 0 < beta * (1 - m0) * (1 - m0) := by
    have : 0 < 1 - m0 := by linarith
    positivity
  have h2 : 0 ≤ 2 * (1 + e) * kap := by positivity
  have h3 : c * Y ≤ c * X := mul_le_mul_of_nonneg_left hXY hc.le
  nlinarith

/-- **§10.1, zero sum, clique first component: excluded.** With `|S| = r` the unit mass is a grid
point, so `(1 - N/c)^2 ≥ (h d_*)^2`, and (D2.1)+(D6.1) leave `beta (1 - m0)^2 ≤ 0`. -/
lemma zero_sum_positive_clique_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = 1) → False := by
  intro H S hS hcl
  have hb : 0 < 1 - a := by linarith [ha.2]
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a) with hrdef
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hcard : (S.card : ℝ) = r :=
    zero_sum_clique_card hn a ha A hA hbox hmax p hx hbottom hY S hS hcl
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  obtain ⟨m0, hm0, hm1, hk0, hD⟩ := zero_sum_D21_D61 hn a ha A hA hbox hmax p hx hbottom hY
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  set N := (n : ℝ) * (1 / r) with hN
  have hw : (1 - m0) / (1 + 1 - 2 * m0) = 1 / 2 := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [hw] at hD
  have hsq : ((1 / r) * d) ^ 2 ≤ (1 - N / (3 + a)) ^ 2 := by
    have e : 1 - N / (3 + a) = 1 / r * ((S.card : ℕ) - (n : ℝ) / (3 + a)) := by
      rw [hN, hcard]
      field_simp
    rw [e, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (integerDistance_sq_le _ _) (sq_nonneg _)
  exact zero_sum_grid_contradiction (3 + a) (1 - a) _ _ m0 _ _ (by linarith) hb
    (by linarith) hk0 hm1 hsq hD

/-- **§10.1, zero sum, clique negative side: excluded**, by the clique case for `-y`. -/
lemma zero_sum_negative_clique_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    ∀ T : Finset (Fin n), (∀ i, i ∈ T ↔ ∃ j, negativeMask p.y H i j = 1) →
      (∀ i ∈ T, ∀ j ∈ T, negativeMask p.y H i j = 1) → False := by
  intro H T hT hcl
  have hY' : ∑ j, p.negY.y j = 0 := by
    change ∑ j, -p.y j = 0
    rw [Finset.sum_neg_distrib, hY, neg_zero]
  have hmask : negativeMask p.y H = positiveMask p.negY.y H :=
    negativeMask_eq_positiveMask_neg p.y H
  rw [hmask] at hT hcl
  exact zero_sum_positive_clique_excluded hn a ha A hA hbox hmax p.negY hx hbottom hY' T hT hcl

/-- **(D9.2) at a zero-sum maximizer**, the port of `maximizer_resolvent_floor`: with `S` the
active vertices of `positiveMask y H`, `1 - beta |S|/n ≤ (1 + eta) g_i` for `g = g_H` on the
positive side and `1` elsewhere. Zero coordinates are isolated, and the negative root is one. -/
lemma zero_sum_resolvent_floor {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      ∀ i, 1 - (1 - a) * S.card / n ≤ (1 + eta) * (if 0 < p.y i then gH i else 1) := by
  intro eta H gH S hS
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a) with hrdef
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L, N', hr', -, hN2, hL, hs, hS', hN', hlow, -, -, hNL, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have hrr : r = r' := by
    have : r = -sInf (Set.range hA.eigenvalues) / (1 - a) := rfl
    rw [this, ← hs]
    field_simp
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS']
    exact mul_pos (mul_pos hb hr') hL
  have hetaL : eta = 1 / L := by
    have : eta = -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) := rfl
    rw [this, ← hs, ← hS']
    field_simp
  have heta : 0 < eta := by rw [hetaL]; positivity
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hzero : ∀ i j, p.y i = 0 ∨ p.y j = 0 → H i j = 0 := fun i j h =>
    maximizer_zero_coordinate_isolated a ha.2 A hA hbox hmax p hx i j h
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbin : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hH := endpointDeficit_isHermitian a A hA
  have hsymmH : ∀ i j, H i j = H j i := fun i j => (hermitian_entry_symm hH i j).symm
  have hgHpos : ∀ j, 0 < gH j := fun j => mul_pos (div_pos htop hX) (hx j)
  have hSpos : ∀ i ∈ S, 0 < p.y i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    simp only [positiveMask] at hj
    split_ifs at hj with hc'
    · exact hc'.1
    · norm_num at hj
  -- a positive vertex outside `S` has no deficit edge at all
  have hnoedge : ∀ i, 0 < p.y i → i ∉ S → ∀ j, H i j = 0 := by
    intro i hi hiS j
    rcases lt_trichotomy (p.y j) 0 with hj | hj0 | hj
    · exact hcut i j (mul_neg_of_pos_of_neg hi hj)
    · exact hzero i j (Or.inr hj0)
    · rcases hbin i j with h | h
      · exact h
      · exact absurd ((hS i).mpr ⟨j, by simp only [positiveMask, hi, hj, and_self, ite_true, h]⟩)
          hiS
  have hiso : ∀ i, 0 < p.y i → i ∉ S → gH i = 1 := by
    intro i hi hiS
    have h := hglob i
    have hk : kernelAction (fun _ => 1 / r) H gH i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hnoedge i hi hiS j]; ring
    rw [hk, mul_zero, add_zero] at h
    exact h
  have hiso0 : ∀ i, p.y i = 0 → gH i = 1 := by
    intro i hi
    have h := hglob i
    have hk : kernelAction (fun _ => 1 / r) H gH i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hzero i j (Or.inl hi)]; ring
    rw [hk, mul_zero, add_zero] at h
    exact h
  have hcardle : (S.card : ℝ) ≤ n := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hTle : 1 - (1 - a) * S.card / n ≤ 1 := by
    have : 0 ≤ (1 - a) * S.card / n := by positivity
    linarith
  intro i
  by_cases hiS : i ∈ S
  · have hi := hSpos i hiS
    rw [ite_eq_left hi]
    -- the exterior mass `∑_{j ∉ S} g_H j ≥ (n - |S|)/(1 + eta)`
    set K := weightedArray (fun _ => 1 / r) (negativeMask p.y H) with hKdef
    have hK : K.IsHermitian := weightedArray_isHermitian _ _ (negativeMask_isHermitian p.y H hH)
    have hroot := (zero_sum_maximizer_roots hn0 a ha.2 A hA hbox hmax p hx hbottom hY).2
    have hentries : ∀ i j, 0 ≤ negativeMask p.y H i j ∧ negativeMask p.y H i j ≤ 1 := by
      intro i j
      simp only [negativeMask]
      split_ifs
      · rcases hbin i j with h | h <;> rw [h] <;> norm_num
      · norm_num
    have hlowK := weighted_kernel_spectral_lower_half (fun _ => 1 / r) (fun _ => by positivity)
      (negativeMask p.y H) (negativeMask_isHermitian p.y H hH) hentries
    have hspec : ∀ k, orderedValue hK k ≤ 1 := fun k => by
      have h1 : hK.eigenvalues (orderedIndex n k) ≤ sSup (Set.range hK.eigenvalues) :=
        le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self _)
      exact le_trans h1 hroot.le
    have hNr : (∑ _j : Fin n, 1 / r) = N' := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrr, ← hN']
      field_simp
    have hposK : ∀ k, 0 < 1 + eta * orderedValue hK k := by
      intro k
      have h1 := hlowK (orderedIndex n k)
      rw [hNr] at h1
      have h2 : -N' / 2 ≤ orderedValue hK k := h1
      have h3 : eta * N' < 2 := by
        rw [hetaL, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hL]
        linarith
      nlinarith
    set gQ : Fin n → ℝ := fun j => if p.y j < 0 then gH j else 1 with hgQ
    have hgQeq : gQ + eta • (K *ᵥ gQ) = 1 := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      rw [hKdef, weightedArray_const_mulVec (1 / r) (by positivity)]
      by_cases hk : p.y k < 0
      · rw [negativeMask_kernel_restrict_of_isolated (fun _ => 1 / r) p.y H gH hcut hzero k hk]
        simp only [hgQ, hk, ite_true]
        exact hglob k
      · have h0 : kernelAction (fun _ => 1 / r) (negativeMask p.y H) gQ k = 0 := by
          simp only [kernelAction, negativeMask, hk, false_and, ite_false, zero_mul, mul_zero,
            Finset.sum_const_zero]
        rw [h0]
        simp only [hgQ, hk, ite_false]
        ring
    have hsuppK : ∀ k l, K k l ≠ 0 → k ∈ Sᶜ ∧ l ∈ Sᶜ := by
      intro k l hkl
      rw [hKdef, weightedArray_const (1 / r) (by positivity)] at hkl
      simp only [Matrix.smul_apply, smul_eq_mul, negativeMask] at hkl
      split_ifs at hkl with hc'
      · refine ⟨Finset.mem_compl.mpr fun h => ?_, Finset.mem_compl.mpr fun h => ?_⟩
        · linarith [hSpos k h, hc'.1]
        · linarith [hSpos l h, hc'.2]
      · simp at hkl
    have hext := masked_resolvent_sum_lower K hK eta heta.le hspec hposK Sᶜ hsuppK gQ hgQeq
    have hQH : ∑ j ∈ Sᶜ, gQ j = ∑ j ∈ Sᶜ, gH j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hj0 : p.y j < 0
      · simp only [hgQ, hj0, ite_true]
      · simp only [hgQ, hj0, ite_false]
        rcases eq_or_lt_of_le (not_lt.mp hj0) with h0 | hjpos
        · exact (hiso0 j h0.symm).symm
        · exact (hiso j hjpos (Finset.mem_compl.mp hj)).symm
    rw [hQH, Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ S)] at hext
    -- the first-component bound `g_i ≥ 1 - beta + eta X`
    set X := ∑ j ∈ Sᶜ, 1 / r * gH j with hXdef
    have hsumall : eta * ∑ j, 1 / r * gH j = 1 - a := by
      have h1 : ∑ j, gH j = sSup (Set.range hA.eigenvalues) := by
        simp only [gH, ← Finset.mul_sum]
        field_simp
      rw [← Finset.mul_sum, h1]
      have : eta = -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) := rfl
      rw [this]
      have : r = -sInf (Set.range hA.eigenvalues) / (1 - a) := rfl
      rw [this]
      field_simp
      exact div_self hbottom.ne
    have hsplit : ∑ j, 1 / r * gH j = ∑ j ∈ S, 1 / r * gH j + X :=
      (Finset.sum_add_sum_compl S _).symm
    have hrow : kernelAction (fun _ => 1 / r) H gH i ≤ ∑ j ∈ S, 1 / r * gH j := by
      simp only [kernelAction]
      rw [← Finset.sum_add_sum_compl S]
      have h2 : ∑ j ∈ Sᶜ, 1 / r * (H i j * gH j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjS := Finset.mem_compl.mp hj
        have : H i j = 0 := by
          rcases lt_trichotomy (p.y j) 0 with hj0 | hjz | hj0
          · exact hcut i j (mul_neg_of_pos_of_neg hi hj0)
          · exact hzero i j (Or.inr hjz)
          · rcases hbin i j with h | h
            · exact h
            · exfalso
              apply hjS
              refine (hS j).mpr ⟨i, ?_⟩
              simp only [positiveMask, hi, hj0, and_self, ite_true]
              rw [hsymmH]
              exact h
        rw [this]
        ring
      rw [h2, add_zero]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : H i j * gH j ≤ gH j := by
        rcases hbin i j with h | h <;> rw [h] <;> linarith [hgHpos j]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hg : 1 - (1 - a) + eta * X ≤ gH i := by
      have h1 := hglob i
      have h2 := mul_le_mul_of_nonneg_left hrow heta.le
      have h3 : eta * ∑ j ∈ S, 1 / r * gH j = 1 - a - eta * X := by
        rw [← hsumall, hsplit]
        ring
      linarith
    have hXlow : ((n : ℝ) - S.card) * (1 / r) / (1 + eta) ≤ X := by
      rw [hXdef, ← Finset.mul_sum]
      have h1 : ((n : ℝ) - S.card) * (1 / r) / (1 + eta) =
          1 / r * (((n : ℝ) - S.card) / (1 + eta)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hext (by positivity)
    have he : (1 - a) / n ≤ eta * (1 / r) := by
      rw [hetaL, hrr]
      have hn' : (n : ℝ) = N' * r' := hN'.symm
      rw [hn', div_mul_div_comm, one_mul]
      calc (1 - a) / (N' * r') = (1 - a) / N' * (1 / r') := by field_simp
        _ ≤ 1 / L * (1 / r') := mul_le_mul_of_nonneg_right hlow (by positivity)
        _ = 1 / (L * r') := by field_simp
    have hmain := exterior_saving_lower (n : ℝ) (1 - a) eta (1 / r) ((n : ℝ) - S.card) (gH i) X
      (by exact_mod_cast hn0) ⟨hb.le, by linarith [ha.1]⟩ heta.le (by linarith) hg hXlow he
    have : (1 - a) * ((n : ℝ) - ((n : ℝ) - S.card)) / n = (1 - a) * S.card / n := by ring
    rw [this] at hmain
    exact hmain
  · have hval : (if 0 < p.y i then gH i else 1) = 1 := by
      split_ifs with hi
      · exact hiso i hi hiS
      · rfl
    rw [hval]
    linarith

/-- **The positive side's saving at a zero-sum maximizer** (§9.6): with the floor
`zero_sum_resolvent_floor`, the exact remainder at the actual resolvent, and the side's root
`Q_* / r = 1`, `(1 - beta |S|/n) R_* ≤ (1 + eta) r^2 (K_P - C(1))`. -/
lemma zero_sum_side_saving {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask p.y H)
      (fun j => if 0 < p.y j then gH j else 1))
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - Qs ^ 2
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      Qs = r ∧ (1 - (1 - a) * S.card / n) * Rs ≤ (1 + eta) * (r ^ 2 * (KP - cliqueCost eta 1)) := by
  intro r eta H gH KP Qs Rs S hS
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L, N', hr', -, -, hL, hs, hS', -, -, -, -, -, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS']
    exact mul_pos (mul_pos hb hr') hL
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hzero : ∀ i j, p.y i = 0 ∨ p.y j = 0 → H i j = 0 := fun i j h =>
    maximizer_zero_coordinate_isolated a ha.2 A hA hbox hmax p hx i j h
  have heqP : ∀ i, (fun j => if 0 < p.y j then gH j else 1) i + eta *
      kernelAction (fun _ => 1 / r) (positiveMask p.y H)
        (fun j => if 0 < p.y j then gH j else 1) i = 1 := by
    intro i
    by_cases hi : 0 < p.y i
    · rw [positiveMask_kernel_restrict_of_isolated _ p.y H gH hcut hzero i hi]
      simp only [hi, ite_true]
      exact hglob i
    · have h0 : kernelAction (fun _ => 1 / r) (positiveMask p.y H)
          (fun j => if 0 < p.y j then gH j else 1) i = 0 := by
        simp only [kernelAction, positiveMask, hi, false_and, ite_false, zero_mul, mul_zero,
          Finset.sum_const_zero]
      rw [h0]
      simp only [hi, ite_false]
      ring
  have hfloor := zero_sum_resolvent_floor hn a ha A hA hbox hmax p hx hbottom hY S hS
  set T := 1 - (1 - a) * S.card / n with hT
  set lo := T / (1 + eta) with hlo
  have hlo_le : ∀ i, lo ≤ (if 0 < p.y i then gH i else 1) := fun i => by
    rw [hlo, div_le_iff₀ (by linarith)]
    linarith [hfloor i]
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian p.y H hH
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbinP : ∀ i j, positiveMask p.y H i j = 0 ∨ positiveMask p.y H i j = 1 := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hentriesP : ∀ i j, 0 ≤ positiveMask p.y H i j ∧ positiveMask p.y H i j ≤ 1 := by
    intro i j
    rcases hbinP i j with h | h <;> rw [h] <;> norm_num
  have hrem := replacement_cost_remainder hn0 (fun _ => 1 / r) (fun _ => by positivity)
    (positiveMask p.y H) hDP hentriesP eta lo heta'.le (fun j => if 0 < p.y j then gH j else 1)
    hlo_le heqP
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask p.y H) hDP
    (fun i j => (hentriesP i j).1)
  have hmass := kernel_mass_binary (1 / r) (positiveMask p.y H) hbinP
  have hroot := (zero_sum_maximizer_roots hn0 a ha.2 A hA hbox hmax p hx hbottom hY).1
  rw [hqP'] at hroot
  rw [hqP', hmass, hroot] at hrem
  have hQr : Qs = r := by
    have h0 : 1 / r * Qs = 1 := hroot
    field_simp at h0
    linarith
  refine ⟨hQr, ?_⟩
  have hRs : r ^ 2 * ((1 / r) ^ 2 * ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - 1 ^ 2) = Rs := by
    simp only [Rs]
    rw [hQr]
    field_simp
  have hA1 : r ^ 2 * cliqueCost eta 1 + Rs * lo ≤ r ^ 2 * KP := by
    have := mul_le_mul_of_nonneg_left hrem (sq_nonneg r)
    rw [mul_add, ← mul_assoc, hRs] at this
    exact this
  have hTlo : T * Rs = (1 + eta) * (Rs * lo) := by
    rw [hlo]
    field_simp
  rw [hTlo]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  linarith

/-- §9.6, scalar form: two exceptional pairs each save `(1 - 2 beta/n)(2 - phi)` and
`2 - phi > 3/8`, so together they save at least `2 (1 - 2 beta/n)(3/8)`. -/
lemma zero_sum_pairs_scalar (n beta QP QQ X Y : ℝ) (hn : 4 ≤ n) (hb : 0 < beta ∧ beta < 1)
    (hP : QP ^ 2 = QP + 1) (hQ : QQ ^ 2 = QQ + 1)
    (hsP : (1 - beta * 2 / n) * (2 - QP) ≤ X) (hsQ : (1 - beta * 2 / n) * (2 - QQ) ≤ Y) :
    2 * (1 - 2 * beta / n) * (3 / 8) ≤ X + Y := by
  have hn0 : 0 < n := by linarith
  have hP13 : QP < 13 / 8 := by nlinarith
  have hQ13 : QQ < 13 / 8 := by nlinarith
  have hT : 0 ≤ 1 - beta * 2 / n := by
    rw [sub_nonneg, div_le_one hn0]
    linarith
  have h1 : (1 - beta * 2 / n) * (3 / 8) ≤ (1 - beta * 2 / n) * (2 - QP) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  have h2 : (1 - beta * 2 / n) * (3 / 8) ≤ (1 - beta * 2 / n) * (2 - QQ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  have e : 2 * (1 - 2 * beta / n) * (3 / 8) =
      (1 - beta * 2 / n) * (3 / 8) + (1 - beta * 2 / n) * (3 / 8) := by ring
  linarith

/-- §9.6, scalar form of the zero-sum exclusion: the two savings in vertex units and (D9.1),
`(1 + eta)(k_P + k_Q) ≤ c h^2/8`, contradict `zero_sum_exceptional_excluded` for
`K = (1 + eta) r^2 (k_P + k_Q)`. -/
lemma zero_sum_pairs_final (n a r e kP kQ QP QQ : ℝ) (hn4 : 4 ≤ n) (ha : 0 < a ∧ a < 1)
    (hr : 0 < r) (hP : QP ^ 2 = QP + 1) (hQ : QQ ^ 2 = QQ + 1)
    (hsP : (1 - (1 - a) * 2 / n) * (2 - QP) ≤ (1 + e) * (r ^ 2 * kP))
    (hsQ : (1 - (1 - a) * 2 / n) * (2 - QQ) ≤ (1 + e) * (r ^ 2 * kQ))
    (hD : (1 + e) * (kP + kQ) ≤ (3 + a) * (1 / r) ^ 2 / 8) : False := by
  have hb : 0 < 1 - a ∧ 1 - a < 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hK := zero_sum_pairs_scalar n (1 - a) QP QQ _ _ hn4 hb hP hQ hsP hsQ
  have hD' := mul_le_mul_of_nonneg_left hD (sq_nonneg r)
  have e1 : r ^ 2 * ((3 + a) * (1 / r) ^ 2 / 8) = (4 - (1 - a)) / 8 := by
    field_simp
    ring
  have e2 : (1 + e) * (r ^ 2 * kP) + (1 + e) * (r ^ 2 * kQ) = r ^ 2 * ((1 + e) * (kP + kQ)) := by
    ring
  exact zero_sum_exceptional_excluded n (1 - a) ((1 + e) * (r ^ 2 * kP) + (1 + e) * (r ^ 2 * kQ))
    hn4 hb hK (by rw [e2]; linarith [hD', e1])

/-- **§9.6 at a zero-sum maximizer: two exceptional pairs are excluded.** If the positive side of
`y` and the positive side of `-y` are both exceptional pairs (`|S| = |T| = 2`, `Q^2 = Q + 1`,
`R = 2 - Q`), every input of `zero_sum_exceptional_excluded` is supplied: `n ≥ 4` from the two
disjoint pairs, both savings from `zero_sum_side_saving`, and (D9.1) from
`zero_sum_D91_at_maximizer`, with `K = (1 + eta) r^2 kappa`. -/
lemma zero_sum_exceptional_pairs_excluded {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    let QP := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let QQ := sSup (Set.range (positiveMask_isHermitian p.negY.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S T : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      (∀ i, i ∈ T ↔ ∃ j, positiveMask p.negY.y H i j = 1) → S.card = 2 → T.card = 2 →
      QP ^ 2 = QP + 1 → ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - QP ^ 2 = 2 - QP →
      QQ ^ 2 = QQ + 1 → ∑ i, ∑ j, positiveMask p.negY.y H i j ^ 2 - QQ ^ 2 = 2 - QQ →
      False := by
  intro H QP QQ S T hS hT hS2 hT2 hP hRP hQ hRQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a) with hrdef
  set eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) with hetadef
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hY' : ∑ j, p.negY.y j = 0 := by
    change ∑ j, -p.y j = 0
    rw [Finset.sum_neg_distrib, hY, neg_zero]
  -- `n ≥ 4`: the pairs are disjoint
  have hSpos : ∀ i ∈ S, 0 < p.y i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    by_contra hneg'
    simp [positiveMask, hneg'] at hj
  have hTneg : ∀ i ∈ T, p.y i < 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := (hT i).mp hi
    have h0 : 0 < p.negY.y i := by
      by_contra hneg'
      simp [positiveMask, hneg'] at hj
    have h1 : p.negY.y i = -p.y i := rfl
    linarith
  have hST : S ∩ T = ∅ := by
    ext i
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hiS hiT
    linarith [hSpos i hiS, hTneg i hiT]
  have hcardU := Finset.card_union_add_card_inter S T
  rw [hST, Finset.card_empty, add_zero, hS2, hT2] at hcardU
  have hle := Finset.card_le_univ (S ∪ T)
  rw [Fintype.card_fin, hcardU] at hle
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hle
  -- both savings
  obtain ⟨-, hsP⟩ := zero_sum_side_saving hn a ha A hA hbox hmax p hx hbottom hY S hS
  obtain ⟨-, hsQ⟩ := zero_sum_side_saving hn a ha A hA hbox hmax p.negY hx hbottom hY' T hT
  have hmask : positiveMask p.negY.y H = negativeMask p.y H :=
    (negativeMask_eq_positiveMask_neg p.y H).symm
  have hfun : (fun j => if 0 < p.negY.y j then
      sSup (Set.range hA.eigenvalues) / (∑ j, p.negY.x j) * p.negY.x j else 1) =
      (fun j => if p.y j < 0 then sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x j
        else 1) := by
    funext j
    have h1 : p.negY.y j = -p.y j := rfl
    have h2 : p.negY.x = p.x := rfl
    rw [h1, h2]
    simp only [neg_pos]
  have hKPQ : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (positiveMask p.negY.y H) (fun j => if 0 < p.negY.y j then
        sSup (Set.range hA.eigenvalues) / (∑ j, p.negY.x j) * p.negY.x j else 1)) =
      weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (negativeMask p.y H)
        (fun j => if p.y j < 0 then sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x j
          else 1)) := by
    rw [hmask, hfun]
  have hsQ' := hsQ
  rw [hKPQ] at hsQ'
  rw [hRP] at hsP
  rw [hRQ] at hsQ'
  have hcS : ((S.card : ℕ) : ℝ) = 2 := by rw [hS2]; norm_num
  have hcT : ((T.card : ℕ) : ℝ) = 2 := by rw [hT2]; norm_num
  rw [hcS] at hsP
  rw [hcT] at hsQ'
  obtain ⟨-, hD91⟩ := zero_sum_D91_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY
  exact zero_sum_pairs_final n a r eta _ _ QP QQ hn4 ha hr hP hQ hsP hsQ' hD91

/-- §9.3, scalar form of (D9.3) at zero sum. With `T R ≤ (1+eta) r^2 (K_P - C)`, `K_Q ≥ C`,
(D2.1)+(D6.1) at weight `1/2`, `d ≤ 1/2` and `r (1 - N/c) = r - n/c`:
`T R + (c/4)(r - n/c)^2 ≤ c/8`. -/
lemma zero_sum_D93_scalar (c beta r eta TR kP kQ m0 d Y W : ℝ) (hc : 0 < c) (hb : 0 < beta)
    (hr : 0 < r) (heta : 0 ≤ eta) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hW : W = r * Y)
    (hsave : TR ≤ (1 + eta) * (r ^ 2 * kP)) (hkQ : 0 ≤ kQ)
    (hD : c * (1 / 2 * Y ^ 2 + 1 / 2 * Y ^ 2) + beta * (1 - m0) * (1 - m0) +
      2 * (1 + eta) * (kP + kQ) ≤ c * ((1 / r) * d) ^ 2) :
    TR + c / 4 * W ^ 2 ≤ c / 8 := by
  have hD' := mul_le_mul_of_nonneg_left hD (sq_nonneg r)
  have e1 : r ^ 2 * (c * ((1 / r) * d) ^ 2) = c * d ^ 2 := by field_simp
  have e2 : r ^ 2 * (c * (1 / 2 * Y ^ 2 + 1 / 2 * Y ^ 2) + beta * (1 - m0) * (1 - m0) +
      2 * (1 + eta) * (kP + kQ)) = c * (r * Y) ^ 2 + r ^ 2 * (beta * ((1 - m0) * (1 - m0))) +
      2 * ((1 + eta) * (r ^ 2 * kP)) + 2 * ((1 + eta) * (r ^ 2 * kQ)) := by ring
  rw [e1, e2] at hD'
  have hd2 : c * d ^ 2 ≤ c * (1 / 4) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith
  have h1 : 0 ≤ r ^ 2 * (beta * ((1 - m0) * (1 - m0))) := by
    have := mul_self_nonneg (1 - m0)
    positivity
  have h2 : 0 ≤ (1 + eta) * (r ^ 2 * kQ) := mul_nonneg (by linarith) (mul_nonneg (sq_nonneg r) hkQ)
  have h3 : 0 ≤ c * (r * Y) ^ 2 := by positivity
  rw [hW]
  linarith

/-- At a zero-sum maximizer the negative side's cost at the actual resolvent is at least
`C(1)`: its root is one and `g_H` restricted to it solves the masked resolvent equation. -/
lemma zero_sum_negative_cost {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    cliqueCost eta 1 ≤ weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask p.y H) (fun j => if p.y j < 0 then gH j else 1)) := by
  intro r eta H gH
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨r', L', N', hr', -, -, hL', hs, hS, -, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS]
    exact mul_pos (mul_pos hb hr') hL'
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hzero : ∀ i j, p.y i = 0 ∨ p.y j = 0 → H i j = 0 := fun i j h =>
    maximizer_zero_coordinate_isolated a ha.2 A hA hbox hmax p hx i j h
  obtain ⟨-, hrootQ⟩ := zero_sum_maximizer_roots hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hentry : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := fun i j =>
    ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le,
      (div_le_one hb).mpr (by linarith [(hbox i j).1])⟩
  have hgH : ∀ i, 0 < gH i := fun i => mul_pos (div_pos htop hX) (hx i)
  have hDQ : ∀ i j, 0 ≤ negativeMask p.y H i j ∧ negativeMask p.y H i j ≤ 1 := by
    intro i j
    simp only [negativeMask]
    split_ifs
    · exact hentry i j
    · exact ⟨le_rfl, zero_le_one⟩
  have heqQ : ∀ i, (fun j => if p.y j < 0 then gH j else 1) i + eta *
      kernelAction (fun _ => 1 / r) (negativeMask p.y H)
        (fun j => if p.y j < 0 then gH j else 1) i = 1 := by
    intro i
    by_cases hi : p.y i < 0
    · rw [negativeMask_kernel_restrict_of_isolated _ p.y H gH hcut hzero i hi]
      simp only [hi, ite_true]
      exact hglob i
    · have h0 : kernelAction (fun _ => 1 / r) (negativeMask p.y H)
          (fun j => if p.y j < 0 then gH j else 1) i = 0 := by
        simp only [kernelAction, negativeMask, hi, false_and, ite_false, zero_mul, mul_zero,
          Finset.sum_const_zero]
      rw [h0]
      simp only [hi, ite_false]
      ring
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  exact replacement_clique_cost_lower hn0 (fun _ => 1 / r) (fun _ => div_pos one_pos hr) _
    (negativeMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA)) hDQ eta 1 heta.le
    zero_le_one (le_of_eq hrootQ.symm) _
    (fun i => by split_ifs; exacts [(hgH i).le, zero_le_one]) heqQ

/-- **(D9.3) at a zero-sum maximizer** (§§9.2–9.3 with `p = 1`, `P = r`), the hypothesis
`hD93` of `large_error_case_excluded` for `P = r`: `Q_* = r`, the positive side's saving, the
negative side's cost `K_Q ≥ C(1)`, and (D2.1)+(D6.1) with weight `1/2` and `d_*^2 ≤ 1/4`. -/
lemma zero_sum_D93 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - Qs ^ 2
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      Qs = r ∧
      (1 - (1 - a) + (1 - a) * (((n : ℝ) - S.card) / n)) * Rs +
        (1 + eta / r * r) * (Qs ^ 2 / (1 + eta / r * Qs) - r ^ 2 / (1 + eta / r * r)) +
        (4 - (1 - a)) / 4 * (r - n / (4 - (1 - a))) ^ 2 ≤ (4 - (1 - a)) / 8 := by
  intro r eta H Qs Rs S hS
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  obtain ⟨hQr, hsave⟩ := zero_sum_side_saving hn a ha A hA hbox hmax p hx hbottom hY S hS
  have hKQ := zero_sum_negative_cost hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨m0, -, hm1, -, hD⟩ := zero_sum_D21_D61 hn a ha A hA hbox hmax p hx hbottom hY
  refine ⟨hQr, ?_⟩
  have hQr' : Qs = r := hQr
  rw [hQr', sub_self, mul_zero, add_zero]
  have hw : (1 - m0) / (1 + 1 - 2 * m0) = 1 / 2 := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [hw] at hD
  have hd1 := integerDistance_le_half ((n : ℝ) / (3 + a))
  have hd0 := integerDistance_nonneg ((n : ℝ) / (3 + a))
  have hTeq : 1 - (1 - a) + (1 - a) * (((n : ℝ) - S.card) / n) = 1 - (1 - a) * S.card / n := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp
    ring
  rw [hTeq, show (4 : ℝ) - (1 - a) = 3 + a by ring]
  have hr0 : r ≠ 0 := hr.ne'
  have hW : r - n / (3 + a) = r * (1 - (n : ℝ) * (1 / r) / (3 + a)) := by
    field_simp
  exact zero_sum_D93_scalar (3 + a) (1 - a) r eta _ _ _ m0 _ _ _ (by linarith) hb hr heta.le
    hd0 hd1 hW hsave (sub_nonneg.mpr hKQ) hD

/-- **§9.4 at a zero-sum maximizer.** A nonclique positive active part `S` on at least three
vertices with `R_* ≥ 15/16` is excluded: every input of `large_error_case_excluded` is supplied
with `P = r` (the unit mass), `Q_* = r`, and (D9.1), (D9.3) at zero sum. -/
lemma zero_sum_large_error_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - Qs ^ 2
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) → 3 ≤ S.card →
      (∃ i ∈ S, ∃ j ∈ S, positiveMask p.y H i j = 0) → 15 / 16 ≤ Rs → False := by
  intro H Qs Rs S hS hS3 hnon hRs
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a) with hrdef
  set eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) with hetadef
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  obtain ⟨hQr, hD93⟩ := zero_sum_D93 hn2 a ha A hA hbox hmax p hx hbottom hY S hS
  obtain ⟨hD91, -⟩ := zero_sum_D91_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY
  -- the degree bound for the first component
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian p.y H hH
  have hz : ∀ i, 0 < p.y i ↔ 0 < p.y i := fun i => Iff.rfl
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx p.y hz
  have hnnP : ∀ i j, 0 ≤ positiveMask p.y H i j := fun i j => by
    rcases hbinP i j with h | h
    · rw [h]
    · rw [h]; norm_num
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask p.y H) hDP hnnP
  obtain ⟨hRm, -, -, -⟩ := maximizer_first_component_inputs hn2 a ⟨by linarith [ha.1], ha.2⟩
    A hA hbox hmax p hx p.y hz S hS w hw0 hw heig hnon
  -- `S` misses a negative vertex
  obtain ⟨-, j0, hj0⟩ := orthogonal_both_signs p.x p.y hx p.perpendicular (fun h => by
    have := p.y_unit
    rw [h] at this
    simp at this)
  have hj0S : j0 ∉ S := by
    intro h
    obtain ⟨k, hk⟩ := (hS j0).mp h
    simp only [positiveMask] at hk
    split_ifs at hk with hc'
    · linarith [hc'.1]
    · norm_num at hk
  have hcard : S.card + 1 ≤ n := by
    have h1 : S ⊆ Finset.univ.erase j0 := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hj0S (h ▸ hi), Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨he, her, he2⟩ := maximizer_vertex_eta_bounds hn2 a ha A hA hbox hmax p hbottom
  have hD91' : (r - n / (4 - (1 - a))) ^ 2 ≤ 1 / 2 := by
    have hr0 : r ≠ 0 := hr.ne'
    have h1 : (r - n / (4 - (1 - a))) ^ 2 = r ^ 2 * (1 - (n : ℝ) * (1 / r) / (3 + a)) ^ 2 := by
      rw [show (4 : ℝ) - (1 - a) = 3 + a by ring]
      field_simp
    have h2 : r ^ 2 * (1 - (n : ℝ) * (1 / r) / (3 + a)) ^ 2 ≤ r ^ 2 * ((1 / r) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hD91 (sq_nonneg r)
    have h3 : r ^ 2 * ((1 / r) ^ 2 / 2) = 1 / 2 := by field_simp
    rw [h1]
    linarith
  have hPQ : r ≤ Qs := le_of_eq hQr.symm
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (1 : ℝ) ≤ n - S.card := by
    have : ((S.card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hcard
    push_cast at this
    linarith
  have hd' : 2 ≤ (n : ℝ) - S.card ∨ ((n : ℝ) - S.card = 1 ∧ 4 ≤ (n : ℝ)) := by
    rcases Nat.lt_or_ge (S.card + 1) n with h | h
    · left
      have : ((S.card + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
      push_cast at this
      linarith
    · right
      have heq : S.card + 1 = n := le_antisymm hcard h
      have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast hS3
      have : ((S.card + 1 : ℕ) : ℝ) = n := by exact_mod_cast heq
      push_cast at this
      constructor <;> linarith
  exact large_error_case_excluded (n : ℝ) (S.card : ℝ) (1 - a) (eta / r) r r Qs Rs hnR
    ⟨hb', by linarith [ha.1]⟩ he hr her he2 le_rfl hPQ hD91' hD93 hd hd' hRs hRm

/-- The exact remainder on the positive side at a zero-sum maximizer, for any floor `lo` of the
solution values: `Q_* = r` and `r^2 C(1) + R_* lo ≤ r^2 K_P`. -/
lemma zero_sum_side_remainder {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask p.y H)
      (fun j => if 0 < p.y j then gH j else 1))
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - Qs ^ 2
    ∀ lo : ℝ, (∀ i, lo ≤ (if 0 < p.y i then gH i else 1)) →
      Qs = r ∧ r ^ 2 * cliqueCost eta 1 + Rs * lo ≤ r ^ 2 * KP := by
  intro r eta H gH KP Qs Rs lo hlo_le
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L, N', hr', -, -, hL, hs, hS', -, -, -, -, -, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS']
    exact mul_pos (mul_pos hb hr') hL
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hzero : ∀ i j, p.y i = 0 ∨ p.y j = 0 → H i j = 0 := fun i j h =>
    maximizer_zero_coordinate_isolated a ha.2 A hA hbox hmax p hx i j h
  have heqP : ∀ i, (fun j => if 0 < p.y j then gH j else 1) i + eta *
      kernelAction (fun _ => 1 / r) (positiveMask p.y H)
        (fun j => if 0 < p.y j then gH j else 1) i = 1 := by
    intro i
    by_cases hi : 0 < p.y i
    · rw [positiveMask_kernel_restrict_of_isolated _ p.y H gH hcut hzero i hi]
      simp only [hi, ite_true]
      exact hglob i
    · have h0 : kernelAction (fun _ => 1 / r) (positiveMask p.y H)
          (fun j => if 0 < p.y j then gH j else 1) i = 0 := by
        simp only [kernelAction, positiveMask, hi, false_and, ite_false, zero_mul, mul_zero,
          Finset.sum_const_zero]
      rw [h0]
      simp only [hi, ite_false]
      ring
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian p.y H hH
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbinH : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hbinP : ∀ i j, positiveMask p.y H i j = 0 ∨ positiveMask p.y H i j = 1 := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact hbinH i j
    · exact Or.inl rfl
  have hentriesP : ∀ i j, 0 ≤ positiveMask p.y H i j ∧ positiveMask p.y H i j ≤ 1 := by
    intro i j
    rcases hbinP i j with h | h <;> rw [h] <;> norm_num
  have hrem := replacement_cost_remainder hn0 (fun _ => 1 / r) (fun _ => div_pos one_pos hr)
    (positiveMask p.y H) hDP hentriesP eta lo heta'.le (fun j => if 0 < p.y j then gH j else 1)
    hlo_le heqP
  have hqP' := weighted_top_const hn0 (1 / r) (div_pos one_pos hr) (positiveMask p.y H) hDP
    (fun i j => (hentriesP i j).1)
  have hmass := kernel_mass_binary (1 / r) (positiveMask p.y H) hbinP
  have hroot := (zero_sum_maximizer_roots hn0 a ha.2 A hA hbox hmax p hx hbottom hY).1
  rw [hqP'] at hroot
  rw [hqP', hmass, hroot] at hrem
  have hQr : Qs = r := by
    have h0 : 1 / r * Qs = 1 := hroot
    field_simp at h0
    linarith
  refine ⟨hQr, ?_⟩
  have hRs : r ^ 2 * ((1 / r) ^ 2 * ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - 1 ^ 2) = Rs := by
    simp only [Rs]
    rw [hQr]
    field_simp
  have := mul_le_mul_of_nonneg_left hrem (sq_nonneg r)
  rw [mul_add, ← mul_assoc, hRs] at this
  exact this

/-- The two-clique saving at a zero-sum maximizer, for any floor `lo` of the solution values:
`(1 + eta) lo R_* ≤ c/8`, from the remainder, `K_Q ≥ C(1)` and (D2.1)+(D6.1). -/
lemma zero_sum_lo_saving {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - Qs ^ 2
    ∀ lo : ℝ, (∀ i, lo ≤ (if 0 < p.y i then gH i else 1)) →
      (1 + eta) * lo * Rs ≤ (4 - (1 - a)) / 8 := by
  intro eta H gH Qs Rs lo hlo
  have hb : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  obtain ⟨-, hrem⟩ := zero_sum_side_remainder hn a ha A hA hbox hmax p hx hbottom hY lo hlo
  have hKQ := zero_sum_negative_cost hn a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨m0, -, hm1, -, hD⟩ := zero_sum_D21_D61 hn a ha A hA hbox hmax p hx hbottom hY
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a) with hrdef
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hd1 := integerDistance_le_half ((n : ℝ) / (3 + a))
  have hd0 := integerDistance_nonneg ((n : ℝ) / (3 + a))
  have hr0 : r ≠ 0 := hr.ne'
  have hW : r - n / (3 + a) = r * (1 - (n : ℝ) * (1 / r) / (3 + a)) := by field_simp
  have hw : (1 - m0) / (1 + 1 - 2 * m0) = 1 / 2 := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [hw] at hD
  have hsave : Rs * lo ≤ r ^ 2 * (weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (positiveMask p.y H) (fun j => if 0 < p.y j then gH j else 1)) - cliqueCost eta 1) := by
    rw [mul_sub]
    linarith
  have hs2 : (1 + eta) * (Rs * lo) ≤ (1 + eta) * (r ^ 2 * (weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask p.y H)
        (fun j => if 0 < p.y j then gH j else 1)) - cliqueCost eta 1)) :=
    mul_le_mul_of_nonneg_left hsave (by linarith)
  have h := zero_sum_D93_scalar (3 + a) (1 - a) r eta ((1 + eta) * (Rs * lo)) _ _ m0 _ _ _
    (by linarith) hb hr heta.le hd0 hd1 hW hs2 (sub_nonneg.mpr hKQ) hD
  have hsq : 0 ≤ (3 + a) / 4 * (r - n / (3 + a)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [show (4 : ℝ) - (1 - a) = 3 + a by ring]
  calc (1 + eta) * lo * Rs = (1 + eta) * (Rs * lo) := by ring
    _ ≤ (3 + a) / 8 := by linarith

/-- The rows of the positive side of `y` at a maximizer, for any sign sum (the port of
`maximizer_positive_rows` with zero coordinates isolated rather than absent): `g_H > 0`,
`g_H = 1` on inactive positive vertices, the positive side is supported on `S`, and
`g_i + (eta/r) Σ_{j ∈ S} C_ij g_j = 1` on `S`. -/
lemma maximizer_positive_rows_isolated {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      (∀ i, 0 < gH i) ∧ (∀ i, 0 < p.y i → i ∉ S → gH i = 1) ∧
      (∀ i j, positiveMask p.y H i j ≠ 0 → i ∈ S ∧ j ∈ S) ∧
      ∀ i ∈ S, gH i + eta / r * ∑ j ∈ S, positiveMask p.y H i j * gH j = 1 := by
  intro r eta H gH S hS
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L, N', hr', -, -, hL, hs, hS', -, -, -, -, -, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS']
    exact mul_pos (mul_pos hb hr') hL
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hzero : ∀ i j, p.y i = 0 ∨ p.y j = 0 → H i j = 0 := fun i j h =>
    maximizer_zero_coordinate_isolated a ha.2 A hA hbox hmax p hx i j h
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbin : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hH := endpointDeficit_isHermitian a A hA
  have hsymmH : ∀ i j, H i j = H j i := fun i j => (hermitian_entry_symm hH i j).symm
  have hgHpos : ∀ j, 0 < gH j := fun j => mul_pos (div_pos htop hX) (hx j)
  have hSpos : ∀ i ∈ S, 0 < p.y i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    simp only [positiveMask] at hj
    split_ifs at hj with hc'
    · exact hc'.1
    · norm_num at hj
  have hnoedge : ∀ i, 0 < p.y i → i ∉ S → ∀ j, H i j = 0 := by
    intro i hi hiS j
    rcases lt_trichotomy (p.y j) 0 with hj | hj0 | hj
    · exact hcut i j (mul_neg_of_pos_of_neg hi hj)
    · exact hzero i j (Or.inr hj0)
    · rcases hbin i j with h | h
      · exact h
      · exact absurd ((hS i).mpr ⟨j, by simp only [positiveMask, hi, hj, and_self, ite_true, h]⟩)
          hiS
  have hiso : ∀ i, 0 < p.y i → i ∉ S → gH i = 1 := by
    intro i hi hiS
    have h := hglob i
    have hk : kernelAction (fun _ => 1 / r) H gH i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hnoedge i hi hiS j]; ring
    rw [hk, mul_zero, add_zero] at h
    exact h
  have hsupp : ∀ i j, positiveMask p.y H i j ≠ 0 → i ∈ S ∧ j ∈ S := by
    intro i j hij
    simp only [positiveMask] at hij
    split_ifs at hij with hc'
    · have h1 : H i j = 1 := (hbin i j).resolve_left hij
      refine ⟨(hS i).mpr ⟨j, ?_⟩, (hS j).mpr ⟨i, ?_⟩⟩
      · simp only [positiveMask, hc'.1, hc'.2, and_self, ite_true, h1]
      · simp only [positiveMask, hc'.1, hc'.2, and_self, ite_true]
        rw [hsymmH]
        exact h1
    · exact absurd rfl hij
  refine ⟨hgHpos, hiso, hsupp, fun i hi => ?_⟩
  have h := hglob i
  have hrow : kernelAction (fun _ => 1 / r) H gH i =
      1 / r * ∑ j ∈ S, positiveMask p.y H i j * gH j := by
    simp only [kernelAction]
    rw [Finset.mul_sum]
    have h1 : ∀ j, 1 / r * (H i j * gH j) = 1 / r * (positiveMask p.y H i j * gH j) := by
      intro j
      rcases lt_trichotomy (p.y j) 0 with hj | hj0 | hj
      · rw [hcut i j (mul_neg_of_pos_of_neg (hSpos i hi) hj)]
        simp only [positiveMask, hj.not_gt, and_false, ite_false]
      · rw [hzero i j (Or.inr hj0)]
        simp only [positiveMask, hj0, lt_self_iff_false, and_false, ite_false]
      · simp only [positiveMask, hSpos i hi, hj, and_self, ite_true]
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    have : positiveMask p.y H i j = 0 := by
      by_contra h0
      exact hj (hsupp i j h0).2
    rw [this]
    ring
  rw [hrow] at h
  calc gH i + eta / r * ∑ j ∈ S, positiveMask p.y H i j * gH j =
      gH i + eta * (1 / r * ∑ j ∈ S, positiveMask p.y H i j * gH j) := by ring
    _ = 1 := h

/-- The solution values on a missing-loop positive component at a maximizer, for any sign sum
(port of `maximizer_missing_loop_values`, zero coordinates isolated): the looped value
`g = (1 - e)/(1 + e(m - 1)(1 - e))`, `e = eta/r`, is at most every value of `g_H` on the
positive side (and `1` elsewhere). -/
lemma maximizer_missing_loop_values_isolated {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) → 3 ≤ S.card →
      ∀ u ∈ S, (∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = if i = u ∧ j = u then 0 else 1) →
      (1 - eta / r) / (1 + eta / r * ((S.card : ℝ) - 1) * (1 - eta / r)) ≤ 1 ∧
      ∀ i, (1 - eta / r) / (1 + eta / r * ((S.card : ℝ) - 1) * (1 - eta / r)) ≤
        (if 0 < p.y i then gH i else 1) := by
  intro r eta H gH S hS hS3 u hu hpat
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hgHpos, hiso, -, hact⟩ :=
    maximizer_positive_rows_isolated hn2 a ha A hA hbox hmax p hx hbottom S hS
  obtain ⟨he, -, he2⟩ := maximizer_vertex_eta_bounds hn2 a ha A hA hbox hmax p hbottom
  set e := eta / r with hedef
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he1 : e < 1 := by
    have : 2 / (n : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    linarith
  have hcard1 : 1 ≤ S.card := by omega
  obtain ⟨i0, hi0⟩ : (S.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
    omega
  obtain ⟨hi0u, hi0S⟩ := Finset.mem_erase.mp hi0
  set σ := ∑ j ∈ S, gH j with hσ
  have hlooped : ∀ i ∈ S, i ≠ u → gH i = 1 - e * σ := by
    intro i hi hiu
    have h := hact i hi
    have hrow : ∑ j ∈ S, positiveMask p.y H i j * gH j = σ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hpat i hi j hj, ite_eq_right (fun h => hiu h.1), one_mul]
    rw [hrow] at h
    linarith
  set g := gH i0 with hgdef
  set v := gH u with hvdef
  have hg1 : g = 1 - e * σ := hlooped i0 hi0S hi0u
  have herase : ∑ j ∈ S.erase u, gH j = ((S.card : ℝ) - 1) * g := by
    rw [Finset.sum_congr rfl fun j hj => (hlooped j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj)).trans hg1.symm, Finset.sum_const, Finset.card_erase_of_mem hu,
      nsmul_eq_mul, Nat.cast_sub hcard1]
    push_cast
    ring
  have hσv : σ = v + ((S.card : ℝ) - 1) * g := by
    rw [hσ, ← Finset.add_sum_erase S _ hu, herase]
  have hrowu : ∑ j ∈ S, positiveMask p.y H u j * gH j = σ - v := by
    rw [← Finset.add_sum_erase S _ hu, hpat u hu u hu, ite_eq_left ⟨rfl, rfl⟩, zero_mul, zero_add,
      hσ, ← Finset.add_sum_erase S _ hu]
    have : ∑ j ∈ S.erase u, positiveMask p.y H u j * gH j = ∑ j ∈ S.erase u, gH j :=
      Finset.sum_congr rfl fun j hj => by
        rw [hpat u hu j (Finset.mem_of_mem_erase hj),
          ite_eq_right (fun h => Finset.ne_of_mem_erase hj h.2), one_mul]
    rw [this]
    ring
  have hvu := hact u hu
  rw [hrowu] at hvu
  have heqg : g + e * (((S.card : ℝ) - 1) * g + v) = 1 := by
    have : ((S.card : ℝ) - 1) * g + v = σ := by rw [hσv]; ring
    rw [this]
    linarith
  have heqv : v + e * ((S.card : ℝ) - 1) * g = 1 := by
    have : σ - v = ((S.card : ℝ) - 1) * g := by rw [hσv]; ring
    rw [this] at hvu
    linarith
  have hgsol := missing_loop_solution e (S.card : ℝ) g v ⟨he, he1⟩ (by exact_mod_cast hcard1)
    heqg heqv
  rw [← hgsol]
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun j _ => (hgHpos j).le
  have hg_le1 : g ≤ 1 := by nlinarith
  have hgv : g ≤ v := by
    have hv0 : 0 < v := hgHpos u
    nlinarith
  refine ⟨hg_le1, fun i => ?_⟩
  split_ifs with hzi
  · by_cases hiS : i ∈ S
    · by_cases hiu : i = u
      · rw [hiu]
        exact hgv
      · rw [hlooped i hiS hiu, ← hg1]
    · calc g ≤ 1 := hg_le1
        _ = gH i := (hiso i hzi hiS).symm
  · exact hg_le1

/-- **§9.5 at a zero-sum maximizer.** The positive active part `S` cannot be the missing-loop
graph on at least three vertices: every input of `missing_loop_scalar_excluded` is supplied
with `q = 1`, `P = Q_* = r`, the looped floor and the zero-sum saving. -/
lemma zero_sum_missing_loop_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) → 3 ≤ S.card →
      ∀ u ∈ S, (∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = if i = u ∧ j = u then 0 else 1) →
      Qs ^ 2 = ((S.card : ℝ) - 1) * (Qs + 1) → False := by
  intro H Qs S hS hS3 u hu hpat hQeq
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨-, hlo⟩ :=
    maximizer_missing_loop_values_isolated hn a ha A hA hbox hmax p hx hbottom S hS hS3 u hu hpat
  have hsave := zero_sum_lo_saving hn2 a ha A hA hbox hmax p hx hbottom hY _ hlo
  obtain ⟨hQr, hD93⟩ := zero_sum_D93 hn2 a ha A hA hbox hmax p hx hbottom hY S hS
  obtain ⟨hD91, -⟩ := zero_sum_D91_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨he, her, he2⟩ := maximizer_vertex_eta_bounds hn2 a ha A hA hbox hmax p hbottom
  obtain ⟨hen, -⟩ := maximizer_vertex_eta_gap hn2 a ha A hA hbox hmax p
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a) with hrdef
  set eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) with hetadef
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  have hr0 : r ≠ 0 := hr.ne'
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian p.y H hH
  have hz : ∀ i, 0 < p.y i ↔ 0 < p.y i := fun i => Iff.rfl
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx p.y hz
  have hnnP : ∀ i j, 0 ≤ positiveMask p.y H i j := fun i j => by
    rcases hbinP i j with h | h
    · rw [h]
    · rw [h]; norm_num
  obtain ⟨w, -, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask p.y H) hDP hnnP
  have hRs := missing_loop_error_three (positiveMask p.y H) hnnP w hw Qs heig S u hu hS3 hpat
  have hD91' : (1 * r - n / (4 - (1 - a))) ^ 2 ≤ 1 / 2 := by
    have h1 : (1 * r - n / (4 - (1 - a))) ^ 2 = r ^ 2 * (1 - (n : ℝ) * (1 / r) / (3 + a)) ^ 2 := by
      rw [show (4 : ℝ) - (1 - a) = 3 + a by ring]
      field_simp
    have h2 : r ^ 2 * (1 - (n : ℝ) * (1 / r) / (3 + a)) ^ 2 ≤ r ^ 2 * ((1 / r) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hD91 (sq_nonneg r)
    have h3 : r ^ 2 * ((1 / r) ^ 2 / 2) = 1 / 2 := by field_simp
    rw [h1]
    linarith
  have hQr' : Qs = r := hQr
  have hPQ : 1 * r ≤ Qs := by rw [one_mul, hQr']
  have hcardle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have her' : eta / r * r = eta := div_mul_cancel₀ eta hr0
  exact missing_loop_scalar_excluded n S.card (1 - a) (eta / r) r 1 Qs _ _ hn
    ⟨hb', by linarith [ha.1]⟩ he hr her he2 hen le_rfl (by norm_num) hPQ hS3 hcardle hQeq hD91'
    (by rw [one_mul]; exact hD93) hRs rfl (by rw [her']; exact hsave)

/-- **§§9.4–9.5 at a zero-sum maximizer.** A nonclique positive active part on at least three
vertices is excluded: the §9.1 split gives `R_* ≥ 15/16` (large error) or the missing-loop
pattern, and both are excluded at zero sum. -/
lemma zero_sum_large_nonclique_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) → 3 ≤ S.card →
      (∃ i ∈ S, ∃ j ∈ S, positiveMask p.y H i j = 0) → False := by
  intro H S hS hS3 hnon
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian p.y H hH
  have hz : ∀ i, 0 < p.y i ↔ 0 < p.y i := fun i => Iff.rfl
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx p.y hz
  have hnnP : ∀ i j, 0 ≤ positiveMask p.y H i j := fun i j => by
    rcases hbinP i j with h | h
    · rw [h]
    · rw [h]; norm_num
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask p.y H) hDP hnnP
  obtain ⟨-, hsplit, -, -⟩ := maximizer_first_component_inputs hn2 a
    ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx p.y hz S hS w hw0 hw heig hnon
  rcases hsplit with hRs | ⟨u, hu, hpat, hQeq⟩
  · exact zero_sum_large_error_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hS3 hnon hRs
  · exact zero_sum_missing_loop_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS hS3 u hu
      hpat hQeq

/-- **§9 at a zero-sum maximizer**: the positive active part of `y` is a clique or the exceptional
pair with `Q_*^2 = Q_* + 1` and `R_* = 2 - Q_*`; every other nonclique is excluded. -/
lemma zero_sum_first_component_cases {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let H := endpointDeficit a A
    let Qs := sSup (Set.range (positiveMask_isHermitian p.y H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1) →
      (∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = 1) ∨
      (S.card = 2 ∧ (∃ u ∈ S, ∃ v ∈ S, v ≠ u ∧ S = {v, u} ∧
        ∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = if i = u ∧ j = u then 0 else 1) ∧
        Qs ^ 2 = Qs + 1 ∧ ∑ i, ∑ j, positiveMask p.y H i j ^ 2 - Qs ^ 2 = 2 - Qs) := by
  intro H Qs S hS
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hz : ∀ i, 0 < p.y i ↔ 0 < p.y i := fun i => Iff.rfl
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx p.y hz
  by_cases hcl : ∀ i ∈ S, ∀ j ∈ S, positiveMask p.y H i j = 1
  · exact Or.inl hcl
  · right
    have hnon : ∃ i ∈ S, ∃ j ∈ S, positiveMask p.y H i j = 0 := by
      push Not at hcl
      obtain ⟨i, hi, j, hj, h⟩ := hcl
      exact ⟨i, hi, j, hj, (hbinP i j).resolve_right h⟩
    by_cases h3 : 3 ≤ S.card
    · exact (zero_sum_large_nonclique_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS h3
        hnon).elim
    · have hnnP : ∀ i j, 0 ≤ positiveMask p.y H i j := fun i j => by
        rcases hbinP i j with h | h
        · rw [h]
        · rw [h]; norm_num
      obtain ⟨w, -, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask p.y H)
        (positiveMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA)) hnnP
      exact maximizer_exceptional_pair hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx p.y
        hz S hS w hw heig hnon (by omega)

/-- **The zero-sum branch is empty** (§§6.6, 9, 10.1): a maximizer with `n ≥ 3`, `x > 0`,
negative bottom eigenvalue and `Σ y = 0` does not exist. Each side (that of `y`, and that of
`-y`) is a clique, which is excluded, or the exceptional pair; two pairs are excluded. -/
lemma zero_sum_maximizer_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) : False := by
  classical
  have hn2 : 2 ≤ n := by omega
  set H := endpointDeficit a A with hHdef
  have hY' : ∑ j, p.negY.y j = 0 := by
    change ∑ j, -p.y j = 0
    rw [Finset.sum_neg_distrib, hY, neg_zero]
  set S := Finset.univ.filter (fun i => ∃ j, positiveMask p.y H i j = 1) with hSdef
  have hS : ∀ i, i ∈ S ↔ ∃ j, positiveMask p.y H i j = 1 := fun i => by simp [hSdef]
  set T := Finset.univ.filter (fun i => ∃ j, positiveMask p.negY.y H i j = 1) with hTdef
  have hT : ∀ i, i ∈ T ↔ ∃ j, positiveMask p.negY.y H i j = 1 := fun i => by simp [hTdef]
  rcases zero_sum_first_component_cases hn a ha A hA hbox hmax p hx hbottom hY S hS with
    hcl | ⟨hS2, -, hP, hRP⟩
  · exact zero_sum_positive_clique_excluded hn2 a ha A hA hbox hmax p hx hbottom hY S hS hcl
  rcases zero_sum_first_component_cases hn a ha A hA hbox hmax p.negY hx hbottom hY' T hT with
    hclT | ⟨hT2, -, hQ, hRQ⟩
  · exact zero_sum_positive_clique_excluded hn2 a ha A hA hbox hmax p.negY hx hbottom hY' T hT
      hclT
  · exact zero_sum_exceptional_pairs_excluded hn2 a ha A hA hbox hmax p hx hbottom hY S T hS hT
      hS2 hT2 hP hRP hQ hRQ

/-- **The positive-sum case at a maximizer** (§6.6): `K_b ≤ K_Q` is bounded by
`maximizer_positive_two_clique_bound`, so the bound follows from the join case `K_Q < K_b`
(§§7–8), the premise `hjoin`. -/
lemma positive_sum_bound_of_join {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ((∃ b, 0 ≤ b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧ KQ < cliqueCost eta b) →
      spread A hA ^ 2 ≤ maxSpreadSq n a) →
    spread A hA ^ 2 ≤ maxSpreadSq n a := by
  intro r eta z TQ U H gH KQ hjoin
  classical
  by_cases hKb : ∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ
  · set S := Finset.univ.filter (fun i => ∃ j, positiveMask z H i j = 1) with hSdef
    have hS : ∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1 := fun i => by simp [hSdef]
    exact maximizer_positive_two_clique_bound hn a ha A hA hbox hmax p hx hbottom hY S hS hKb
  · push Not at hKb
    exact hjoin hKb

/-- **`PositiveBranchBound` from the join case alone.** The zero-sum branch is empty
(`zero_sum_maximizer_excluded`) and the positive-sum case with `K_b ≤ K_Q` is bounded, so the
positive branch needs only the bound in the join case `K_Q < K_b` (§§7–8). -/
lemma positive_branch_of_join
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
        (∃ b, 0 ≤ b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧ KQ < cliqueCost eta b) →
          spread A hA ^ 2 ≤ maxSpreadSq n a) :
    PositiveBranchBound := by
  apply positive_branch_of_maximizer
  intro n hn a ha A hA hbox hmax p hx hbot hsum
  rcases hsum with hY | hY
  · exact positive_sum_bound_of_join hn a ha A hA hbox hmax p hx hbot hY
      (hjoin n hn a ha A hA hbox hmax p hx hbot hY)
  · exact (zero_sum_maximizer_excluded hn a ha A hA hbox hmax p hx hbot hY).elim

end NLA.SP08.Proof

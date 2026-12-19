/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstComponentSaving

/-! The cases of a nonclique first component at an actual positive-sum maximizer (§§9.4–9.8):
the case lemmas of `LargeFirstComponent.lean` and `ExceptionalPair.lean` with their inputs
supplied from the maximizer. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The parameter bounds of §9.2 at a maximizer, in vertex units `e = eta/r`:
`e/(1 + e r) ≤ beta/n` and `e < 2/n`. -/
lemma maximizer_vertex_eta_bounds {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hbottom : sInf (Set.range hA.eigenvalues) < 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    0 < eta / r ∧ eta / r / (1 + eta / r * r) ≤ (1 - a) / n ∧ eta / r < 2 / n := by
  intro r eta
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L, N', hr', -, hN2, hL, hs, hS', hN', -, hupp, -, hNL, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have hrr : r = r' := by
    have : r = -sInf (Set.range hA.eigenvalues) / (1 - a) := rfl
    rw [this, ← hs]
    field_simp
  have hetaL : eta = 1 / L := by
    have : eta = -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) := rfl
    rw [this, ← hs, ← hS']
    field_simp
  have heta : 0 < eta := by rw [hetaL]; positivity
  have hn' : (n : ℝ) = N' * r := by rw [hrr]; exact hN'.symm
  have hNb : 0 < N' - (1 - a) := by linarith [ha.1]
  have hupp' : eta * (N' - (1 - a)) < 1 - a := by
    rw [hetaL]
    rw [lt_div_iff₀ hNb] at hupp
    exact hupp
  refine ⟨div_pos heta hr, ?_, ?_⟩
  · have h1 : eta / r / (1 + eta / r * r) = eta / (r * (1 + eta)) := by field_simp
    rw [h1, hn', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr heta]
  · rw [hn', div_lt_div_iff₀ hr (by positivity)]
    have : eta * N' < 2 := by
      rw [hetaL, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hL]
      linarith
    nlinarith

/-- **§9.4 at the maximizer.** At a positive-sum maximizer with `n ≥ 3`, in the two-clique case
`K_b ≤ K_Q`, the positive side's active part `S` cannot be a nonclique on at least three vertices
with `R_* ≥ 15/16`. The pattern split (`maximizer_first_component_inputs`) leaves only the
missing-loop graph (§9.5). -/
lemma positive_maximizer_large_error_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    let Rs := ∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → 3 ≤ S.card →
      (∃ i ∈ S, ∃ j ∈ S, positiveMask z H i j = 0) → 15 / 16 ≤ Rs →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) → False := by
  intro r eta z TQ U H gH KQ Qs Rs S hS hS3 hnon hRs hcase
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  obtain ⟨hsumT, -, q, b, hq1, -, hqT, hqP, -, hb0, hb1, hbT, hbeq, hbot⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  set TP := ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r with hTP
  set N := (n : ℝ) * (1 / r) with hN
  have hsumT' : TP + TQ = N := hsumT
  have hvec : (![Real.sqrt q, Real.sqrt b, Real.sqrt (TP + TQ - q - b)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![q, b, N - q - b] i) := by
    funext i
    fin_cases i <;> simp [hsumT']
  rw [hvec] at hbot
  have hqbN : q + b ≤ N := by
    have : q + b ≤ TP + TQ := add_le_add hqT hbT
    linarith
  have hKQ := hcase b hb0 hb1 hbeq
  have hD93 := two_clique_D93_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY q b S hS
    (by linarith) hqP hb0 (by linarith) hqbN hKQ hbot
  obtain ⟨hD91, -, -⟩ := two_clique_D91_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY q b
    (by linarith) hqP hb0 (by linarith) hqbN hKQ hbot
  -- the degree bound for the first component
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian z H hH
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb' hr) hY
  have hz : ∀ i, 0 < z i ↔ 0 < p.y i := fun i => by
    change 0 < c * p.y i ↔ 0 < p.y i
    exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx z hz
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    rcases hbinP i j with h | h
    · rw [h]
    · rw [h]; norm_num
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hDP hnnP
  obtain ⟨hRm, -, -, -⟩ := maximizer_first_component_inputs hn2 a ⟨by linarith [ha.1], ha.2⟩
    A hA hbox hmax p hx z hz S hS w hw0 hw heig hnon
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
    · have := (hz j0).mp hc'.1
      linarith
    · norm_num at hk
  have hcard : S.card + 1 ≤ n := by
    have h1 : S ⊆ Finset.univ.erase j0 := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hj0S (h ▸ hi), Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨he, her, he2⟩ := maximizer_vertex_eta_bounds hn2 a ha A hA hbox hmax p hbottom
  have hD91' : (q * r - n / (4 - (1 - a))) ^ 2 ≤ 1 / 2 := by
    have h1 : (q * r - n / (4 - (1 - a))) ^ 2 = r ^ 2 * (q - N / (3 + a)) ^ 2 := by
      rw [hN, show (4 : ℝ) - (1 - a) = 3 + a by ring]
      field_simp
    have h2 : r ^ 2 * (q - N / (3 + a)) ^ 2 ≤ r ^ 2 * ((1 / r) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hD91 (sq_nonneg r)
    have h3 : r ^ 2 * ((1 / r) ^ 2 / 2) = 1 / 2 := by field_simp
    rw [h1]
    linarith
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP
  rw [hqP'] at hqP
  have hPQ : q * r ≤ Qs := by
    have := mul_le_mul_of_nonneg_left hqP hr.le
    rw [show r * (1 / r * Qs) = Qs by field_simp] at this
    linarith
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
  exact large_error_case_excluded (n : ℝ) (S.card : ℝ) (1 - a) (eta / r) r (q * r) Qs Rs hnR
    ⟨hb', by linarith [ha.1]⟩ he hr her he2 (by nlinarith) hPQ hD91' hD93 hd hd' hRs hRm

/-- `e ≤ 1/(n - r)` at a maximizer, in vertex units `e = eta/r`, with `n - r > 0`. -/
lemma maximizer_vertex_eta_gap {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    eta / r ≤ 1 / (n - r) ∧ 0 < n - r := by
  intro r eta
  have hb : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨r', L, N', hr', -, hN2, hL, hs, hS', hN', -, -, -, -, hgap⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have hrr : r = r' := by
    have : r = -sInf (Set.range hA.eigenvalues) / (1 - a) := rfl
    rw [this, ← hs]
    field_simp
  have hetaL : eta = 1 / L := by
    have : eta = -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) := rfl
    rw [this, ← hs, ← hS']
    field_simp
  have hnr : (n : ℝ) - r = r' * (N' - 1) := by rw [hrr, ← hN']; ring
  have hpos : 0 < (n : ℝ) - r := by rw [hnr]; exact mul_pos hr' (by linarith)
  refine ⟨?_, hpos⟩
  rw [div_le_div_iff₀ (by rw [hrr]; exact hr') hpos, hnr, hetaL, hrr]
  have h1 : 1 / L * (N' - 1) ≤ 1 := by linarith [ha.1]
  calc 1 / L * (r' * (N' - 1)) = r' * (1 / L * (N' - 1)) := by ring
    _ ≤ r' * 1 := mul_le_mul_of_nonneg_left h1 hr'.le
    _ = 1 * r' := by ring

/-- The rows of the positive side at a positive-sum maximizer, with `S` its active vertices:
the solution values `g_H` are positive, equal one on the inactive positive vertices, the positive
side `C` lives on `S × S`, and on `S` the resolvent equation reads
`g_i + (eta/r) ∑_{j ∈ S} C_ij g_j = 1`. -/
lemma maximizer_positive_rows {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
      (∀ i, 0 < gH i) ∧ (∀ i, 0 < z i → i ∉ S → gH i = 1) ∧
      (∀ i j, positiveMask z H i j ≠ 0 → i ∈ S ∧ j ∈ S) ∧
      ∀ i ∈ S, gH i + eta / r * ∑ j ∈ S, positiveMask z H i j * gH j = 1 := by
  intro r eta z H gH S hS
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
  have hends := maximizer_entries_endpoints hn a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax
  have hbin : ∀ i j, H i j = 0 ∨ H i j = 1 := endpointDeficit_binary a ha.2 A hends
  have hH := endpointDeficit_isHermitian a A hA
  have hsymmH : ∀ i j, H i j = H j i := fun i j => (hermitian_entry_symm hH i j).symm
  have hgHpos : ∀ j, 0 < gH j := fun j => mul_pos (div_pos htop hX) (hx j)
  have hSpos : ∀ i ∈ S, 0 < z i := by
    intro i hi
    obtain ⟨j, hj⟩ := (hS i).mp hi
    simp only [positiveMask] at hj
    split_ifs at hj with hc'
    · exact hc'.1
    · norm_num at hj
  have hnoedge : ∀ i, 0 < z i → i ∉ S → ∀ j, H i j = 0 := by
    intro i hi hiS j
    rcases lt_or_gt_of_ne (hzne j) with hj | hj
    · exact hcut i j (mul_neg_of_pos_of_neg hi hj)
    · rcases hbin i j with h | h
      · exact h
      · exact absurd ((hS i).mpr ⟨j, by simp only [positiveMask, hi, hj, and_self, ite_true, h]⟩)
          hiS
  have hiso : ∀ i, 0 < z i → i ∉ S → gH i = 1 := by
    intro i hi hiS
    have h := hglob i
    have hk : kernelAction (fun _ => 1 / r) H gH i = 0 := by
      simp only [kernelAction]
      exact Finset.sum_eq_zero fun j _ => by rw [hnoedge i hi hiS j]; ring
    rw [hk, mul_zero, add_zero] at h
    exact h
  have hsupp : ∀ i j, positiveMask z H i j ≠ 0 → i ∈ S ∧ j ∈ S := by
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
      1 / r * ∑ j ∈ S, positiveMask z H i j * gH j := by
    simp only [kernelAction]
    rw [Finset.mul_sum]
    have h1 : ∀ j, 1 / r * (H i j * gH j) = 1 / r * (positiveMask z H i j * gH j) := by
      intro j
      rcases lt_or_gt_of_ne (hzne j) with hj | hj
      · rw [hcut i j (mul_neg_of_pos_of_neg (hSpos i hi) hj)]
        simp only [positiveMask, hj.not_gt, and_false, ite_false]
      · simp only [positiveMask, hSpos i hi, hj, and_self, ite_true]
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    have : positiveMask z H i j = 0 := by
      by_contra h0
      exact hj (hsupp i j h0).2
    rw [this]
    ring
  rw [hrow] at h
  calc gH i + eta / r * ∑ j ∈ S, positiveMask z H i j * gH j =
      gH i + eta * (1 / r * ∑ j ∈ S, positiveMask z H i j * gH j) := by ring
    _ = 1 := h

/-- §9.5 as one scalar step: the missing-loop root `Q^2 = (m-1)(Q+1)` on `m ≥ 3` vertices,
(D9.1), (D9.3), `R_* > 8/15`, the looped solution value `g` and a saving
`(1 + e r) g R_* ≤ c/8` are incompatible. -/
lemma missing_loop_scalar_excluded (n m : ℕ) (beta e r q Qs Rs g : ℝ) (hn : 3 ≤ n)
    (hb : 0 < beta ∧ beta < 1) (he : 0 < e) (hr : 0 < r) (her : e / (1 + e * r) ≤ beta / n)
    (he2 : e < 2 / n) (hen : e ≤ 1 / (n - r)) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hPQ : q * r ≤ Qs)
    (hm3 : 3 ≤ m) (hmn : m ≤ n) (hQeq : Qs ^ 2 = ((m : ℝ) - 1) * (Qs + 1))
    (hD91 : (q * r - n / (4 - beta)) ^ 2 ≤ 1 / 2)
    (hD93 : (1 - beta + beta * (((n : ℝ) - m) / n)) * Rs +
      (1 + e * r) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r))) +
      (4 - beta) / 4 * (q * r - n / (4 - beta)) ^ 2 ≤ (4 - beta) / 8)
    (hRs : 8 / 15 < Rs) (hg : g = (1 - e) / (1 + e * ((m : ℝ) - 1) * (1 - e)))
    (hK : (1 + e * r) * g * Rs ≤ (4 - beta) / 8) : False := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hrP : r ≤ q * r := by nlinarith
  have hQpos : 0 < Qs := by linarith
  have hQm : Qs < m := by
    by_contra hcon
    push Not at hcon
    nlinarith [hQeq]
  obtain ⟨hxi, hxi2⟩ := missing_loop_root_excess (m : ℝ) Qs hm3' hQpos (by rw [hQeq]; ring)
  have hs3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set T := 1 - beta + beta * (((n : ℝ) - m) / n) with hT
  have hT0 : 0 ≤ T := by
    have : 0 ≤ beta * (((n : ℝ) - m) / n) :=
      mul_nonneg hb.1.le (div_nonneg (by linarith) (by positivity))
    linarith [hb.2]
  have hD94 := perron_square_bound (n : ℝ) beta e r (q * r) Qs T Rs hnR hb he hr her he2 hrP hPQ
    hT0 (by linarith) hD91 hD93
  have hord : (m : ℝ) - 1 < n / (4 - beta) := by
    by_contra hcon
    push Not at hcon
    have h2 : Qs - (m - 1) ≤ max (Qs - n / (4 - beta)) 0 :=
      le_trans (by linarith) (le_max_left _ _)
    have h3 : (Real.sqrt 3 - 1) ^ 2 ≤ (max (Qs - n / (4 - beta)) 0) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (le_trans hxi h2) 2
    have h4 : 0 ≤ T * Rs := mul_nonneg hT0 (by linarith)
    have h5 : (4 - beta) / 8 < (4 - beta) / 4 * (max (Qs - n / (4 - beta)) 0) ^ 2 := by
      nlinarith [hb.2]
    linarith
  have hnat := missing_loop_order n m (4 - beta) (by linarith [hb.2]) (by omega) hord
  have hn32 : 3 * (m : ℝ) - 2 ≤ n := by
    have h1 : ((3 * m - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega)] at h1
    push_cast at h1
    exact h1
  have hr2 : 1 / 2 ≤ r := by
    by_contra hcon
    push Not at hcon
    have hnc : 7 / 4 < n / (4 - beta) := by
      rw [lt_div_iff₀ (by linarith [hb.2])]
      nlinarith [hb.1]
    have hqr : q * r < 1 := by nlinarith
    have hgap : 3 / 4 < n / (4 - beta) - q * r := by linarith
    have h1 : (3 / 4 : ℝ) ^ 2 < (n / (4 - beta) - q * r) ^ 2 :=
      pow_lt_pow_left₀ hgap (by norm_num) (by norm_num)
    have h2 : (q * r - n / (4 - beta)) ^ 2 = (n / (4 - beta) - q * r) ^ 2 := by ring
    nlinarith
  have hcost := missing_loop_cost_lower (n : ℝ) (m : ℝ) r e beta g hm3' hn32 hr2 (by linarith) he
    hen her hb.1 hg
  exact missing_loop_excluded beta e r g Rs _ hb hcost hRs le_rfl hK

/-- The solution values on a missing-loop first component at a positive-sum maximizer: the
looped value `g = (1 - e)/(1 + e(m - 1)(1 - e))`, `e = eta/r`, is at most every value of
`g_H` on the positive side (and `1` elsewhere). -/
lemma maximizer_missing_loop_values {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → 3 ≤ S.card →
      ∀ u ∈ S, (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = if i = u ∧ j = u then 0 else 1) →
      (1 - eta / r) / (1 + eta / r * ((S.card : ℝ) - 1) * (1 - eta / r)) ≤ 1 ∧
      ∀ i, (1 - eta / r) / (1 + eta / r * ((S.card : ℝ) - 1) * (1 - eta / r)) ≤
        (if 0 < z i then gH i else 1) := by
  intro r eta z H gH S hS hS3 u hu hpat
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hgHpos, hiso, -, hact⟩ :=
    maximizer_positive_rows hn2 a ha A hA hbox hmax p hx hbottom hY S hS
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
    have hrow : ∑ j ∈ S, positiveMask z H i j * gH j = σ := by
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
  have hrowu : ∑ j ∈ S, positiveMask z H u j * gH j = σ - v := by
    rw [← Finset.add_sum_erase S _ hu, hpat u hu u hu, ite_eq_left ⟨rfl, rfl⟩, zero_mul, zero_add,
      hσ, ← Finset.add_sum_erase S _ hu]
    have : ∑ j ∈ S.erase u, positiveMask z H u j * gH j = ∑ j ∈ S.erase u, gH j :=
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

/-- The two-clique saving at a positive-sum maximizer: for any floor `lo` of the positive-side
solution values, `(1 + eta) lo R_* ≤ c/8` in vertex units, from the replacement remainder
`K_P ≥ K_{q_P} + R_* h^2 lo` and the combined form of (D9.1). -/
lemma two_clique_saving_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Qs := sSup (Set.range (positiveMask_isHermitian z H
      (endpointDeficit_isHermitian a A hA)).eigenvalues)
    let Rs := ∑ i, ∑ j, positiveMask z H i j ^ 2 - Qs ^ 2
    0 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    0 ≤ b → b ≤ q → q + b ≤ N → cliqueCost eta b ≤ KQ →
    orderedValue (weightedComplement_isHermitian (diagonal ![q, b, 0])
      (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg (Fin.last 2) = -1 →
    ∀ lo : ℝ, (∀ i, lo ≤ (if 0 < z i then gH i else 1)) →
      (1 + eta) * lo * Rs ≤ (4 - (1 - a)) / 8 := by
  intro r eta N z H gH KQ Qs Rs hq hqP hb hbq hqbN hKQ hbot lo hlo
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  obtain ⟨-, -, hcomb⟩ := two_clique_D91_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY q b
    hq hqP hb hbq hqbN hKQ hbot
  obtain ⟨heqP, -, -⟩ :=
    positive_maximizer_positive_side_cost hn a ha A hA hbox hmax p hx hbottom hY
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
    hlo heqP
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP
    (fun i j => (hentriesP i j).1)
  have hmass := kernel_mass_binary (1 / r) (positiveMask z H) hbinP
  rw [hqP', hmass] at hrem
  rw [hqP'] at hqP
  set KPv := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask z H)
    (fun j => if 0 < z j then gH j else 1)) with hKPv
  have hmono : cliqueCost eta q ≤ cliqueCost eta (1 / r * Qs) :=
    clique_cost_mono eta q _ heta'.le hq.le hqP
  have hRsr : r ^ 2 * ((1 / r) ^ 2 * ∑ i, ∑ j, positiveMask z H i j ^ 2 - (1 / r * Qs) ^ 2) =
      Rs := by
    simp only [Rs]
    field_simp
  have hsave : lo * Rs ≤ r ^ 2 * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)) := by
    have h1 := mul_le_mul_of_nonneg_left hrem (sq_nonneg r)
    rw [mul_add, ← mul_assoc, hRsr] at h1
    have h2 : r ^ 2 * cliqueCost eta q ≤ r ^ 2 * cliqueCost eta (1 / r * Qs) :=
      mul_le_mul_of_nonneg_left hmono (sq_nonneg r)
    have h3 : 0 ≤ r ^ 2 * (KQ - cliqueCost eta b) := mul_nonneg (sq_nonneg r) (by linarith)
    have h4 : r ^ 2 * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)) =
        r ^ 2 * KPv - r ^ 2 * cliqueCost eta q + r ^ 2 * (KQ - cliqueCost eta b) := by ring
    rw [h4]
    linarith
  have hcomb' : 2 * (1 + eta) * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)) +
      (3 + a) / 2 * (q - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := hcomb
  have hkap : (1 + eta) * (r ^ 2 * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b))) ≤
      (4 - (1 - a)) / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hcomb' (sq_nonneg r)
    have h2 : r ^ 2 * ((3 + a) * (1 / r) ^ 2 / 4) = (3 + a) / 4 := by field_simp
    rw [h2] at h1
    have h3 : 0 ≤ r ^ 2 * ((3 + a) / 2 * (q - N / (3 + a)) ^ 2) :=
      mul_nonneg (sq_nonneg r) (mul_nonneg (by linarith [ha.1]) (sq_nonneg _))
    have h4 : r ^ 2 * (2 * (1 + eta) * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)) +
        (3 + a) / 2 * (q - N / (3 + a)) ^ 2) =
        2 * ((1 + eta) * (r ^ 2 * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)))) +
          r ^ 2 * ((3 + a) / 2 * (q - N / (3 + a)) ^ 2) := by ring
    rw [h4] at h1
    linarith
  calc (1 + eta) * lo * Rs = (1 + eta) * (lo * Rs) := by ring
    _ ≤ (1 + eta) * (r ^ 2 * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b))) :=
        mul_le_mul_of_nonneg_left hsave (by linarith)
    _ ≤ (4 - (1 - a)) / 8 := hkap

/-- **§9.5 at the maximizer.** At a positive-sum maximizer with `n ≥ 3`, in the two-clique case
`K_b ≤ K_Q`, the positive side's active part `S` cannot be the missing-loop graph on at least
three vertices. -/
lemma positive_maximizer_missing_loop_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ)
    (ha : 0 < a ∧ a < 1)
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
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → 3 ≤ S.card →
      ∀ u ∈ S, (∀ i ∈ S, ∀ j ∈ S, positiveMask z H i j = if i = u ∧ j = u then 0 else 1) →
      Qs ^ 2 = ((S.card : ℝ) - 1) * (Qs + 1) →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) → False := by
  intro r eta z TQ U H gH KQ Qs S hS hS3 u hu hpat hQeq hcase
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian z H hH
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb' hr) hY
  have hz : ∀ i, 0 < z i ↔ 0 < p.y i := fun i => by
    change 0 < c * p.y i ↔ 0 < p.y i
    exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx z hz
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    rcases hbinP i j with h | h
    · rw [h]
    · rw [h]; norm_num
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hDP hnnP
  obtain ⟨hsumT, -, q, b, hq1, hq2, hqT, hqP, -, hb0, hb1, hbT, hbeq, hbot⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  set TP := ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r with hTP
  set N := (n : ℝ) * (1 / r) with hN
  have hsumT' : TP + TQ = N := hsumT
  have hvec : (![Real.sqrt q, Real.sqrt b, Real.sqrt (TP + TQ - q - b)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![q, b, N - q - b] i) := by
    funext i
    fin_cases i <;> simp [hsumT']
  rw [hvec] at hbot
  have hqbN : q + b ≤ N := by
    have : q + b ≤ TP + TQ := add_le_add hqT hbT
    linarith
  have hKQ := hcase b hb0 hb1 hbeq
  have hD93 := two_clique_D93_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY q b S hS
    (by linarith) hqP hb0 (by linarith) hqbN hKQ hbot
  obtain ⟨hD91, -, -⟩ := two_clique_D91_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY
    q b (by linarith) hqP hb0 (by linarith) hqbN hKQ hbot
  obtain ⟨-, hlo⟩ :=
    maximizer_missing_loop_values hn a ha A hA hbox hmax p hx hbottom hY S hS hS3 u hu hpat
  have hsave := two_clique_saving_at_maximizer hn2 a ha A hA hbox hmax p hx hbottom hY q b
    (by linarith) hqP hb0 (by linarith) hqbN hKQ hbot _ hlo
  have hRs := missing_loop_error_three (positiveMask z H) hnnP w hw Qs heig S u hu hS3 hpat
  obtain ⟨he, her, he2⟩ := maximizer_vertex_eta_bounds hn2 a ha A hA hbox hmax p hbottom
  obtain ⟨hen, -⟩ := maximizer_vertex_eta_gap hn2 a ha A hA hbox hmax p
  have hqP' := weighted_top_const hn0 (1 / r) (by positivity) (positiveMask z H) hDP hnnP
  rw [hqP'] at hqP
  have hPQ : q * r ≤ Qs := by
    have := mul_le_mul_of_nonneg_left hqP hr.le
    rw [show r * (1 / r * Qs) = Qs by field_simp] at this
    linarith
  have hD91' : (q * r - n / (4 - (1 - a))) ^ 2 ≤ 1 / 2 := by
    have h1 : (q * r - n / (4 - (1 - a))) ^ 2 = r ^ 2 * (q - N / (3 + a)) ^ 2 := by
      rw [hN, show (4 : ℝ) - (1 - a) = 3 + a by ring]
      field_simp
    have h2 : r ^ 2 * (q - N / (3 + a)) ^ 2 ≤ r ^ 2 * ((1 / r) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hD91 (sq_nonneg r)
    have h3 : r ^ 2 * ((1 / r) ^ 2 / 2) = 1 / 2 := by field_simp
    rw [h1]
    linarith
  have hcardle : S.card ≤ n := by simpa using Finset.card_le_univ S
  have her' : eta / r * r = eta := div_mul_cancel₀ eta hr.ne'
  exact missing_loop_scalar_excluded n S.card (1 - a) (eta / r) r q Qs _ _ hn
    ⟨hb', by linarith [ha.1]⟩ he hr her he2 hen hq1.le hq2 hPQ hS3 hcardle hQeq hD91' hD93 hRs rfl
    (by rw [her']; exact hsave)

/-- **§§9.4–9.5 at the maximizer.** At a positive-sum maximizer with `n ≥ 3`, in the two-clique
case `K_b ≤ K_Q`, the positive side's active part is a clique or has at most two vertices. -/
lemma positive_maximizer_large_nonclique_excluded {n : ℕ} (hn : 3 ≤ n) (a : ℝ)
    (ha : 0 < a ∧ a < 1)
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
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) → 3 ≤ S.card →
      (∃ i ∈ S, ∃ j ∈ S, positiveMask z H i j = 0) →
      (∀ b, 0 ≤ b → b < 1 → b ^ 2 / (1 - b) = U - TQ → cliqueCost eta b ≤ KQ) → False := by
  intro r eta z TQ U H gH KQ S hS hS3 hnon hcase
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  have hH := endpointDeficit_isHermitian a A hA
  have hDP := positiveMask_isHermitian z H hH
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb' hr) hY
  have hz : ∀ i, 0 < z i ↔ 0 < p.y i := fun i => by
    change 0 < c * p.y i ↔ 0 < p.y i
    exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  obtain ⟨hbinP, -, -, -⟩ :=
    maximizer_positive_side_threshold hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx z hz
  have hnnP : ∀ i j, 0 ≤ positiveMask z H i j := fun i j => by
    rcases hbinP i j with h | h
    · rw [h]
    · rw [h]; norm_num
  obtain ⟨w, hw0, hw, heig⟩ := nonnegative_top_eigenvector hn0 (positiveMask z H) hDP hnnP
  obtain ⟨-, hsplit, -, -⟩ := maximizer_first_component_inputs hn2 a
    ⟨by linarith [ha.1], ha.2⟩ A hA hbox hmax p hx z hz S hS w hw0 hw heig hnon
  rcases hsplit with hRs | ⟨u, hu, hpat, hQeq⟩
  · exact positive_maximizer_large_error_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS
      hS3 hnon hRs hcase
  · exact positive_maximizer_missing_loop_excluded hn a ha A hA hbox hmax p hx hbottom hY S hS
      hS3 u hu hpat hQeq hcase

end NLA.SP08.Proof

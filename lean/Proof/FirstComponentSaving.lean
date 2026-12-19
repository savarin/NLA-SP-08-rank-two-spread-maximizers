/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ExteriorSaving

/-! (D9.2) and (D9.3) at a positive-sum maximizer (§§9.2–9.3). With `S` the active vertices of
the positive side, `m = |S|`, every solution value of the global resolvent satisfies
`1 - beta m/n ≤ (1 + eta) g_i` (the exterior bound on the `n - m` outside vertices, whose kernel
is the negative side), and the two-clique saving then gives (D9.3) in vertex units. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Equal cell masses act as the kernel action: `(weightedArray (fun _ => w) D) g = D_w g`. -/
lemma weightedArray_const_mulVec {n : ℕ} (w : ℝ) (hw : 0 ≤ w) (D : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (i : Fin n) :
    (weightedArray (fun _ => w) D *ᵥ g) i = kernelAction (fun _ => w) D g i := by
  rw [weightedArray_const w hw D]
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, kernelAction]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **(D9.2) at a positive-sum maximizer.** With `S` the active vertices of the positive side
`C = positiveMask z H`, every value of `g = g_H` on the positive side, and `1` elsewhere, obeys
`1 - beta |S|/n ≤ (1 + eta) g_i`. On `S` this is the review's chain: `g_i ≥ 1 - beta + eta X`
with `X` the outside integral of `g_H`, and `X ≥ (n - |S|) h/(1 + eta)` because the outside
kernel is the negative side, with roots below one. -/
lemma maximizer_resolvent_floor {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
      ∀ i, 1 - (1 - a) * S.card / n ≤ (1 + eta) * (if 0 < z i then gH i else 1) := by
  intro r eta z H gH S hS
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
  -- a positive vertex outside `S` has no deficit edge at all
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
    set K := weightedArray (fun _ => 1 / r) (negativeMask z H) with hKdef
    have hK : K.IsHermitian := weightedArray_isHermitian _ _ (negativeMask_isHermitian z H hH)
    have hroot := (positive_maximizer_negative_root hn0 a ha.2 A hA hbox hmax p hx hbottom
      hY).2.2.2
    have hentries : ∀ i j, 0 ≤ negativeMask z H i j ∧ negativeMask z H i j ≤ 1 := by
      intro i j
      simp only [negativeMask]
      split_ifs
      · rcases hbin i j with h | h <;> rw [h] <;> norm_num
      · norm_num
    have hlowK := weighted_kernel_spectral_lower_half (fun _ => 1 / r) (fun _ => by positivity)
      (negativeMask z H) (negativeMask_isHermitian z H hH) hentries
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
    set gQ : Fin n → ℝ := fun j => if z j < 0 then gH j else 1 with hgQ
    have hgQeq : gQ + eta • (K *ᵥ gQ) = 1 := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      rw [hKdef, weightedArray_const_mulVec (1 / r) (by positivity)]
      by_cases hk : z k < 0
      · rw [negativeMask_kernel_restrict (fun _ => 1 / r) z H gH hzne hcut k hk]
        simp only [hgQ, hk, ite_true]
        exact hglob k
      · have h0 : kernelAction (fun _ => 1 / r) (negativeMask z H) gQ k = 0 := by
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
      by_cases hj0 : z j < 0
      · simp only [hgQ, hj0, ite_true]
      · have hjpos : 0 < z j := lt_of_le_of_ne (not_lt.mp hj0) (hzne j).symm
        simp only [hgQ, hj0, ite_false]
        exact (hiso j hjpos (Finset.mem_compl.mp hj)).symm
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
          rcases lt_or_gt_of_ne (hzne j) with hj0 | hj0
          · exact hcut i j (mul_neg_of_pos_of_neg hi hj0)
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
  · have hval : (if 0 < z i then gH i else 1) = 1 := by
      split_ifs with hi
      · exact hiso i hi hiS
      · rfl
    rw [hval]
    linarith

/-- **(D9.3) at a positive-sum maximizer** in the two-clique case (§§9.2–9.3), in vertex units:
`P = q r`, `Q_*` the root of the positive side `C`, `R_* = ∑ C_ij^2 - Q_*^2`, `e = eta/r`,
`m = |S|` the active count and `beta = 1 - a`:
`(1 - beta + beta (n-m)/n) R_* + (1 + e r)[C(Q_*) - C(P)] + (c/4)(P - n/c)^2 ≤ c/8`, with
`C(x) = x^2/(1 + e x)`, `c = 4 - beta`. This is the hypothesis `hD93` of
`large_error_case_excluded`. -/
lemma two_clique_D93_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    ∀ S : Finset (Fin n), (∀ i, i ∈ S ↔ ∃ j, positiveMask z H i j = 1) →
    0 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    0 ≤ b → b ≤ q → q + b ≤ N → cliqueCost eta b ≤ KQ →
    orderedValue (weightedComplement_isHermitian (diagonal ![q, b, 0])
      (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg (Fin.last 2) = -1 →
    (1 - (1 - a) + (1 - a) * (((n : ℝ) - S.card) / n)) * Rs +
        (1 + eta / r * r) * (Qs ^ 2 / (1 + eta / r * Qs) -
          (q * r) ^ 2 / (1 + eta / r * (q * r))) +
        (4 - (1 - a)) / 4 * (q * r - n / (4 - (1 - a))) ^ 2 ≤ (4 - (1 - a)) / 8 := by
  intro r eta N z H gH KQ Qs Rs S hS hq hqP hb hbq hqbN hKQ hbot
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  obtain ⟨-, -, hcomb⟩ := two_clique_D91_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY q b
    hq hqP hb hbq hqbN hKQ hbot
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
  set KPv := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask z H)
    (fun j => if 0 < z j then gH j else 1)) with hKPv
  have hQs : 0 < Qs := by
    have : 0 < 1 / r * Qs := lt_of_lt_of_le hq hqP
    have h1r : 0 < 1 / r := by positivity
    exact pos_of_mul_pos_right this h1r.le
  set e := eta / r with he
  have her : e * r = eta := by rw [he]; field_simp
  -- vertex units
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
  have hA1 : Qs ^ 2 / (1 + e * Qs) + Rs * lo ≤ r ^ 2 * KPv := by
    have := mul_le_mul_of_nonneg_left hrem (sq_nonneg r)
    rw [mul_add, hX1, ← mul_assoc, hRs] at this
    exact this
  have hA3 : 0 ≤ r ^ 2 * (KQ - cliqueCost eta b) :=
    mul_nonneg (sq_nonneg r) (by linarith)
  have hS2 : (q * r - n / (3 + a)) ^ 2 = r ^ 2 * (q - N / (3 + a)) ^ 2 := by
    simp only [N]
    field_simp
  have hcomb' : 2 * (1 + eta) * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)) +
      (3 + a) / 2 * (q - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := hcomb
  have hA4 : 2 * (1 + eta) * (r ^ 2 * KPv - r ^ 2 * cliqueCost eta q +
      r ^ 2 * (KQ - cliqueCost eta b)) + (3 + a) / 2 * (q * r - n / (3 + a)) ^ 2 ≤
      (3 + a) / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hcomb' (sq_nonneg r)
    have hr2 : r ^ 2 * ((3 + a) * (1 / r) ^ 2 / 4) = (3 + a) / 4 := by field_simp
    rw [hr2] at h1
    rw [hS2]
    calc _ = r ^ 2 * (2 * (1 + eta) * ((KPv - cliqueCost eta q) + (KQ - cliqueCost eta b)) +
          (3 + a) / 2 * (q - N / (3 + a)) ^ 2) := by ring
      _ ≤ (3 + a) / 4 := h1
  have hB : (1 + eta) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r)) + Rs * lo) ≤
      (1 + eta) * (r ^ 2 * KPv - r ^ 2 * cliqueCost eta q + r ^ 2 * (KQ - cliqueCost eta b)) :=
    mul_le_mul_of_nonneg_left (by rw [hX2]; linarith) (by linarith)
  have hTlo : T * Rs = (1 + eta) * (Rs * lo) := by
    rw [hlo]
    field_simp
  have hTeq : 1 - (1 - a) + (1 - a) * (((n : ℝ) - S.card) / n) = T := by
    rw [hT]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp
    ring
  rw [hTeq, her, show (4 : ℝ) - (1 - a) = 3 + a by ring]
  calc T * Rs + (1 + eta) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r))) +
        (3 + a) / 4 * (q * r - n / (3 + a)) ^ 2 =
      (1 + eta) * (Qs ^ 2 / (1 + e * Qs) - (q * r) ^ 2 / (1 + e * (q * r)) + Rs * lo) +
        (3 + a) / 4 * (q * r - n / (3 + a)) ^ 2 := by rw [hTlo]; ring
    _ ≤ (1 + eta) * (r ^ 2 * KPv - r ^ 2 * cliqueCost eta q + r ^ 2 * (KQ - cliqueCost eta b)) +
        (3 + a) / 4 * (q * r - n / (3 + a)) ^ 2 := by linarith [hB]
    _ ≤ (3 + a) / 8 := by linarith [hA4]

end NLA.SP08.Proof

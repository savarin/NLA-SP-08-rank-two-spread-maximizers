/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.DeficitBound

/-! (D6.1) at a zero-sum maximizer (§§6.6–6.7): two unit cliques. Zero coordinates of the bottom
vector may occur here; they are isolated vertices of the graph. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A vertex where the bottom vector vanishes is isolated: its Rayleigh coefficients are
`x_i x_j > 0`, so its row of `A` is all ones (§6.2). -/
lemma maximizer_zero_coordinate_isolated {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (i j : Fin n) (h : p.y i = 0 ∨ p.y j = 0) :
    endpointDeficit a A i j = 0 := by
  have hE : 0 < rayleighCoefficient p.x p.y i j := by
    change 0 < p.x i * p.x j - p.y i * p.y j
    rcases h with h | h <;> simp [h, mul_pos (hx i) (hx j)]
  exact endpointDeficit_of_high ((maximizer_endpoint_signs a ha A hA hbox hmax p i j).2 hE)

/-- `positiveMask_kernel_restrict` when zero coordinates are allowed but isolated. -/
lemma positiveMask_kernel_restrict_of_isolated {n : ℕ} (w z : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (hcut : ∀ i j, z i * z j < 0 → H i j = 0)
    (hzero : ∀ i j, z i = 0 ∨ z j = 0 → H i j = 0) (i : Fin n) (hi : 0 < z i) :
    kernelAction w (positiveMask z H) (fun j => if 0 < z j then f j else 1) i =
      kernelAction w H f i := by
  simp only [kernelAction]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < z j
  · simp only [positiveMask, hi, hj, and_self, ite_true]
  · have hH : H i j = 0 := by
      rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hneg
      · exact hzero i j (Or.inr h0)
      · exact hcut i j (mul_neg_of_pos_of_neg hi hneg)
    simp only [positiveMask, hj, and_false, ite_false, hH, zero_mul, mul_zero]

/-- `negativeMask_kernel_restrict` when zero coordinates are allowed but isolated. -/
lemma negativeMask_kernel_restrict_of_isolated {n : ℕ} (w z : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (hcut : ∀ i j, z i * z j < 0 → H i j = 0)
    (hzero : ∀ i j, z i = 0 ∨ z j = 0 → H i j = 0) (i : Fin n) (hi : z i < 0) :
    kernelAction w (negativeMask z H) (fun j => if z j < 0 then f j else 1) i =
      kernelAction w H f i := by
  simp only [kernelAction]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : z j < 0
  · simp only [negativeMask, hi, hj, and_self, ite_true]
  · have hH : H i j = 0 := by
      rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
      · exact hzero i j (Or.inr h0.symm)
      · exact hcut i j (mul_neg_of_neg_of_pos hi hpos)
    simp only [negativeMask, hj, and_false, ite_false, hH, zero_mul, mul_zero]

/-- `mask_cost_split` when zero coordinates are allowed but isolated. -/
lemma mask_cost_split_of_isolated {n : ℕ} (w z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (hcut : ∀ i j, z i * z j < 0 → H i j = 0)
    (hzero : ∀ i j, z i = 0 ∨ z j = 0 → H i j = 0) :
    weightedPair w 1 (kernelAction w H f) =
      weightedPair w 1 (kernelAction w (positiveMask z H) (fun j => if 0 < z j then f j else 1)) +
      weightedPair w 1
        (kernelAction w (negativeMask z H) (fun j => if z j < 0 then f j else 1)) := by
  simp only [weightedPair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hP0 : ¬ 0 < z i → kernelAction w (positiveMask z H)
      (fun j => if 0 < z j then f j else 1) i = 0 := fun h => by
    simp only [kernelAction, positiveMask, h, false_and, ite_false, zero_mul, mul_zero,
      Finset.sum_const_zero]
  have hQ0 : ¬ z i < 0 → kernelAction w (negativeMask z H)
      (fun j => if z j < 0 then f j else 1) i = 0 := fun h => by
    simp only [kernelAction, negativeMask, h, false_and, ite_false, zero_mul, mul_zero,
      Finset.sum_const_zero]
  rcases lt_trichotomy (z i) 0 with hneg | h0 | hpos
  · rw [negativeMask_kernel_restrict_of_isolated w z H f hcut hzero i hneg,
      hP0 (not_lt.mpr hneg.le)]
    ring
  · have hrow : kernelAction w H f i = 0 := by
      simp only [kernelAction, hzero i _ (Or.inl h0), zero_mul, mul_zero, Finset.sum_const_zero]
    rw [hrow, hP0 (by rw [h0]; exact lt_irrefl 0), hQ0 (by rw [h0]; exact lt_irrefl 0)]
    ring
  · rw [positiveMask_kernel_restrict_of_isolated w z H f hcut hzero i hpos,
      hQ0 (not_lt.mpr hpos.le)]
    ring

/-- (D6.1) at a zero-sum maximizer (§§6.6–6.7): replace the graph by two unit cliques and
independent mass `N - 2`. Both sides have Perron root one, so `K_P, K_Q ≥ K_1` at the
restrictions of the global resolvent, `kappa = (K_P - K_1) + (K_Q - K_1) ≥ 0`, and
`D(Ĥ) + 2(1+eta) kappa ≤ c d_*^2`. -/
lemma zero_sum_D61_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let d := integerDistance ((n : ℝ) / (3 + a))
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask p.y H)
      (fun j => if 0 < p.y j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (negativeMask p.y H)
      (fun j => if p.y j < 0 then gH j else 1))
    let Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![(1 : ℝ), 1, 0])
      (isHermitian_diagonal_of_self_adjoint ![(1 : ℝ), 1, 0]
        (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![(1 : ℝ), 1, N - 2] i))).neg.eigenvalues)
    0 ≤ (KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1) ∧
      (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
          2 * (1 + eta) * ((KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1)) ≤
        (3 + a) * ((1 / r) * d) ^ 2 := by
  intro r eta N d H gH KP KQ Lhat
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L', N', hr', -, h2N, hL', hs, hS, hN', -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS]
    exact mul_pos (mul_pos hb hr') hL'
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  set L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues) with hLdef
  have hL : 0 < L := div_pos htop (neg_pos.mpr hbottom)
  have hetaL : eta = 1 / L := by simp only [eta, hLdef, one_div_div]
  have hrr : r = r' := by
    have hr0 : r = -sInf (Set.range hA.eigenvalues) / (1 - a) := rfl
    rw [hr0, ← hs]
    field_simp
  have hN2 : 2 ≤ N := by
    have hNN : N = N' := by
      have hN0 : N = n * (1 / r) := rfl
      rw [hN0, hrr, ← hN']
      field_simp
    linarith
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) H gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j hij
  have hzero : ∀ i j, p.y i = 0 ∨ p.y j = 0 → H i j = 0 := fun i j h =>
    maximizer_zero_coordinate_isolated a ha.2 A hA hbox hmax p hx i j h
  obtain ⟨hrootP, hrootQ⟩ := zero_sum_maximizer_roots hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hentry : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := fun i j =>
    ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le,
      (div_le_one hb).mpr (by linarith [(hbox i j).1])⟩
  have hgH : ∀ i, 0 < gH i := fun i => mul_pos (div_pos htop hX) (hx i)
  -- the positive side
  have hDP : ∀ i j, 0 ≤ positiveMask p.y H i j ∧ positiveMask p.y H i j ≤ 1 := by
    intro i j
    simp only [positiveMask]
    split_ifs
    · exact hentry i j
    · exact ⟨le_rfl, zero_le_one⟩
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
  have hKP : cliqueCost eta 1 ≤ KP :=
    replacement_clique_cost_lower hn0 (fun _ => 1 / r) (fun _ => by positivity) _
      (positiveMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA)) hDP eta 1 heta.le
      zero_le_one (le_of_eq hrootP.symm) _
      (fun i => by split_ifs; exacts [(hgH i).le, zero_le_one]) heqP
  -- the negative side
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
  have hKQ : cliqueCost eta 1 ≤ KQ :=
    replacement_clique_cost_lower hn0 (fun _ => 1 / r) (fun _ => by positivity) _
      (negativeMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA)) hDQ eta 1 heta.le
      zero_le_one (le_of_eq hrootQ.symm) _
      (fun i => by split_ifs; exacts [(hgH i).le, zero_le_one]) heqQ
  -- the gain
  have hKH : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) H gH) =
      L * (N - (1 - a) * L) := top_vector_cost a ha.2 A hA p hbottom htop hX
  have hsplit := mask_cost_split_of_isolated (fun _ => 1 / r) p.y H gH hcut hzero
  have hc1 : (1 : ℝ) * 1 * (L / (L + 1)) = cliqueCost eta 1 := by
    rw [hetaL]
    simp only [cliqueCost]
    field_simp
  have hsum : ∑ i, ![(1 : ℝ), 1, N - 2] i * ![(1 : ℝ), 1, 0] i * (L / (L + ![(1 : ℝ), 1, 0] i)) =
      cliqueCost eta 1 + cliqueCost eta 1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [← hc1]
  have hk0 : 0 ≤ (KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1) := by linarith
  refine ⟨hk0, ?_⟩
  have hgain := diagonal_replacement_spread_gain ![(1 : ℝ), 1, 0] ![(1 : ℝ), 1, N - 2]
    (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp; linarith)
    ⟨0, by simp⟩ (1 - a) L N (L * (N - (1 - a) * L)) hb hL
    (by simp [Fin.sum_univ_succ]; ring) rfl (by rw [hsum, ← hKH, hsplit]; linarith)
  have hgain' : 2 * (1 + eta) * ((KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1)) ≤
      (1 - a) * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := by
    have h2 := hgain
    simp only [hsum] at h2
    rw [← hKH, hsplit, ← hetaL] at h2
    convert h2 using 2
    ring
  obtain ⟨hD, -⟩ := maximizer_deficit_bound hn a ⟨by linarith [ha.1], ha.2⟩ A hA hmax hbottom
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) ≤
      (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hb' : (1 - a) ≠ 0 := hb.ne'
  have hid : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) =
      (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) -
        (1 - a) * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := by
    field_simp
    ring
  rw [hid]
  linarith

end NLA.SP08.Proof

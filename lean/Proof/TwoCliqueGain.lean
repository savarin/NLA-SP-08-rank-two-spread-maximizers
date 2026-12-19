/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CostSplit
public import Proof.ReplacementGain

/-! (D6.1) at a positive-sum maximizer in the two-clique case `K_b ≤ K_Q` (§§6.6–6.7). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- (D6.1) in spread form at a positive-sum maximizer, two-clique case. Replace the graph by
cliques of masses `q ≤ q_P` and `b` plus independent mass `N - q - b`. If `K_b ≤ K_Q`, the
saving `kappa = (K_P - K_q) + (K_Q - K_b)` is nonnegative and the replacement's top eigenvalue
`L̂` satisfies `2(1+eta) kappa ≤ beta((L̂+1)^2 - (L+1)^2)`, with `L = λ_max/(-λ_min) = 1/eta`
and `N = n/r`. The costs are taken at the restrictions of the global resolvent. -/
lemma two_clique_gain_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) (q b : ℝ) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    let Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![q, b, 0])
      (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg.eigenvalues)
    0 < q →
    q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask z H)
      (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
    0 ≤ b → q + b ≤ N → cliqueCost eta b ≤ KQ →
    0 ≤ (KP - cliqueCost eta q) + (KQ - cliqueCost eta b) ∧
      2 * (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) ≤
        (1 - a) * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := by
  intro r L eta N z H gH KP KQ Lhat hq hqP hb0 hqbN hKQ
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L', N', hr', -, -, hL', -, hS, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS]
    exact mul_pos (mul_pos hb hr') hL'
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hL : 0 < L := div_pos htop (neg_pos.mpr hbottom)
  have hetaL : eta = 1 / L := by simp only [eta, L, one_div_div]
  -- sign facts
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
  -- costs
  have hKH : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) H gH) =
      L * (N - (1 - a) * L) := top_vector_cost a ha.2 A hA p hbottom htop hX
  have hsplit := mask_cost_split (fun _ => 1 / r) z H gH hzne hcut
  have hKP : cliqueCost eta q ≤ KP :=
    (positive_maximizer_positive_side_cost hn a ha A hA hbox hmax p hx hbottom hY).2.2 q hq.le hqP
  have hcq : q * q * (L / (L + q)) = cliqueCost eta q := by
    rw [hetaL]
    simp only [cliqueCost]
    field_simp
  have hcb : b * b * (L / (L + b)) = cliqueCost eta b := by
    rw [hetaL]
    simp only [cliqueCost]
    field_simp
  have hsum : ∑ i, ![q, b, N - q - b] i * ![q, b, 0] i * (L / (L + ![q, b, 0] i)) =
      cliqueCost eta q + cliqueCost eta b := by
    simp [Fin.sum_univ_succ, hcq, hcb]
  have hk0 : 0 ≤ (KP - cliqueCost eta q) + (KQ - cliqueCost eta b) := by linarith
  refine ⟨hk0, ?_⟩
  have hgain := diagonal_replacement_spread_gain ![q, b, 0] ![q, b, N - q - b]
    (fun i => by fin_cases i <;> simp [hq.le, hb0])
    (fun i => by fin_cases i <;> simp [hq.le, hb0]; linarith)
    ⟨0, by simpa using hq⟩ (1 - a) L N (L * (N - (1 - a) * L)) hb hL
    (by simp [Fin.sum_univ_succ]) rfl (by rw [hsum, ← hKH, hsplit]; linarith)
  simp only [hsum] at hgain
  rw [← hKH, hsplit, ← hetaL] at hgain
  convert hgain using 2
  ring

end NLA.SP08.Proof

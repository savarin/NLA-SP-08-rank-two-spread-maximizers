/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ZeroSumCosts

/-! The positive-side cost at a positive-sum maximizer (§§6.4–6.5), for every side mass: the
masked resolvent is the restriction of the global one, `g_H = (λ_max/Σ x) x`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- At a positive-sum maximizer, the restriction of `g_H = (λ_max/Σ x) x` to the positive side
(padded with `1`) solves the masked resolvent equation at `-eta`, `eta = 1/L`, and is positive.
Hence the positive side's cost is at least the clique cost `K_q` for every `0 ≤ q ≤ q_P`
(§6.4, last line; §6.5). No bound on the side mass is needed. -/
lemma positive_maximizer_positive_side_cost {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let DP := positiveMask z (endpointDeficit a A)
    let g : Fin n → ℝ := fun i =>
      if 0 < z i then sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i else 1
    (∀ i, g i + eta * kernelAction (fun _ => 1 / r) DP g i = 1) ∧ (∀ i, 0 < g i) ∧
      ∀ q : ℝ, 0 ≤ q →
        q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) DP
          (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) →
        cliqueCost eta q ≤
          weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) DP g) := by
  intro r eta z DP g
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨r', L, N, hr', -, -, hL, -, hS, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hS]
    exact mul_pos (mul_pos hb hr') hL
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  set gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    with hgH
  have hglob : ∀ i, gH i + eta * kernelAction (fun _ => 1 / r) (endpointDeficit a A) gH i = 1 :=
    top_vector_resolvent a ha.2 A hA p hbottom htop hX
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  set c := (1 - a) * r / (∑ j, p.y j) with hcdef
  have hc : 0 < c := div_pos (mul_pos hb hr) hY
  have hzne : ∀ j, z j ≠ 0 := fun j =>
    mul_ne_zero hc.ne' (positive_maximizer_no_zero_coordinate a ha.2 A hA hbox hmax p hx hY.ne' j)
  have hyy : ∀ i j, z i * z j < 0 → p.y i * p.y j < 0 := by
    intro i j hij
    have hzz : z i * z j = c ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hcon
    have := mul_nonneg (sq_nonneg c) (not_lt.mp hcon)
    linarith
  have heq : ∀ i, g i + eta * kernelAction (fun _ => 1 / r) DP g i = 1 := by
    intro i
    by_cases hi : 0 < z i
    · have hsplit : kernelAction (fun _ => 1 / r) DP g i =
          kernelAction (fun _ => 1 / r) (endpointDeficit a A) gH i := by
        simp only [kernelAction]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : 0 < z j
        · simp only [DP, positiveMask, g, hi, hj, and_self, ite_true, hgH]
        · have hzj : z j < 0 := lt_of_le_of_ne (not_lt.mp hj) (hzne j)
          have hcut0 : endpointDeficit a A i j = 0 :=
            positive_maximizer_cut a ha.2 A hA hbox hmax p hx i j
              (hyy i j (mul_neg_of_pos_of_neg hi hzj))
          simp only [DP, positiveMask, hj, and_false, ite_false, hcut0, zero_mul, mul_zero]
      have hgi : g i = gH i := by simp only [g, hi, ite_true, hgH]
      rw [hsplit, hgi]
      exact hglob i
    · have hzero : kernelAction (fun _ => 1 / r) DP g i = 0 := by
        simp only [kernelAction, DP, positiveMask, hi, false_and, ite_false, zero_mul, mul_zero,
          Finset.sum_const_zero]
      rw [hzero]
      simp only [g, hi, ite_false]
      ring
  have hgpos : ∀ i, 0 < g i := by
    intro i
    simp only [g]
    split_ifs
    · exact mul_pos (div_pos htop hX) (hx i)
    · exact one_pos
  have hD : ∀ i j, 0 ≤ DP i j ∧ DP i j ≤ 1 := by
    intro i j
    simp only [DP, positiveMask]
    split_ifs
    · refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
      apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨heq, hgpos, fun q hq0 hqP => ?_⟩
  exact replacement_clique_cost_lower hn0 (fun _ => 1 / r) (fun _ => by positivity) DP
    (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA)) hD eta q heta.le hq0 hqP
    g (fun i => (hgpos i).le) heq

end NLA.SP08.Proof

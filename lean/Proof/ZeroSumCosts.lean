/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ZeroSumReplacement
public import Proof.PositiveNormalization
public import Proof.NegativeSideMass

/-! The parameter `eta = 1/L` at a positive-branch maximizer meets the smallness condition of the
§6.6 cost savings. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- At a positive-branch maximizer, `eta = -λ_min/λ_max = 1/L` is positive and satisfies
`eta (N - 1) < 1` with `N = n/r`, the premise of `zero_sum_positive_side_cost` and
`zero_sum_negative_side_cost`. -/
lemma positive_maximizer_eta_small {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) (p : ExtremePair A hA) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    0 < eta ∧ eta * (n * (1 / r) - 1) < 1 := by
  intro r eta
  obtain ⟨r', L, N, hr', -, -, hL, hs, hS, hN, -, -, -, -, hsmall⟩ :=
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
  exact ⟨by positivity, by linarith [ha.1]⟩

/-- The §6.6 cost savings at a zero-sum maximizer, at its own parameter `eta = 1/L`: each masked
sign side has a nonnegative resolvent at `-eta` and cost at least `K_1 = 1/(1+eta)`. -/
lemma zero_sum_maximizer_costs {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let DP := positiveMask p.y (endpointDeficit a A)
    let DQ := negativeMask p.y (endpointDeficit a A)
    (∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction (fun _ => 1 / r) DP g i = 1) ∧
      (∀ i, 0 ≤ g i) ∧
      cliqueCost eta 1 ≤ weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) DP g)) ∧
    (∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction (fun _ => 1 / r) DQ g i = 1) ∧
      (∀ i, 0 ≤ g i) ∧
      cliqueCost eta 1 ≤ weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) DQ g)) := by
  intro r eta DP DQ
  obtain ⟨heta, hsmall⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have hn0 : 0 < n := by omega
  exact ⟨zero_sum_positive_side_cost hn0 a ha.2 A hA hbox hmax p hx hbottom hY eta heta.le hsmall,
    zero_sum_negative_side_cost hn0 a ha.2 A hA hbox hmax p hx hbottom hY eta heta.le hsmall⟩

/-- Positive-sum case with `T_Q ≥ 1` (§6.5): the positive side then has mass at most `N - 1`, so at
`eta = 1/L` it has a nonnegative resolvent and cost at least the clique cost `K_q` of the
replacement root `q`. -/
lemma positive_sum_positive_side_cost {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TP := ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let DP := positiveMask z (endpointDeficit a A)
    1 ≤ TQ → ∃ q : ℝ, 1 < q ∧ q ^ 2 / (q - 1) = (TP + TQ) + (1 - a) + (U - TQ) ∧
      ∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction (fun _ => 1 / r) DP g i = 1) ∧
        (∀ i, 0 ≤ g i) ∧
        cliqueCost eta q ≤
          weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) DP g) := by
  intro r eta z TP TQ U DP hTQ
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨hsumT, -, q, b, hq1, -, -, hqP, hqeq, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨heta, hsmall⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  set S := Finset.univ.filter (fun i => 0 < z i)
  have hS : ∀ i j, j ∉ S → DP i j = 0 := by
    intro i j hj
    have : ¬ 0 < z j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [DP, positiveMask, this]
  have hD : ∀ i j, 0 ≤ DP i j ∧ DP i j ≤ 1 := by
    intro i j
    simp only [DP, positiveMask]
    split_ifs
    · refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
      apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
    · exact ⟨le_rfl, zero_le_one⟩
  have hsumT' : TP + TQ = n * (1 / r) := hsumT
  have hTP : TP ≤ n * (1 / r) - 1 := by linarith
  have hsmallS : eta * (∑ _i ∈ S, 1 / r) < 1 := by
    have h := mul_le_mul_of_nonneg_left hTP heta.le
    have h2 : eta * (n * (1 / r) - 1) < 1 := hsmall
    change eta * TP < 1
    linarith
  have hDH : DP.IsHermitian := positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA)
  obtain ⟨g, hg, hgb⟩ := masked_small_mass_resolvent_exists hn0 (fun _ => 1 / r)
    (fun _ => by positivity) DP hDH hD S hS eta heta.le hsmallS
  refine ⟨q, hq1, hqeq, g, hg, fun i => (hgb i).1, ?_⟩
  exact replacement_clique_cost_lower hn0 (fun _ => 1 / r) (fun _ => by positivity) DP hDH hD eta q
    heta.le (by linarith) hqP g (fun i => (hgb i).1) hg

/-- Positive-sum case (§6.6): since `T_P ≥ q > 1`, the negative side has mass below `N - 1`, so at
`eta = 1/L` its resolvent exists with `0 ≤ g ≤ 1`; this defines the cost `K_Q` of the split. -/
lemma positive_sum_negative_side_resolvent {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let DQ := negativeMask z (endpointDeficit a A)
    ∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction (fun _ => 1 / r) DQ g i = 1) ∧
      ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
  intro r eta z DQ
  have hn0 : 0 < n := by omega
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨hsumT, -, q, b, hq1, -, hqT, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  obtain ⟨heta, hsmall⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  set S := Finset.univ.filter (fun i => z i < 0)
  have hS : ∀ i j, j ∉ S → DQ i j = 0 := by
    intro i j hj
    have : ¬ z j < 0 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [DQ, negativeMask, this]
  have hD : ∀ i j, 0 ≤ DQ i j ∧ DQ i j ≤ 1 := by
    intro i j
    simp only [DQ, negativeMask]
    split_ifs
    · refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
      apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
    · exact ⟨le_rfl, zero_le_one⟩
  have hsumT' : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + ∑ _i ∈ S, 1 / r =
      n * (1 / r) := hsumT
  have hqT' : q ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r := hqT
  have hTQ : ∑ _i ∈ S, 1 / r ≤ n * (1 / r) - 1 := by linarith
  have hsmallS : eta * (∑ _i ∈ S, 1 / r) < 1 := by
    have h := mul_le_mul_of_nonneg_left hTQ heta.le
    have h2 : eta * (n * (1 / r) - 1) < 1 := hsmall
    linarith
  exact masked_small_mass_resolvent_exists hn0 (fun _ => 1 / r) (fun _ => by positivity) DQ
    (negativeMask_isHermitian z _ (endpointDeficit_isHermitian a A hA)) hD S hS eta heta.le hsmallS

/-- The global resolvent at a positive extreme pair (§6.4, last line): the top equation
`A x = λ_max x` reads `x + eta (1/r) H x = (Σ x/λ_max) 1`, so `g = (λ_max/Σ x) x` solves
`g + eta K g = 1` with `eta = -λ_min/λ_max` and cell masses `1/r`. -/
lemma top_vector_resolvent {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (p : ExtremePair A hA)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (htop : 0 < sSup (Set.range hA.eigenvalues))
    (hX : 0 < ∑ j, p.x j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let g : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    ∀ i, g i + eta * kernelAction (fun _ => 1 / r) (endpointDeficit a A) g i = 1 := by
  intro r eta g i
  have h := congrFun p.top_eigen i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  set H := endpointDeficit a A
  set m := sInf (Set.range hA.eigenvalues)
  set M := sSup (Set.range hA.eigenvalues)
  set S := ∑ j, p.x j
  have hb : 1 - a ≠ 0 := by linarith
  have hm : m ≠ 0 := hbottom.ne
  have hM : M ≠ 0 := htop.ne'
  have hS : S ≠ 0 := hX.ne'
  have hrowA : (A *ᵥ p.x) i = S - (1 - a) * (H *ᵥ p.x) i := by
    have h := binaryComplement_mulVec a H p.x i
    rwa [binaryComplement_endpointDeficit a ha A] at h
  have hg : ∀ j, g j = M / S * p.x j := fun j => rfl
  have heta : eta = -m / M := rfl
  have hr : r = -m / (1 - a) := rfl
  have hk : kernelAction (fun _ => 1 / r) H g i = (1 / r) * (M / S) * (H *ᵥ p.x) i := by
    simp only [kernelAction, Matrix.mulVec, dotProduct, Finset.mul_sum, hg]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcoef : eta * ((1 / r) * (M / S) * (H *ᵥ p.x) i) = (1 - a) / S * (H *ᵥ p.x) i := by
    rw [heta, hr]
    field_simp
  rw [hk, hcoef, hg, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hS]
  linarith

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ZeroSumGain
public import Proof.TwoCliqueSpectrum
public import Proof.TwoCliquesIdentity

/-! The normalized two-clique replacement is the actual two-clique block compression divided by
`beta`; its deficit is therefore given by (D2.1) (§§2.1, 9.1). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The two-clique block compression with masses `P, B, R` is `beta` times the normalized
replacement `T = J/beta - diag(P, B, 0)` with update `sqrt(mass)`, `beta = 1 - a`. -/
lemma twoCliqueCompression_eq_smul (a P B R : ℝ) (ha : a < 1) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    twoCliqueCompression a P B R = (1 - a) •
      -weightedComplement (diagonal ![P, B, 0]) (1 - a) (fun i => Real.sqrt (![P, B, R] i)) := by
  have hb : 1 - a ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoCliqueCompression, weightedArray_apply, weights3, twoCliqueArray, weightedComplement,
      vecMulVec_apply] <;> field_simp <;> ring_nf <;>
    simp [Real.sq_sqrt hP, Real.sq_sqrt hB] <;> ring

/-- The spread of the two-clique compression is `beta (L̂ + 1)` when the normalized replacement has
top eigenvalue `L̂` and bottom eigenvalue `-1`. -/
lemma twoCliqueCompression_spread_of_bottom (a P B R : ℝ) (ha : a < 1) (hP : 0 ≤ P)
    (hB : 0 ≤ B)
    (hbot : orderedValue (weightedComplement_isHermitian (diagonal ![P, B, 0])
      (isHermitian_diagonal_of_self_adjoint ![P, B, 0] (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![P, B, R] i))).neg (Fin.last 2) = -1) :
    spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) =
      (1 - a) * (sSup (Set.range (weightedComplement_isHermitian (diagonal ![P, B, 0])
        (isHermitian_diagonal_of_self_adjoint ![P, B, 0] (by simp [IsSelfAdjoint, star_trivial]))
        (1 - a) (fun i => Real.sqrt (![P, B, R] i))).neg.eigenvalues) + 1) := by
  set hT := (weightedComplement_isHermitian (diagonal ![P, B, 0])
    (isHermitian_diagonal_of_self_adjoint ![P, B, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (1 - a) (fun i => Real.sqrt (![P, B, R] i))).neg with hTdef
  have hb : 0 < 1 - a := by linarith
  have hmat := twoCliqueCompression_eq_smul a P B R ha hP hB
  have hS : ((1 - a) • -weightedComplement (diagonal ![P, B, 0]) (1 - a)
      (fun i => Real.sqrt (![P, B, R] i))).IsHermitian :=
    hmat ▸ twoCliqueCompression_isHermitian a P B R
  rw [spread_congr hmat _ hS, spread_ordered _ hS, orderedValue_smul_pos _ hT _ hb hS,
    orderedValue_smul_pos _ hT _ hb hS, hbot, (ordered_extrema _ hT).1]
  ring

/-- (D2.1) as a lower bound (§9.1): for two cliques `0 < B ≤ P` and independent mass `R ≥ 0`, the
weight `w = V/(U+V)` is at most `1/2`, so the deficit `D = (4N^2/c - s^2)/beta` is nonnegative
and at least `(c/2)(P - N/c)^2`, with `N = P + B + R`, `c = 3 + a`. -/
lemma twoCliqueCompression_deficit_lower (a P B R : ℝ) (ha : -1 < a ∧ a < 1) (hB : 0 < B)
    (hBP : B ≤ P) (hR : 0 ≤ R) :
    (3 + a) / 2 * (P - (P + B + R) / (3 + a)) ^ 2 ≤
        (4 * (P + B + R) ^ 2 / (3 + a) -
          spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) ^ 2) /
          (1 - a) ∧
      0 ≤ (4 * (P + B + R) ^ 2 / (3 + a) -
          spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) ^ 2) /
          (1 - a) := by
  have hP : 0 < P := lt_of_lt_of_le hB hBP
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hc : 0 < 3 + a := by linarith [ha.1]
  rw [twoCliqueCompression_deficit a P B R ha hP.le hB.le hR]
  set m := twoCliqueMiddle a P B R with hmdef
  obtain ⟨hm0, hmB⟩ := twoCliqueMiddle_bounds a P B R ha hP hB hBP hR
  have hsec := twoCliqueMiddle_secular a P B R ha hP hB hBP hR
  have hN : P + B + R = P + B + (2 - (1 - a)) * m + m ^ 2 / (P - m) + m ^ 2 / (B - m) := by
    linear_combination hsec
  rw [two_cliques_deficit (1 - a) ⟨hb, by linarith [ha.1]⟩ (P + B + R) P B m (by linarith) hmB hN]
  have h4 : (4 : ℝ) - (1 - a) = 3 + a := by ring
  rw [h4]
  have hU : 0 < P - m := by linarith
  have hV : 0 < B - m := by linarith
  have hS : 0 < P + B - 2 * m := by linarith
  have hw : 1 / 2 ≤ (P - m) / (P + B - 2 * m) := by
    rw [le_div_iff₀ hS]
    linarith
  have hw0 : 0 ≤ (B - m) / (P + B - 2 * m) := div_nonneg hV.le hS.le
  set X := (P - (P + B + R) / (3 + a)) ^ 2 with hX
  set Y := (B - (P + B + R) / (3 + a)) ^ 2 with hY
  have hX0 : 0 ≤ X := sq_nonneg _
  have hY0 : 0 ≤ Y := sq_nonneg _
  have h1 : 1 / 2 * X ≤ (P - m) / (P + B - 2 * m) * X := mul_le_mul_of_nonneg_right hw hX0
  have h2 : 0 ≤ (B - m) / (P + B - 2 * m) * Y := mul_nonneg hw0 hY0
  have h3 : 0 ≤ (1 - a) * (P - m) * (B - m) := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left (add_le_add h1 (le_refl ((B - m) / (P + B - 2 * m) * Y)))
      hc.le
    nlinarith
  · have hw' : 0 ≤ (P - m) / (P + B - 2 * m) := by linarith
    have := mul_nonneg hc.le (add_nonneg (mul_nonneg hw' hX0) h2)
    nlinarith

/-- The one-clique case `B = 0` of (D2.1) (§§1.1, 9.1): the middle eigenvalue of the compression
is zero, and the deficit is exactly `c(P - N/c)^2`, `N = P + R`. -/
lemma oneCliqueCompression_deficit (a P R : ℝ) (ha : 0 < a ∧ a < 1) (hP : 0 < P) (hR : 0 ≤ R) :
    (4 * (P + 0 + R) ^ 2 / (3 + a) -
      spread (twoCliqueCompression a P 0 R) (twoCliqueCompression_isHermitian a P 0 R) ^ 2) /
      (1 - a) = (3 + a) * (P - (P + 0 + R) / (3 + a)) ^ 2 := by
  set hA := twoCliqueCompression_isHermitian a P 0 R
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hc : 0 < 3 + a := by linarith [ha.1]
  have hdet := three_det _ hA
  rw [twoCliqueCompression_det a P 0 R hP.le le_rfl hR] at hdet
  have hcoef := three_second_coefficient _ hA
  rw [twoCliqueCompression_coeff a P 0 R hP.le le_rfl hR] at hcoef
  have htop : 0 < sortedValue3 hA 0 := by
    apply top_positive_of_quadratic _ hA ![1, 0, 0]
    have hq : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (twoCliqueCompression a P 0 R *ᵥ ![1, 0, 0]) =
        a * P := by
      have h00 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (twoCliqueCompression a P 0 R *ᵥ ![1, 0, 0]) =
          twoCliqueCompression a P 0 R 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h00, twoCliqueCompression, weightedArray_apply, show weights3 P 0 R 0 = P from rfl,
        show twoCliqueArray a 0 0 = a from rfl]
      linear_combination a * Real.mul_self_sqrt hP.le
    rw [hq]
    exact mul_pos ha.1 hP
  have hanti := sortedValue3_antitone hA
  have h12 : sortedValue3 hA 2 ≤ sortedValue3 hA 1 := hanti (by decide)
  have hmid : sortedValue3 hA 1 = 0 := by
    have hprod : sortedValue3 hA 0 * sortedValue3 hA 1 * sortedValue3 hA 2 = 0 := by
      rw [← hdet]
      ring
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h0 | h1
      · exact absurd h0 htop.ne'
      · exact h1
    · have hsec : sortedValue3 hA 0 * sortedValue3 hA 1 ≤ 0 := by
        have : twoCliqueSecondCoefficient a P 0 R ≤ 0 := by
          simp only [twoCliqueSecondCoefficient]
          nlinarith [mul_nonneg hR hP.le]
        rw [h] at hcoef
        nlinarith
      have h1 : sortedValue3 hA 1 ≤ 0 := by
        by_contra hpos
        have := mul_pos htop (not_le.mp hpos)
        linarith
      linarith
  rw [three_spread_sq _ hA, hmid, twoCliqueCompression_trace a P 0 R hP.le le_rfl hR,
    twoCliqueCompression_coeff a P 0 R hP.le le_rfl hR]
  simp only [twoCliqueTrace, twoCliqueSecondCoefficient]
  field_simp
  ring


/-- (D2.1) as a lower bound for `0 ≤ B ≤ P` (§9.1), the case `B = 0` by the one-clique
convention: `D ≥ (c/2)(P - N/c)^2` and `D ≥ 0`. -/
lemma twoCliqueCompression_deficit_lower' (a P B R : ℝ) (ha : 0 < a ∧ a < 1) (hP : 0 < P)
    (hB : 0 ≤ B) (hBP : B ≤ P) (hR : 0 ≤ R) :
    (3 + a) / 2 * (P - (P + B + R) / (3 + a)) ^ 2 ≤
        (4 * (P + B + R) ^ 2 / (3 + a) -
          spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) ^ 2) /
          (1 - a) ∧
      0 ≤ (4 * (P + B + R) ^ 2 / (3 + a) -
          spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) ^ 2) /
          (1 - a) := by
  rcases eq_or_lt_of_le hB with h0 | hpos
  · subst h0
    rw [oneCliqueCompression_deficit a P R ha hP hR]
    have hc : 0 < 3 + a := by linarith [ha.1]
    have hX := sq_nonneg (P - (P + 0 + R) / (3 + a))
    constructor <;> nlinarith
  · exact twoCliqueCompression_deficit_lower a P B R ⟨by linarith [ha.1], ha.2⟩ hpos hBP hR

/-- (D9.1) at a positive-sum maximizer in the two-clique case (§9.1): with cliques `0 ≤ b ≤ q`,
`q ≤ q_P`, `K_b ≤ K_Q` and the replacement's bottom eigenvalue `-1`,
`(q - N/c)^2 ≤ h^2/2` and `(1 + eta) kappa ≤ c h^2/8`, where `h = 1/r`, `c = 3 + a`; also the
combined form `2(1 + eta) kappa + (c/2)(q - N/c)^2 ≤ c h^2/4` used by (D9.3). -/
lemma two_clique_D91_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    0 ≤ b → b ≤ q → q + b ≤ N → cliqueCost eta b ≤ KQ →
    orderedValue (weightedComplement_isHermitian (diagonal ![q, b, 0])
      (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
      (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg (Fin.last 2) = -1 →
    (q - N / (3 + a)) ^ 2 ≤ (1 / r) ^ 2 / 2 ∧
      (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) ≤
        (3 + a) * (1 / r) ^ 2 / 8 ∧
      2 * (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) +
        (3 + a) / 2 * (q - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := by
  intro r eta N z H gH KP KQ hq hqP hb hbq hqbN hKQ hbot
  have hc : 0 < 3 + a := by linarith [ha.1]
  set Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![q, b, 0])
    (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (1 - a) (fun i => Real.sqrt (![q, b, N - q - b] i))).neg.eigenvalues) with hLhat
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  set kappa := (KP - cliqueCost eta q) + (KQ - cliqueCost eta b) with hkappa
  have hD61 := two_clique_D61_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY q b
  obtain ⟨hk0, hD⟩ := hD61 hq hqP hb hqbN hKQ
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
      2 * (1 + eta) * kappa ≤ (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hk0' : 0 ≤ kappa := hk0
  obtain ⟨-, hquarter⟩ := maximizer_deficit_bound hn a ⟨by linarith [ha.1], ha.2⟩ A hA hmax hbottom
  have hquarter' : (3 + a) * ((1 / r) * d) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := hquarter
  have hspread := twoCliqueCompression_spread_of_bottom a q b (N - q - b) ha.2 hq.le hb hbot
  obtain ⟨hlow, hnonneg⟩ := twoCliqueCompression_deficit_lower' a q b (N - q - b) ha hq hb hbq
    (by linarith)
  have hNsum : q + b + (N - q - b) = N := by ring
  rw [hNsum, hspread] at hlow hnonneg
  have hsq : ((1 - a) * (Lhat + 1)) ^ 2 = (1 - a) ^ 2 * (Lhat + 1) ^ 2 := by ring
  rw [hsq] at hlow hnonneg
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  have hk1 : 0 ≤ 2 * (1 + eta) * kappa := by positivity
  refine ⟨?_, by linarith, by linarith⟩
  have hA1 : (3 + a) / 2 * (q - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := by linarith
  by_contra hcon
  have h2 := mul_lt_mul_of_pos_left (not_le.mp hcon) (by linarith : (0 : ℝ) < (3 + a) / 2)
  linarith

/-- (D9.1) at a positive-sum maximizer from the replacement roots themselves (§§6.5, 9.1): the
roots `1 < q ≤ 2` and `0 ≤ b < 1` of the pressure equations exist, and in the two-clique case
`K_b ≤ K_Q` they satisfy `(q - N/c)^2 ≤ h^2/2` and `(1 + eta) kappa ≤ c h^2/8`. -/
lemma positive_maximizer_D91 {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TP := ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KP := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (positiveMask z H) (fun j => if 0 < z j then gH j else 1))
    let KQ := weightedPair (fun _ => 1 / r) 1
      (kernelAction (fun _ => 1 / r) (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∃ q b : ℝ, 1 < q ∧ q ≤ 2 ∧ q ^ 2 / (q - 1) = (TP + TQ) + (1 - a) + (U - TQ) ∧
      0 ≤ b ∧ b < 1 ∧ b ^ 2 / (1 - b) = U - TQ ∧
      (cliqueCost eta b ≤ KQ →
        (q - N / (3 + a)) ^ 2 ≤ (1 / r) ^ 2 / 2 ∧
        (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) ≤
          (3 + a) * (1 / r) ^ 2 / 8 ∧
        2 * (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) +
          (3 + a) / 2 * (q - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4) := by
  intro r eta N z TP TQ U H gH KP KQ
  have hn0 : 0 < n := by omega
  obtain ⟨hsumT, -, q, b, hq1, hq2, hqT, hqP, hqeq, hb0, hb1, hbT, hbeq, hbot⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  refine ⟨q, b, hq1, hq2, hqeq, hb0, hb1, hbeq, fun hKQ => ?_⟩
  have hsumT' : TP + TQ = N := hsumT
  have hvec : (![Real.sqrt q, Real.sqrt b, Real.sqrt (TP + TQ - q - b)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![q, b, N - q - b] i) := by
    funext i
    fin_cases i <;> simp [hsumT']
  rw [hvec] at hbot
  have hqbN : q + b ≤ N := by
    have : q + b ≤ TP + TQ := add_le_add hqT hbT
    linarith
  exact two_clique_D91_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY q b (by linarith)
    hqP hb0 (by linarith) hqbN hKQ hbot

/-- (D9.1) at a zero-sum maximizer (§9.1, zero sum): with two unit cliques,
`(1 - N/c)^2 ≤ h^2/2` and `(1 + eta) kappa ≤ c h^2/8`, `kappa = (K_P - K_1) + (K_Q - K_1)`. -/
lemma zero_sum_D91_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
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
    (1 - N / (3 + a)) ^ 2 ≤ (1 / r) ^ 2 / 2 ∧
      (1 + eta) * ((KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1)) ≤
        (3 + a) * (1 / r) ^ 2 / 8 := by
  intro r eta N H gH KP KQ
  have hb : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨-, -, -, hbot⟩ := zero_sum_maximizer_replacement a ha.2 A hA hbox hmax p hx hbottom hY
  have hvec : (![1, 1, Real.sqrt (n * (1 / r) - 2)] : Fin 3 → ℝ) =
      fun i => Real.sqrt (![(1 : ℝ), 1, N - 2] i) := by
    funext i
    fin_cases i <;> simp [N]
  rw [hvec] at hbot
  obtain ⟨r', L', N', hr', -, h2N, hL', hs, hS, hN', -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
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
  set Lhat := sSup (Set.range (weightedComplement_isHermitian (diagonal ![(1 : ℝ), 1, 0])
    (isHermitian_diagonal_of_self_adjoint ![(1 : ℝ), 1, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (1 - a) (fun i => Real.sqrt (![(1 : ℝ), 1, N - 2] i))).neg.eigenvalues) with hLhat
  set d := integerDistance ((n : ℝ) / (3 + a)) with hd
  set kappa := (KP - cliqueCost eta 1) + (KQ - cliqueCost eta 1) with hkappa
  obtain ⟨hk0, hD⟩ := zero_sum_D61_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
      2 * (1 + eta) * kappa ≤ (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hk0' : 0 ≤ kappa := hk0
  obtain ⟨-, hquarter⟩ := maximizer_deficit_bound hn a ⟨by linarith [ha.1], ha.2⟩ A hA hmax hbottom
  have hquarter' : (3 + a) * ((1 / r) * d) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := hquarter
  have hspread := twoCliqueCompression_spread_of_bottom a 1 1 (N - 2) ha.2 zero_le_one
    zero_le_one hbot
  obtain ⟨hlow, hnonneg⟩ := twoCliqueCompression_deficit_lower a 1 1 (N - 2)
    ⟨by linarith [ha.1], ha.2⟩ one_pos le_rfl (by linarith)
  have hNsum : (1 : ℝ) + 1 + (N - 2) = N := by ring
  rw [hNsum, hspread] at hlow hnonneg
  have hsq : ((1 - a) * (Lhat + 1)) ^ 2 = (1 - a) ^ 2 * (Lhat + 1) ^ 2 := by ring
  rw [hsq] at hlow hnonneg
  obtain ⟨heta, -⟩ := positive_maximizer_eta_small hn a ha A hA hbox hmax p
  have heta' : 0 < eta := heta
  have hk1 : 0 ≤ 2 * (1 + eta) * kappa := by positivity
  constructor
  · have hA1 : (3 + a) / 2 * (1 - N / (3 + a)) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := by linarith
    by_contra hcon
    have h2 := mul_lt_mul_of_pos_left (not_le.mp hcon) (by linarith : (0 : ℝ) < (3 + a) / 2)
    linarith
  · linarith

end NLA.SP08.Proof

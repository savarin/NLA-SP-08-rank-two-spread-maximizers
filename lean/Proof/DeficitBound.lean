/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.TwoCliqueGain
public import Proof.Main

/-! The right side of (D6.1): maximality in the integer-sized problem bounds the normalized
deficit `D(H) = (4N^2/c - beta^2 (L+1)^2)/beta` by `c d_*^2 ≤ c h^2/4` (§6.7), and the
two-clique case of (D6.1) in its final form. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- At a maximizer with negative bottom eigenvalue, write `beta = 1 - a`, `c = 3 + a`,
`r = -λ_min/beta`, `h = 1/r`, `N = n h`, `L = λ_max/(-λ_min)` and `d = dist(n/c, ℤ)`. Then
`D(H) = (4N^2/c - beta^2 (L+1)^2)/beta ≤ c (h d)^2 ≤ c h^2/4` (§6.7). Only maximality against
the integer block matrix is used. -/
lemma maximizer_deficit_bound {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let d := integerDistance ((n : ℝ) / (3 + a))
    (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) ≤ (3 + a) * ((1 / r) * d) ^ 2 ∧
      (3 + a) * ((1 / r) * d) ^ 2 ≤ (3 + a) * (1 / r) ^ 2 / 4 := by
  intro r L N d
  set m := sInf (Set.range hA.eigenvalues) with hmdef
  set M := sSup (Set.range hA.eigenvalues) with hMdef
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hc : 0 < 3 + a := by linarith [ha.1]
  have ht : 0 < -m := neg_pos.mpr hbottom
  have hn0 : 0 < n := by omega
  obtain ⟨k, -, -, hk⟩ := nearest_block_size_exists n hn a ha
  obtain ⟨hB, -, -, hBbox, -, hBeq⟩ := nearest_block_attains_maximum n hn a ha k hk
  have hle := hmax _ hB hBbox
  have hB0 := spread_nonneg hn0 _ hB
  have hsq : maxSpreadSq n a ≤ (M - m) ^ 2 := by
    rw [← hBeq]
    have : spread A hA = M - m := rfl
    rw [← this]
    exact pow_le_pow_left₀ hB0 hle 2
  have hmax' : 4 * (n : ℝ) ^ 2 / (3 + a) - (1 - a) * (3 + a) * d ^ 2 ≤ (M - m) ^ 2 := hsq
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 / 2 := integerDistance_le_half _
  have hr : r = -m / (1 - a) := rfl
  have hL : L = M / -m := rfl
  have hN : N = n * (1 / r) := rfl
  constructor
  · have hdiff : (3 + a) * ((1 / r) * d) ^ 2 -
        (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) =
        (1 - a) * ((1 - a) * (3 + a) * d ^ 2 - 4 * (n : ℝ) ^ 2 / (3 + a) + (M - m) ^ 2) /
          (-m) ^ 2 := by
      have hm : m ≠ 0 := hbottom.ne
      have hb' : 1 - a ≠ 0 := hb.ne'
      have hc' : 3 + a ≠ 0 := hc.ne'
      rw [hN, hr, hL]
      field_simp
      ring
    have hnum : 0 ≤ (1 - a) * ((1 - a) * (3 + a) * d ^ 2 - 4 * (n : ℝ) ^ 2 / (3 + a) +
        (M - m) ^ 2) := mul_nonneg hb.le (by linarith)
    have := div_nonneg hnum (sq_nonneg (-m))
    linarith
  · have hd2 : d ^ 2 ≤ 1 / 4 := by nlinarith
    have hpos : 0 ≤ (3 + a) * (1 / r) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hd2 hpos
    calc (3 + a) * ((1 / r) * d) ^ 2 = (3 + a) * (1 / r) ^ 2 * d ^ 2 := by ring
      _ ≤ (3 + a) * (1 / r) ^ 2 * (1 / 4) := this
      _ = (3 + a) * (1 / r) ^ 2 / 4 := by ring

/-- (D6.1) at a positive-sum maximizer in the two-clique case `K_b ≤ K_Q` (§6.7):
`D(Ĥ) + 2(1+eta) kappa ≤ D(H) ≤ c d_*^2`, where `D(Ĥ) = (4N^2/c - beta^2 (L̂+1)^2)/beta` for the
replacement by cliques of masses `q ≤ q_P`, `b` and independent mass `N - q - b`, and
`kappa = (K_P - K_q) + (K_Q - K_b) ≥ 0`. No maximality over real masses is assumed. -/
lemma two_clique_D61_at_maximizer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) (q b : ℝ) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let N := (n : ℝ) * (1 / r)
    let d := integerDistance ((n : ℝ) / (3 + a))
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
      (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) +
          2 * (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) ≤
        (3 + a) * ((1 / r) * d) ^ 2 := by
  intro r eta N d z H gH KP KQ Lhat hq hqP hb0 hqbN hKQ
  have hgain := two_clique_gain_at_maximizer hn a ha A hA hbox hmax p hx hbottom hY q b
  obtain ⟨hk0, hgain⟩ := hgain hq hqP hb0 hqbN hKQ
  obtain ⟨hD, -⟩ := maximizer_deficit_bound hn a ⟨by linarith [ha.1], ha.2⟩ A hA hmax hbottom
  refine ⟨hk0, ?_⟩
  set L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues) with hLdef
  have hb : (1 - a) ≠ 0 := by linarith [ha.2]
  have hid : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (Lhat + 1) ^ 2) / (1 - a) =
      (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) -
        (1 - a) * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := by
    field_simp
    ring
  have hD' : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) ≤
      (3 + a) * ((1 / r) * d) ^ 2 := hD
  have hgain' : 2 * (1 + eta) * ((KP - cliqueCost eta q) + (KQ - cliqueCost eta b)) ≤
      (1 - a) * ((Lhat + 1) ^ 2 - (L + 1) ^ 2) := hgain
  rw [hid]
  linarith

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockCompressions
public import Proof.PlaneInterlacing

/-! The actual two-clique spectrum, including equal cliques and zero isolate mass (§2.1). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma twoCliqueCompression_extreme_signs (a P B R : ℝ) (ha : -1 < a ∧ a < 1)
    (hP : 0 < P) (hB : 0 < B) (_hR : 0 ≤ R) :
    0 < sortedValue3 (twoCliqueCompression_isHermitian a P B R) 0 ∧
      sortedValue3 (twoCliqueCompression_isHermitian a P B R) 2 < 0 := by
  have htest (s : ℝ) :
      (![Real.sqrt B, s * Real.sqrt P, 0] : Fin 3 → ℝ) ⬝ᵥ
        (twoCliqueCompression a P B R *ᵥ ![Real.sqrt B, s * Real.sqrt P, 0]) =
        P * B * ((1 + s) ^ 2 - (1 - a) * (1 + s ^ 2)) := by
    rw [twoCliqueCompression_quadratic a P B R hP.le hB.le]
    norm_num
    ring_nf
    rw [Real.sq_sqrt hP.le, Real.sq_sqrt hB.le]
    ring
  constructor
  · apply top_positive_of_quadratic _ _ ![Real.sqrt B, Real.sqrt P, 0]
    have ht := htest 1
    norm_num only [one_mul, one_pow, neg_one_mul, neg_one_sq,
      add_neg_cancel, zero_pow] at ht
    rw [ht]
    have hpos := mul_pos (mul_pos hP hB) (by linarith [ha.1] : 0 < 4 - (1 - a) * 2)
    exact hpos
  · apply bottom_negative_of_quadratic _ _ ![Real.sqrt B, -Real.sqrt P, 0]
    have ht := htest (-1)
    norm_num only [one_mul, one_pow, neg_one_mul, neg_one_sq,
      add_neg_cancel, zero_pow] at ht
    rw [ht]
    exact mul_neg_of_pos_of_neg (mul_pos hP hB) (by linarith [ha.2])

lemma twoCliqueCompression_middle_nonpos (a P B R : ℝ) (ha : -1 < a ∧ a < 1)
    (hP : 0 < P) (hB : 0 < B) (hR : 0 ≤ R) :
    sortedValue3 (twoCliqueCompression_isHermitian a P B R) 1 ≤ 0 := by
  have hs := twoCliqueCompression_extreme_signs a P B R ha hP hB hR
  have hd := twoCliqueCompression_det a P B R hP.le hB.le hR
  have hp := three_det _ (twoCliqueCompression_isHermitian a P B R)
  by_contra hm
  have hneg := mul_neg_of_pos_of_neg (mul_pos hs.1 (lt_of_not_ge hm)) hs.2
  have hnonneg : 0 ≤ (1 - a) ^ 2 * P * B * R := by positivity
  linarith

lemma twoCliqueCompression_bottom_lower (a P B R : ℝ) (ha : a < 1)
    (hP : 0 < P) (hB : 0 < B) (hPB : B ≤ P) :
    -(1 - a) * P ≤ sortedValue3 (twoCliqueCompression_isHermitian a P B R) 2 := by
  apply ordered_value_ge_of_quadratic
  intro v
  rw [twoCliqueCompression_quadratic a P B R hP.le hB.le, norm_three]
  have h1 := mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hPB)) (sq_nonneg (v 1))
  have h2 := mul_nonneg (by positivity : 0 ≤ (1 - a) * P) (sq_nonneg (v 2))
  nlinarith [sq_nonneg (Real.sqrt P * v 0 + Real.sqrt B * v 1 + Real.sqrt R * v 2)]

lemma twoCliqueCompression_middle_lower (a P B R : ℝ) (ha : a < 1)
    (hP : 0 < P) (hB : 0 < B) :
    -(1 - a) * B ≤ sortedValue3 (twoCliqueCompression_isHermitian a P B R) 1 := by
  apply middle_ge_of_plane_lower _ _ 0
  intro v hv
  rw [twoCliqueCompression_quadratic a P B R hP.le hB.le, norm_three, hv]
  have hterm := mul_nonneg (by positivity : 0 ≤ (1 - a) * B) (sq_nonneg (v 2))
  nlinarith [sq_nonneg (Real.sqrt P * 0 + Real.sqrt B * v 1 + Real.sqrt R * v 2)]

lemma twoCliqueCompression_middle_strict (a P B R : ℝ) (ha : -1 < a ∧ a < 1)
    (hP : 0 < P) (hB : 0 < B) (hPB : B ≤ P) (hR : 0 ≤ R) :
    -(1 - a) * B < sortedValue3 (twoCliqueCompression_isHermitian a P B R) 1 := by
  have hl := twoCliqueCompression_middle_lower a P B R ha.2 hP hB
  refine lt_of_le_of_ne hl ?_
  intro heq
  have hroot := three_root _ (twoCliqueCompression_isHermitian a P B R) 1
  rw [← heq, twoCliqueCompression_eval a P B R hP.le hB.le hR] at hroot
  have heval : (1 - a) ^ 2 * B ^ 2 * (P - B) = 0 := by nlinarith [hroot]
  have hbeta : 0 < 1 - a := by linarith [ha.2]
  have hfactor : (1 - a) ^ 2 * B ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hPeq : P = B := sub_eq_zero.mp ((mul_eq_zero.mp heval).resolve_left hfactor)
  subst P
  have hbottom := twoCliqueCompression_bottom_lower a B B R ha.2 hB hB le_rfl
  have horder := sortedValue3_antitone (twoCliqueCompression_isHermitian a B B R)
    (by decide : (1 : Fin 3) ≤ 2)
  have hbot : sortedValue3 (twoCliqueCompression_isHermitian a B B R) 2 = -(1 - a) * B :=
    le_antisymm (by linarith) hbottom
  have ht := three_trace _ (twoCliqueCompression_isHermitian a B B R)
  rw [twoCliqueCompression_trace a B B R hB.le hB.le hR, ← heq, hbot] at ht
  have htop : sortedValue3 (twoCliqueCompression_isHermitian a B B R) 0 = 2 * B + R := by
    dsimp [twoCliqueTrace] at ht
    linarith
  have hd := three_det _ (twoCliqueCompression_isHermitian a B B R)
  rw [twoCliqueCompression_det a B B R hB.le hB.le hR, htop, ← heq, hbot] at hd
  have hzero : ((1 - a) ^ 2 * B ^ 2) * (2 * B) = 0 := by nlinarith [hd]
  exact (mul_ne_zero hfactor (by positivity)) hzero

noncomputable def twoCliqueMiddle (a P B R : ℝ) : ℝ :=
  -sortedValue3 (twoCliqueCompression_isHermitian a P B R) 1 / (1 - a)

lemma twoCliqueMiddle_eigenvalue (a P B R : ℝ) (ha : a < 1) :
    sortedValue3 (twoCliqueCompression_isHermitian a P B R) 1 =
      -(1 - a) * twoCliqueMiddle a P B R := by
  dsimp [twoCliqueMiddle]
  field_simp [ne_of_gt (show 0 < 1 - a by linarith)]

lemma twoCliqueMiddle_bounds (a P B R : ℝ) (ha : -1 < a ∧ a < 1)
    (hP : 0 < P) (hB : 0 < B) (hPB : B ≤ P) (hR : 0 ≤ R) :
    0 ≤ twoCliqueMiddle a P B R ∧ twoCliqueMiddle a P B R < B := by
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hn := twoCliqueCompression_middle_nonpos a P B R ha hP hB hR
  have hs := twoCliqueCompression_middle_strict a P B R ha hP hB hPB hR
  rw [twoCliqueMiddle_eigenvalue a P B R ha.2] at hn hs
  constructor <;> nlinarith

lemma twoCliqueMiddle_secular (a P B R : ℝ) (ha : -1 < a ∧ a < 1)
    (hP : 0 < P) (hB : 0 < B) (hPB : B ≤ P) (hR : 0 ≤ R) :
    P + B + R = P + B + (1 + a) * twoCliqueMiddle a P B R +
      twoCliqueMiddle a P B R ^ 2 / (P - twoCliqueMiddle a P B R) +
      twoCliqueMiddle a P B R ^ 2 / (B - twoCliqueMiddle a P B R) := by
  let m := twoCliqueMiddle a P B R
  have hm := twoCliqueMiddle_bounds a P B R ha hP hB hPB hR
  have hU : P - m ≠ 0 := by dsimp [m]; linarith [hm.2]
  have hV : B - m ≠ 0 := by dsimp [m]; linarith [hm.2]
  have hb : (1 - a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ha.2])
  have hroot := three_root _ (twoCliqueCompression_isHermitian a P B R) 1
  rw [twoCliqueMiddle_eigenvalue a P B R ha.2,
    twoCliqueCompression_eval a P B R hP.le hB.le hR] at hroot
  change -(1 - a) * m * (-(1 - a) * m + (1 - a) * P) *
    (-(1 - a) * m + (1 - a) * B) -
    P * (-(1 - a) * m) * (-(1 - a) * m + (1 - a) * B) -
    B * (-(1 - a) * m) * (-(1 - a) * m + (1 - a) * P) -
    R * (-(1 - a) * m + (1 - a) * P) * (-(1 - a) * m + (1 - a) * B) = 0 at hroot
  have heq : (1 - a) ^ 2 *
      ((R - (1 + a) * m) * (P - m) * (B - m) - m ^ 2 * (P + B - 2 * m)) = 0 := by
    nlinarith [hroot]
  have hrel := (mul_eq_zero.mp heq).resolve_left hb
  change P + B + R = P + B + (1 + a) * m + m ^ 2 / (P - m) + m ^ 2 / (B - m)
  field_simp [hU, hV]
  nlinarith [hrel]

lemma twoCliqueCompression_deficit (a P B R : ℝ) (ha : -1 < a ∧ a < 1)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    (4 * (P + B + R) ^ 2 / (3 + a) -
      spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) ^ 2) /
        (1 - a) = twoCliqueDeficit (P + B + R) P B (twoCliqueMiddle a P B R) (1 - a) := by
  rw [three_spread_sq, twoCliqueCompression_trace a P B R hP hB hR,
    twoCliqueCompression_coeff a P B R hP hB hR, twoCliqueMiddle_eigenvalue a P B R ha.2]
  dsimp [twoCliqueDeficit, twoCliqueTrace, twoCliqueSecondCoefficient]
  have hc : 3 + a ≠ 0 := by linarith [ha.1]
  have hc' : 4 - (1 - a) ≠ 0 := by linarith [ha.1]
  have hb : 1 - a ≠ 0 := by linarith [ha.2]
  field_simp [hc, hc', hb]
  ring

lemma twoCliqueCompression_integer_strict (a : ℝ) (ha : -1 < a ∧ a < 1)
    (P B R : ℕ) (hP : 0 < P) (hB : 0 < B) (hPB : B ≤ P) :
    spread (twoCliqueCompression a P B R) (twoCliqueCompression_isHermitian a P B R) ^ 2 <
      maxSpreadSq (P + B + R) a := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hPB' : (B : ℝ) ≤ P := by exact_mod_cast hPB
  have hm := twoCliqueMiddle_bounds a P B R ha hP' hB' hPB' (Nat.cast_nonneg R)
  have hN := twoCliqueMiddle_secular a P B R ha hP' hB' hPB' (Nat.cast_nonneg R)
  have hl := two_integer_cliques_strict_loss (1 - a) (by constructor <;> linarith [ha.1, ha.2])
    (P + B + R) P B (twoCliqueMiddle a P B R) (by linarith [hm.2]) hm.2
    (by simpa only [Nat.cast_add, show 2 - (1 - a) = 1 + a by ring] using hN)
  simp only [Nat.cast_add] at hl
  rw [← twoCliqueCompression_deficit a P B R ha hP'.le hB'.le (Nat.cast_nonneg R)] at hl
  have hb : 0 < 1 - a := by linarith [ha.2]
  have hc : 4 - (1 - a) = 3 + a := by ring
  rw [hc] at hl
  have hmul := (lt_div_iff₀ hb).mp hl
  dsimp [maxSpreadSq]
  push_cast
  nlinarith [hmul]

end NLA.SP08.Proof

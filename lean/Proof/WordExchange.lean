/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PerronRemainder

/-! Finite run updates and the exact two-boundary crossing numerator (§§7.1, 7.3–7.4).

Endpoint existence and selection for the full word-exchange theorem remain separate.
-/

@[expose] public section

namespace NLA.SP08.Proof

inductive RunKind where
  | isolate
  | universal
  deriving DecidableEq

noncomputable def runValue (kind : RunKind) (t z y : ℝ) : ℝ :=
  match kind with
  | .isolate => y + z * t
  | .universal => y / (1 - z * t * y)

def RunFeasible (kind : RunKind) (t z y : ℝ) : Prop :=
  kind = .isolate ∨ 0 < 1 - z * t * y

noncomputable def wordValue : List (RunKind × ℝ) → ℝ → ℝ → ℝ
  | [], _, y => y
  | (kind, t) :: runs, z, y => wordValue runs z (runValue kind t z y)

def WordFeasible : List (RunKind × ℝ) → ℝ → ℝ → Prop
  | [], _, _ => True
  | (kind, t) :: runs, z, y =>
      RunFeasible kind t z y ∧ WordFeasible runs z (runValue kind t z y)

lemma runValue_mono (kind : RunKind) (t z x y : ℝ) (hxy : x ≤ y)
    (hx : RunFeasible kind t z x) (hy : RunFeasible kind t z y) :
    runValue kind t z x ≤ runValue kind t z y := by
  cases kind with
  | isolate =>
      change x + z * t ≤ y + z * t
      linarith
  | universal =>
      have hx' : 0 < 1 - z * t * x := hx.resolve_left (by decide)
      have hy' : 0 < 1 - z * t * y := hy.resolve_left (by decide)
      apply (div_le_div_iff₀ hx' hy').mpr
      nlinarith

lemma wordValue_mono (runs : List (RunKind × ℝ)) (z x y : ℝ) (hxy : x ≤ y)
    (hx : WordFeasible runs z x) (hy : WordFeasible runs z y) :
    wordValue runs z x ≤ wordValue runs z y := by
  induction runs generalizing x y with
  | nil => exact hxy
  | cons r runs ih =>
      rcases r with ⟨kind, t⟩
      exact ih _ _ (runValue_mono kind t z x y hxy hx.1 hy.1) hx.2 hy.2

lemma universal_run_equation (t z S : ℝ) (hden : 1 - z * t * (1 + z * S) ≠ 0) :
    let w := (1 + z * S) / (1 - z * t * (1 + z * S))
    w = (1 + z * t * w) * (1 + z * S) ∧
      1 + z * ((1 + z * t * w) * S + t * w) = w := by
  dsimp only
  let w := (1 + z * S) / (1 - z * t * (1 + z * S))
  change w = (1 + z * t * w) * (1 + z * S) ∧
    1 + z * ((1 + z * t * w) * S + t * w) = w
  have hweq : w = (1 + z * t * w) * (1 + z * S) := by
    dsimp [w]
    have hn : 1 - z * t * (1 + z * S) = 1 - z * t - z ^ 2 * S * t := by ring
    have hden' : 1 - z * t - z ^ 2 * S * t ≠ 0 := by rwa [hn] at hden
    rw [hn]
    field_simp [hden']
    ring
  refine ⟨hweq, ?_⟩
  calc
    _ = (1 + z * t * w) * (1 + z * S) := by ring
    _ = w := hweq.symm

noncomputable def joinRunF (z a u : ℝ) : ℝ :=
  u * (u + 2 * a + z * a * (u + a)) / (1 - z * u - z ^ 2 * u * a)

lemma join_run_resolvent (z a u : ℝ) (hden : 1 - z * u - z ^ 2 * u * a ≠ 0) :
    runValue .universal u z (runValue .isolate a z 1) - 1 - z * (a + u) =
      z ^ 2 * joinRunF z a u := by
  dsimp [runValue, joinRunF]
  have hden' : 1 - z * u * (1 + z * a) ≠ 0 := by
    convert hden using 1; ring
  rw [show 1 - z * u * (1 + z * a) = 1 - z * u - z ^ 2 * u * a by ring]
  have hden'' : 1 - z * u - z ^ 2 * a * u ≠ 0 := by
    convert hden using 1; ring
  ring_nf
  field_simp [hden'']
  ring

noncomputable def crossingNumerator (a u b v w : ℝ) : ℝ :=
  u * (1 + w * a) + v * (1 + w * b) - w * u * v * (1 + w * a) * (1 + w * b)

noncomputable def crossingH (a u b v w : ℝ) : ℝ :=
  crossingNumerator a u b v w / (a + b + w * a * b)

lemma crossing_subtraction (a u b v w1 w2 : ℝ) :
    crossingNumerator a u b v w2 * (a + b + w1 * a * b) -
      crossingNumerator a u b v w1 * (a + b + w2 * a * b) =
      (w2 - w1) * (a ^ 2 * u + b ^ 2 * v - u * v *
        ((a + b) + (a + b) ^ 2 * (w1 + w2) +
          (a + b) * (a * b) * (w1 + w2) ^ 2 +
          (a * b) ^ 2 * w1 * w2 * (w1 + w2))) := by
  dsimp [crossingNumerator]
  ring

noncomputable def crossingZ (epsilon eta a u b v : ℝ) : ℝ :=
  (a + b) * (1 + epsilon * (1 - eta) * a) * (1 + epsilon * (1 - eta) * b) -
    epsilon * eta * (1 - eta) * a ^ 2 * b ^ 2 - a ^ 2 / v - b ^ 2 / u

lemma crossing_sign_identity (epsilon eta a u b v : ℝ) (he : epsilon ^ 2 = 1)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    epsilon * (crossingNumerator a u b v (-epsilon * eta) * (a + b + epsilon * a * b) -
      crossingNumerator a u b v epsilon * (a + b - epsilon * eta * a * b)) =
      (1 + eta) * u * v * crossingZ epsilon eta a u b v := by
  rw [show a + b - epsilon * eta * a * b = a + b + (-epsilon * eta) * a * b by ring,
    crossing_subtraction]
  dsimp [crossingZ]
  field_simp [hu, hv]
  have he3 : epsilon ^ 3 = epsilon := by calc
    _ = epsilon ^ 2 * epsilon := by ring
    _ = epsilon := by rw [he]; ring
  have he4 : epsilon ^ 4 = 1 := by calc
    _ = (epsilon ^ 2) ^ 2 := by ring
    _ = 1 := by rw [he]; norm_num
  have he5 : epsilon ^ 5 = epsilon := by calc
    _ = epsilon ^ 4 * epsilon := by ring
    _ = epsilon := by rw [he4]; ring
  ring_nf
  rw [he, he3, he4, he5]
  ring

lemma crossingH_sign (a u b v w1 w2 : ℝ)
    (h1 : 0 < a + b + w1 * a * b) (h2 : 0 < a + b + w2 * a * b) :
    0 ≤ crossingH a u b v w2 - crossingH a u b v w1 ↔
      0 ≤ crossingNumerator a u b v w2 * (a + b + w1 * a * b) -
        crossingNumerator a u b v w1 * (a + b + w2 * a * b) := by
  dsimp [crossingH]
  rw [sub_nonneg, sub_nonneg, div_le_div_iff₀ h1 h2]

lemma crossingZ_UIU_negative (eta a u b v : ℝ) (heta : 0 < eta ∧ eta < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (_hu : 0 < u) (_hv : 0 < v)
    (hrecip : 1 / a - (1 - eta) < 1 / u) (hvu : 1 / u ≤ 1 / v) :
    crossingZ (-1) eta a u b v < 0 := by
  let k := 1 - eta
  have hk : 0 < k := by dsimp [k]; linarith [heta.2]
  have hk1 : k < 1 := by dsimp [k]; linarith [heta.1]
  have hb0 : 0 < b := lt_trans ha hab
  have ha1 : a < 1 := lt_trans hab hb
  have hcoef : eta < 1 - k * a := by
    have hp := mul_pos hk (sub_pos.mpr ha1)
    dsimp [k] at hp ⊢
    nlinarith
  have hterm : 0 < k * b * (a + b) := by positivity
  have hfrac : 0 ≤ b * (b - a) / a := by positivity
  have hgap : a ^ 2 * b < a + b := by
    have hs : a ^ 2 < 1 := by nlinarith
    have hm := mul_lt_mul_of_pos_right hs hb0
    linarith
  have hbase : eta * k * a ^ 2 * b ^ 2 <
      (1 - k * a) * (b * (b - a) / a + k * b * (a + b)) := by
    calc
      _ < eta * k * b * (a + b) := by
        have hm := mul_lt_mul_of_pos_left hgap (mul_pos (mul_pos heta.1 hk) hb0)
        nlinarith [hm]
      _ < (1 - k * a) * (k * b * (a + b)) := by
        have hm := mul_lt_mul_of_pos_right hcoef hterm
        nlinarith [hm]
      _ ≤ _ := by nlinarith [mul_nonneg (le_trans heta.1.le hcoef.le) hfrac]
  have hid : (a ^ 2 + b ^ 2) * (1 / a - k) - (a + b) * (1 - k * a) * (1 - k * b) =
      (1 - k * a) * (b * (b - a) / a + k * b * (a + b)) := by
    field_simp [ha.ne']
    ring
  have h1 := mul_lt_mul_of_pos_left hrecip (show 0 < a ^ 2 + b ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hvu (sq_nonneg a)
  have hcost : (a ^ 2 + b ^ 2) * (1 / a - k) < a ^ 2 / v + b ^ 2 / u := by
    dsimp [k]
    simp only [div_eq_mul_inv, one_mul] at h1 h2 ⊢
    nlinarith [h1, h2]
  dsimp [crossingZ]
  change (a + b) * (1 + -1 * k * a) * (1 + -1 * k * b) -
    -1 * eta * k * a ^ 2 * b ^ 2 - a ^ 2 / v - b ^ 2 / u < 0
  nlinarith [hid, hbase, hcost]

lemma crossingZ_IUI_negative (eta a u b v : ℝ) (heta : 0 < eta ∧ eta < 1)
    (ha : 0 < a) (hab : a < b) (_hu : 0 < u) (_hv : 0 < v)
    (hrecip : (1 + (1 - eta) * a) ^ 2 / a < 1 / u)
    (hvu : 1 / u + b - a ≤ 1 / v) :
    crossingZ 1 eta a u b v < 0 := by
  let k := 1 - eta
  let C := 1 + k * a
  have hk : 0 < k := by dsimp [k]; linarith [heta.2]
  have hk1 : k < 1 := by dsimp [k]; linarith [heta.1]
  have hb : 0 < b := lt_trans ha hab
  have hC : 0 < C := by dsimp [C]; positivity
  have hratio : 1 < b / a := (one_lt_div ha).mpr hab
  have hbracket : 0 < C * (b / a - k * a) + a ^ 2 := by
    have hstep := mul_lt_mul_of_pos_left hratio hC
    have hid : C * (1 - k * a) + a ^ 2 = 1 + (1 - k ^ 2) * a ^ 2 := by
      dsimp [C]
      ring
    have hprod : 0 ≤ (1 - k ^ 2) * a ^ 2 := by
      apply mul_nonneg _ (sq_nonneg a)
      nlinarith
    nlinarith
  have hpositive := mul_pos (sub_pos.mpr hab) hbracket
  have hid : (a ^ 2 + b ^ 2) * C ^ 2 / a + a ^ 2 * (b - a) -
      (a + b) * C * (1 + k * b) =
        (b - a) * (C * (b / a - k * a) + a ^ 2) := by
    dsimp [C]
    field_simp [ha.ne']
    ring
  have h2 := mul_le_mul_of_nonneg_left hvu (sq_nonneg a)
  have hcost : (a + b) * C * (1 + k * b) < a ^ 2 / v + b ^ 2 / u := by
    change (C ^ 2 / a < 1 / u) at hrecip
    have h1' := mul_lt_mul_of_pos_left hrecip (show 0 < a ^ 2 + b ^ 2 by positivity)
    simp only [div_eq_mul_inv, one_mul] at h1' h2 hid hpositive ⊢
    nlinarith [h1', h2, hpositive, hid]
  have hquartic : 0 ≤ eta * k * a ^ 2 * b ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg heta.1.le hk.le) (sq_nonneg a)) (sq_nonneg b)
  dsimp [crossingZ]
  change (a + b) * (1 + 1 * k * a) * (1 + 1 * k * b) -
    1 * eta * k * a ^ 2 * b ^ 2 - a ^ 2 / v - b ^ 2 / u < 0
  dsimp [C] at hcost
  nlinarith [hcost, hquartic]

end NLA.SP08.Proof

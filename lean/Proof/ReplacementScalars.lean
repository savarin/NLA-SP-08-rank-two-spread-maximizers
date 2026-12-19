/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CliquePressure
public import Proof.ExchangePressure

/-! The scalar steps of the positive-sum replacement (§6.5): the pressure sum, the clique size `b`
of the negative side, and the resolvent mass of the replacement. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- `T_P+B_0 ≥ p_0+p_0/(p_0-1) = p_0^2/(p_0-1) ≥ 4`, with `p_0=B_0/(B_0-1)`. -/
lemma pressure_sum_lower (TP B0 : ℝ) (hB : 1 < B0) (hT : B0 / (B0 - 1) ≤ TP) :
    (B0 / (B0 - 1)) ^ 2 / (B0 / (B0 - 1) - 1) ≤ TP + B0 ∧ 4 ≤ TP + B0 := by
  have hB1 : 0 < B0 - 1 := sub_pos.mpr hB
  have hp0 : (B0 / (B0 - 1)) ^ 2 / (B0 / (B0 - 1) - 1) = B0 / (B0 - 1) + B0 := by
    field_simp
    ring
  refine ⟨by rw [hp0]; linarith, ?_⟩
  have hfour : 4 ≤ B0 / (B0 - 1) + B0 := by
    rw [div_add' _ _ _ hB1.ne', le_div_iff₀ hB1]
    nlinarith [sq_nonneg (B0 - 2)]
  linarith

/-- Every `G ≥ 0` is the clique cost `b^2/(1-b)` of a unique `0 ≤ b < 1`. -/
lemma negative_clique_size_exists (G : ℝ) (hG : 0 ≤ G) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ b ^ 2 / (1 - b) = G := by
  set s := Real.sqrt (G ^ 2 + 4 * G)
  have hs : s ^ 2 = G ^ 2 + 4 * G := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : G ≤ s := by nlinarith
  have hs2 : s < G + 2 := by nlinarith
  refine ⟨(s - G) / 2, by linarith, by linarith, ?_⟩
  rw [div_eq_iff (by linarith)]
  nlinarith

lemma negative_clique_size_unique (b c G : ℝ) (hb : 0 ≤ b ∧ b < 1) (hc : 0 ≤ c ∧ c < 1)
    (hbG : b ^ 2 / (1 - b) = G) (hcG : c ^ 2 / (1 - c) = G) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · have := clique_pressure_strict_mono b c hb.1 h hc.2
    linarith
  · exact h
  · have := clique_pressure_strict_mono c b hc.1 h hb.2
    linarith

/-- `T_Q ≥ b`: immediate if `T_Q ≥ 1`, and otherwise from `G_Q ≤ G_{T_Q}`. -/
lemma negative_mass_ge_clique_size (b t G : ℝ) (hb : 0 ≤ b ∧ b < 1)
    (hbG : b ^ 2 / (1 - b) = G) (ht : 0 ≤ t) (hcmp : t < 1 → G ≤ t ^ 2 / (1 - t)) : b ≤ t := by
  by_cases h1 : 1 ≤ t
  · linarith [hb.2]
  · push Not at h1
    by_contra hlt
    push Not at hlt
    have := clique_pressure_strict_mono t b ht hlt hb.2
    linarith [hcmp h1]

/-- A clique of mass `p ≠ 1` has constant resolvent solution `1/(1-p)`. -/
lemma clique_resolvent_constant {n : ℕ} (w : Fin n → ℝ) (hp : ∑ i, w i ≠ 1) (i : Fin n) :
    (1 / (1 - ∑ j, w j)) - kernelAction w (fun _ _ => 1) (fun _ => 1 / (1 - ∑ j, w j)) i = 1 := by
  have hne : 1 - ∑ j, w j ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hk : kernelAction w (fun _ _ => (1 : ℝ)) (fun _ => 1 / (1 - ∑ j, w j)) i =
      (∑ j, w j) * (1 / (1 - ∑ j, w j)) := by
    simp only [kernelAction, one_mul, Finset.sum_mul]
  rw [hk]
  field_simp

/-- The resolvent mass of the replacement: clique `p/(1-p)`, isolates `N-p-T`, and the negative
side `T+G` add up to `-beta` exactly when `p^2/(p-1)=N+beta+G`. -/
lemma replacement_resolvent_mass (N beta G T p : ℝ) (hp : 1 < p)
    (hpressure : p ^ 2 / (p - 1) = N + beta + G) :
    p / (1 - p) + (N - p - T) + (T + G) = -beta := by
  have h1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have h2 : 1 - p ≠ 0 := by intro h; apply h1; linarith
  have hq : p / (1 - p) = p - p ^ 2 / (p - 1) := by
    field_simp
    ring
  rw [hq, hpressure]
  ring

end NLA.SP08.Proof

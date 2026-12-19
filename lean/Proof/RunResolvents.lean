/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WordExchange
public import Proof.PerronNormalization

/-! The isolated/universal scalar updates come from actual weighted kernel equations (§7.1). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

def extendMass {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ := Fin.cons t w

def extendKernel {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Fin.cons (fun _ => c) (fun i => Fin.cons c (D i))

lemma extendKernel_isHermitian {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D.IsHermitian) (c : ℝ) : (extendKernel D c).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  change extendKernel D c j i = extendKernel D c i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · have h := congrFun (congrFun hD.eq i) j
      simpa only [extendKernel, Fin.cons_succ, Matrix.conjTranspose_apply, star_trivial] using h

lemma kernelAction_extend_zero {n : ℕ} (w : Fin n → ℝ) (t c : ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin (n + 1) → ℝ) :
    kernelAction (extendMass w t) (extendKernel D c) g 0 =
      c * (t * g 0 + weightedPair w 1 (fun j => g j.succ)) := by
  simp only [kernelAction, Fin.sum_univ_succ, extendMass, extendKernel,
    Fin.cons_zero, Fin.cons_succ, weightedPair, Pi.one_apply, mul_one]
  have hsum : (∑ j, w j * (c * g j.succ)) = c * ∑ j, w j * g j.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

lemma kernelAction_extend_succ {n : ℕ} (w : Fin n → ℝ) (t c : ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin (n + 1) → ℝ) (i : Fin n) :
    kernelAction (extendMass w t) (extendKernel D c) g i.succ =
      c * t * g 0 + kernelAction w D (fun j => g j.succ) i := by
  simp only [kernelAction, Fin.sum_univ_succ, extendMass, extendKernel,
    Fin.cons_zero, Fin.cons_succ]
  ring

lemma weightedPair_extend_mean {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (g : Fin (n + 1) → ℝ) :
    weightedPair (extendMass w t) 1 g = t * g 0 + weightedPair w 1 (fun j => g j.succ) := by
  simp only [weightedPair, Fin.sum_univ_succ, extendMass, Fin.cons_zero, Fin.cons_succ,
    Pi.one_apply, mul_one]

lemma isolated_run_resolvent {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (t z : ℝ) (g : Fin n → ℝ) (heq : ∀ i, g i - z * kernelAction w D g i = 1) :
    (∀ i : Fin (n + 1), (Fin.cons (1 : ℝ) g : Fin (n + 1) → ℝ) i - z *
      kernelAction (extendMass w t) (extendKernel D 0) (Fin.cons (1 : ℝ) g) i = 1) ∧
    1 + z * weightedPair (extendMass w t) 1 (Fin.cons (1 : ℝ) g) =
      runValue .isolate t z (1 + z * weightedPair w 1 g) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [kernelAction_extend_zero]
      simp only [Fin.cons_zero, zero_mul, mul_zero, sub_zero]
    · rw [kernelAction_extend_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add] using heq i
  · rw [weightedPair_extend_mean]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one, runValue]
    ring

lemma universal_run_resolvent {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (t z : ℝ) (g : Fin n → ℝ) (heq : ∀ i, g i - z * kernelAction w D g i = 1)
    (hden : 1 - z * t * (1 + z * weightedPair w 1 g) ≠ 0) :
    let Y := runValue .universal t z (1 + z * weightedPair w 1 g)
    let gnew := Fin.cons Y ((1 + z * t * Y) • g)
    (∀ i, gnew i - z * kernelAction (extendMass w t) (extendKernel D 1) gnew i = 1) ∧
      1 + z * weightedPair (extendMass w t) 1 gnew = Y := by
  dsimp only
  let Y := runValue .universal t z (1 + z * weightedPair w 1 g)
  let scale := 1 + z * t * Y
  have hupdate := universal_run_equation t z (weightedPair w 1 g) hden
  change Y = scale * (1 + z * weightedPair w 1 g) ∧
    1 + z * (scale * weightedPair w 1 g + t * Y) = Y at hupdate
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [kernelAction_extend_zero]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul, weightedPair_smul_right]
      change Y - z * (t * Y + scale * weightedPair w 1 g) = 1
      nlinarith [hupdate.2]
    · rw [kernelAction_extend_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
      change scale * g i - z * (t * Y + kernelAction w D (scale • g) i) = 1
      rw [kernelAction_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hscaled := congrArg (fun v : ℝ => scale * v) (heq i)
      have hscale : scale - z * t * Y = 1 := by dsimp [scale]; ring
      nlinarith [hscaled, hscale]
  · rw [weightedPair_extend_mean]
    simp only [Fin.cons_zero, Fin.cons_succ, weightedPair_smul_right]
    change 1 + z * (t * Y + scale * weightedPair w 1 g) = Y
    nlinarith [hupdate.2]

end NLA.SP08.Proof

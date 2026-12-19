/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PositiveSumCosts

/-! The cost of the whole graph at a positive-branch maximizer and its split into the two sign
sides (§§6.4–6.6): `K_H = L(N - beta L)` and `K_H = K_P + K_Q`, both at the global resolvent. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- With no zero coordinates and no edges across the sign cut, the positive mask acting on the
restriction of `f` (padded with `1`) agrees with `H` acting on `f` at positive coordinates. -/
lemma positiveMask_kernel_restrict {n : ℕ} (w z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (hzne : ∀ j, z j ≠ 0) (hcut : ∀ i j, z i * z j < 0 → H i j = 0)
    (i : Fin n) (hi : 0 < z i) :
    kernelAction w (positiveMask z H) (fun j => if 0 < z j then f j else 1) i =
      kernelAction w H f i := by
  simp only [kernelAction]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < z j
  · simp only [positiveMask, hi, hj, and_self, ite_true]
  · have hzj : z j < 0 := lt_of_le_of_ne (not_lt.mp hj) (hzne j)
    simp only [positiveMask, hj, and_false, ite_false, hcut i j (mul_neg_of_pos_of_neg hi hzj),
      zero_mul, mul_zero]

/-- The negative-side counterpart of `positiveMask_kernel_restrict`. -/
lemma negativeMask_kernel_restrict {n : ℕ} (w z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (hzne : ∀ j, z j ≠ 0) (hcut : ∀ i j, z i * z j < 0 → H i j = 0)
    (i : Fin n) (hi : z i < 0) :
    kernelAction w (negativeMask z H) (fun j => if z j < 0 then f j else 1) i =
      kernelAction w H f i := by
  simp only [kernelAction]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : z j < 0
  · simp only [negativeMask, hi, hj, and_self, ite_true]
  · have hzj : 0 < z j := lt_of_le_of_ne (not_lt.mp hj) (hzne j).symm
    simp only [negativeMask, hj, and_false, ite_false, hcut i j (mul_neg_of_neg_of_pos hi hzj),
      zero_mul, mul_zero]

/-- The cost split `K_H = K_P + K_Q` at a common vector `f`, each side acting on the restriction
of `f` padded with `1`. -/
lemma mask_cost_split {n : ℕ} (w z : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (hzne : ∀ j, z j ≠ 0) (hcut : ∀ i j, z i * z j < 0 → H i j = 0) :
    weightedPair w 1 (kernelAction w H f) =
      weightedPair w 1 (kernelAction w (positiveMask z H) (fun j => if 0 < z j then f j else 1)) +
      weightedPair w 1
        (kernelAction w (negativeMask z H) (fun j => if z j < 0 then f j else 1)) := by
  simp only [weightedPair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < z i
  · have hQ : kernelAction w (negativeMask z H) (fun j => if z j < 0 then f j else 1) i = 0 := by
      have hn : ¬ z i < 0 := not_lt.mpr hi.le
      simp only [kernelAction, negativeMask, hn, false_and, ite_false, zero_mul, mul_zero,
        Finset.sum_const_zero]
    rw [positiveMask_kernel_restrict w z H f hzne hcut i hi, hQ]
    ring
  · have hzi : z i < 0 := lt_of_le_of_ne (not_lt.mp hi) (hzne i)
    have hP : kernelAction w (positiveMask z H) (fun j => if 0 < z j then f j else 1) i = 0 := by
      simp only [kernelAction, positiveMask, hi, false_and, ite_false, zero_mul, mul_zero,
        Finset.sum_const_zero]
    rw [negativeMask_kernel_restrict w z H f hzne hcut i hzi, hP]
    ring

/-- The cost of the whole graph at the global resolvent (§6.4): with `L = λ_max/(-λ_min)`,
`N = n/r` and `g_H = (λ_max/Σ x) x`, `K_H = <1, H g_H> = L(N - beta L)`, `beta = 1 - a`. -/
lemma top_vector_cost {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (p : ExtremePair A hA)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (htop : 0 < sSup (Set.range hA.eigenvalues))
    (hX : 0 < ∑ j, p.x j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues)
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (endpointDeficit a A) gH) =
      L * (n * (1 / r) - (1 - a) * L) := by
  intro r L gH
  set m := sInf (Set.range hA.eigenvalues) with hmdef
  set M := sSup (Set.range hA.eigenvalues) with hMdef
  set S := ∑ j, p.x j with hSdef
  set K := kernelAction (fun _ => 1 / r) (endpointDeficit a A) gH with hKdef
  have hb : 1 - a ≠ 0 := by linarith
  have hm : m ≠ 0 := hbottom.ne
  have hM : M ≠ 0 := htop.ne'
  have hS : S ≠ 0 := hX.ne'
  have hglob : ∀ i, gH i + (-m / M) * K i = 1 :=
    top_vector_resolvent a ha A hA p hbottom htop hX
  have h1 : ∑ i, (1 / r) * gH i + (-m / M) * ∑ i, (1 / r) * K i = n * (1 / r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ i, (1 / r) * gH i + (-m / M) * ((1 / r) * K i) = 1 / r := fun i => by
      have := hglob i
      linear_combination (1 / r) * this
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ i, (1 / r) * gH i = M / r := by
    have : ∑ i, (1 / r) * gH i = (1 / r) * (M / S) * ∑ i, p.x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [gH]
      ring
    rw [this, ← hSdef]
    field_simp
  have hpair : weightedPair (fun _ => 1 / r) 1 K = ∑ i, (1 / r) * K i := by
    simp only [weightedPair, Pi.one_apply, mul_one]
  rw [hpair]
  have hK : (-m / M) * ∑ i, (1 / r) * K i = n * (1 / r) - M / r := by linarith
  have hR : (-m / M) * (L * (n * (1 / r) - (1 - a) * L)) = n * (1 / r) - M / r := by
    have hL : L = M / -m := rfl
    have hr : r = -m / (1 - a) := rfl
    rw [hL, hr]
    field_simp
  have hne : -m / M ≠ 0 := div_ne_zero (neg_ne_zero.mpr hm) hM
  exact mul_left_cancel₀ hne (hK.trans hR.symm)

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralCoordinates

/-! Ordered spectral extrema and exact spread scaling under a negative real multiple. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma orderedVector_unit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : orderedVector hA i ⬝ᵥ orderedVector hA i = 1 := by
  simpa only [ite_true] using orderedVector_dot hA i i

lemma ordered_extrema {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hA : A.IsHermitian) :
    sSup (Set.range hA.eigenvalues) = orderedValue hA 0 ∧
      sInf (Set.range hA.eigenvalues) = orderedValue hA (Fin.last k) := by
  have hval (i : Fin (k + 1)) :
      hA.eigenvalues i = orderedValue hA ((orderedIndex (k + 1)).symm i) := by
    simp [orderedValue]
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨orderedIndex (k + 1) 0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [hval]
    exact orderedValue_antitone hA
      (by change (0 : ℕ) ≤ ((orderedIndex (k + 1)).symm i).val; omega)
  · apply IsLeast.csInf_eq
    refine ⟨⟨orderedIndex (k + 1) (Fin.last k), rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [hval]
    apply orderedValue_antitone hA
    change ((orderedIndex (k + 1)).symm i).val ≤ k
    have hi := ((orderedIndex (k + 1)).symm i).isLt
    omega

lemma spread_ordered {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hA : A.IsHermitian) : spread A hA = orderedValue hA 0 - orderedValue hA (Fin.last k) := by
  exact congrArg₂ (fun x y : ℝ => x - y) (ordered_extrema A hA).1 (ordered_extrema A hA).2

lemma extrema_of_unit_quadratic_bounds {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hA : A.IsHermitian) (lo hi : ℝ) (x y : Fin (k + 1) → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxq : x ⬝ᵥ (A *ᵥ x) = hi)
    (hyq : y ⬝ᵥ (A *ᵥ y) = lo)
    (hbound : ∀ v, lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧ v ⬝ᵥ (A *ᵥ v) ≤ hi * (v ⬝ᵥ v)) :
    sSup (Set.range hA.eigenvalues) = hi ∧ sInf (Set.range hA.eigenvalues) = lo := by
  have heig (i : Fin (k + 1)) : lo ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ hi := by
    have h := hbound (hA.eigenvectorBasis i)
    rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, eigenvector_dot_self A hA i] at h
    simpa only [smul_eq_mul, mul_one] using h
  have hne : (Set.range hA.eigenvalues).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hupper := quadratic_le_of_eigenvalues_le A hA (sSup (Set.range hA.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) x
  have hlower := le_quadratic_of_le_eigenvalues A hA (sInf (Set.range hA.eigenvalues))
    (fun i => csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) y
  rw [hxq, hx, mul_one] at hupper
  rw [hyq, hy, mul_one] at hlower
  constructor
  · exact le_antisymm (csSup_le hne (by rintro _ ⟨i, rfl⟩; exact (heig i).2)) hupper
  · exact le_antisymm hlower (le_csInf hne (by rintro _ ⟨i, rfl⟩; exact (heig i).1))

lemma spread_of_negative_multiple {k : ℕ}
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (beta : ℝ) (hb : 0 ≤ beta) (hAB : A = (-beta) • B) : spread A hA = beta * spread B hB := by
  let top := orderedValue hB 0
  let bot := orderedValue hB (Fin.last k)
  let x := orderedVector hB (Fin.last k)
  let y := orderedVector hB 0
  have hx : x ⬝ᵥ x = 1 := orderedVector_unit hB _
  have hy : y ⬝ᵥ y = 1 := orderedVector_unit hB _
  have hxq : x ⬝ᵥ (A *ᵥ x) = -beta * bot := by
    rw [hAB, Matrix.smul_mulVec, dotProduct_smul, orderedVector_eigen hB (Fin.last k),
      dotProduct_smul, hx]
    simp only [smul_eq_mul, mul_one, bot]
  have hyq : y ⬝ᵥ (A *ᵥ y) = -beta * top := by
    rw [hAB, Matrix.smul_mulVec, dotProduct_smul, orderedVector_eigen hB 0, dotProduct_smul, hy]
    simp only [smul_eq_mul, mul_one, top]
  have hbounds (v : Fin (k + 1) → ℝ) :
      (-beta * top) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧
        v ⬝ᵥ (A *ᵥ v) ≤ (-beta * bot) * (v ⬝ᵥ v) := by
    have htop := quadratic_le_of_eigenvalues_le B hB (sSup (Set.range hB.eigenvalues))
      (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
    have hbot := le_quadratic_of_le_eigenvalues B hB (sInf (Set.range hB.eigenvalues))
      (fun i => csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) v
    rw [(ordered_extrema B hB).1] at htop
    rw [(ordered_extrema B hB).2] at hbot
    have h1 := mul_le_mul_of_nonpos_left htop (neg_nonpos.mpr hb)
    have h2 := mul_le_mul_of_nonpos_left hbot (neg_nonpos.mpr hb)
    rw [hAB, Matrix.smul_mulVec, dotProduct_smul]
    simp only [smul_eq_mul]
    constructor <;> nlinarith
  have hext := extrema_of_unit_quadratic_bounds A hA (-beta * top) (-beta * bot) x y
    hx hy hxq hyq hbounds
  dsimp [spread]
  rw [hext.1, hext.2, (ordered_extrema B hB).1, (ordered_extrema B hB).2]
  dsimp [top, bot]
  ring

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralCoordinates
public import Proof.PerronVector
public import Proof.PositiveStructure

/-! The Perron overlap bound, allowing either sign for the simple top eigenvector. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma simple_top_eigenvector {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hgap : orderedValue hA 1 < orderedValue hA 0)
    (x : Fin (k + 2) → ℝ) (hx : A *ᵥ x = orderedValue hA 0 • x) :
    x = (orderedVector hA 0 ⬝ᵥ x) • orderedVector hA 0 := by
  have hcoeff (i : Fin (k + 2)) (hi : i ≠ 0) : orderedVector hA i ⬝ᵥ x = 0 := by
    have hiv : i.val ≠ 0 := by
      intro hv
      apply hi
      apply Fin.ext
      change i.val = 0
      exact hv
    have hi1 : (1 : Fin (k + 2)) ≤ i := by change 1 ≤ i.val; omega
    have hlt := lt_of_le_of_lt (orderedValue_antitone hA hi1) hgap
    have heq := real_symmetric_dot A hA (orderedVector hA i) x
    rw [orderedVector_eigen hA i, hx, smul_dotProduct, dotProduct_smul] at heq
    simp only [smul_eq_mul] at heq
    have hprod : (orderedValue hA i - orderedValue hA 0) * (orderedVector hA i ⬝ᵥ x) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlt.ne)
  have hexp := orderedVector_expansion hA x
  dsimp only [familyCombination] at hexp
  rw [Finset.sum_eq_single 0] at hexp
  · exact hexp.symm
  · intro i _ hi
    rw [hcoeff i hi, zero_smul]
  · simp

lemma nonnegative_eigenvector_overlap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j ≤ 1) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hunit : v ⬝ᵥ v = 1) (p : ℝ) (heigen : A *ᵥ v = p • v) : p ≤ (∑ i, v i) ^ 2 := by
  have hquad : v ⬝ᵥ (A *ᵥ v) = p := by
    rw [heigen, dotProduct_smul, hunit]
    simp only [smul_eq_mul, mul_one]
  rw [← hquad, sq, sum_mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA i j) (hv j)) (hv i)
  simpa only [one_mul] using h

lemma simple_top_overlap {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hentries : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hgap : orderedValue hA 1 < orderedValue hA 0) :
    orderedValue hA 0 ≤ (∑ i, orderedVector hA 0 i) ^ 2 := by
  obtain ⟨v, hv, hvunit, hveigen⟩ := nonnegative_top_eigenvector (by omega : 0 < k + 2)
    A hA (fun i j => (hentries i j).1)
  have htop : sSup (Set.range hA.eigenvalues) = orderedValue hA 0 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨orderedIndex (k + 2) 0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    have heq : hA.eigenvalues i = orderedValue hA ((orderedIndex (k + 2)).symm i) := by
      simp [orderedValue]
    rw [heq]
    exact orderedValue_antitone hA (by change 0 ≤ ((orderedIndex (k + 2)).symm i).val; omega)
  rw [htop] at hveigen
  let c := orderedVector hA 0 ⬝ᵥ v
  have hvrepr : v = c • orderedVector hA 0 := simple_top_eigenvector A hA hgap v hveigen
  have hc : c ^ 2 = 1 := by
    have h := hvunit
    rw [hvrepr, smul_dotProduct, dotProduct_smul, orderedVector_dot] at h
    simp only [ite_true, smul_eq_mul, mul_one] at h
    nlinarith
  have hsum : (∑ i, v i) ^ 2 = (∑ i, orderedVector hA 0 i) ^ 2 := by
    rw [hvrepr]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_pow, hc, one_mul]
  have h := nonnegative_eigenvector_overlap A (fun i j => (hentries i j).2)
    v hv hvunit (orderedValue hA 0) hveigen
  rwa [hsum] at h

end NLA.SP08.Proof

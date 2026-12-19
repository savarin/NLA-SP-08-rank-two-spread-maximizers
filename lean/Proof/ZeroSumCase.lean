/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignSetRoots
public import Proof.WeightedReplacement
public import Proof.RayleighBounds

/-! The zero-sum case of the bottom vector (§6.6): both sign sets have Perron root exactly one,
and a fixed vector orthogonal to the update gives the bottom eigenvalue `-1`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A strictly positive fixed vector of a symmetric nonnegative `H` forces Perron root one:
pairing with the nonnegative top eigenvector gives `(q-1)⟨φ,u⟩ = 0` with `⟨φ,u⟩ > 0`. -/
lemma perron_root_eq_one_of_fixed {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hentries : ∀ i j, 0 ≤ H i j) (u : Fin n → ℝ) (hu : ∀ i, 0 < u i)
    (heq : H *ᵥ u = u) : sSup (Set.range hH.eigenvalues) = 1 := by
  obtain ⟨φ, hφ, hnorm, heig⟩ := nonnegative_top_eigenvector hn H hH hentries
  set q := sSup (Set.range hH.eigenvalues)
  have hpair : φ ⬝ᵥ u = q * (φ ⬝ᵥ u) := by
    have h := real_symmetric_dot H hH φ u
    rw [heq, heig, smul_dotProduct, smul_eq_mul] at h
    exact h
  have hex : ∃ i, φ i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : φ ⬝ᵥ φ = 0 := by simp [dotProduct, h]
    rw [hz] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨i, hi⟩ := hex
  have hφi : 0 < φ i := lt_of_le_of_ne (hφ i) (Ne.symm hi)
  have hφu : 0 < φ ⬝ᵥ u := by
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ φ j * u j := fun j _ => mul_nonneg (hφ j) (hu j).le
    calc
      0 < φ i * u i := mul_pos hφi (hu i)
      _ ≤ ∑ j, φ j * u j := Finset.single_le_sum hterm (Finset.mem_univ i)
  have h0 : (q - 1) * (φ ⬝ᵥ u) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · linarith
  · linarith

/-- The weighted form: `K_D t = t` with `t > 0` and positive weights gives the cell array top
eigenvalue one. -/
lemma weighted_root_eq_one_of_fixed {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (heq : ∀ i, kernelAction w D t i = t i) :
    sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) = 1 := by
  apply perron_root_eq_one_of_fixed hn (weightedArray w D) (weightedArray_isHermitian w D hD)
    (fun i j => ?_) (fun i => Real.sqrt (w i) * t i)
    (fun i => mul_pos (Real.sqrt_pos.mpr (hw i)) (ht i)) ?_
  · funext i
    rw [weightedArray_mulVec_kernel w (fun i => (hw i).le) D t i, heq i]
  · rw [weightedArray_apply]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hentries i j)) (Real.sqrt_nonneg _)

/-- A fixed vector of `H` orthogonal to the update is an eigenvector of `-(H - (1/beta)uuᵀ)` at
`-1`; for two mass-one cliques it is the difference of their indicators. -/
lemma fixed_orthogonal_witness {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (beta : ℝ)
    (u v : Fin n → ℝ) (hfix : H *ᵥ v = v) (horth : u ⬝ᵥ v = 0) :
    (-weightedComplement H beta u) *ᵥ v = (-1 : ℝ) • v := by
  rw [Matrix.neg_mulVec, weightedComplement, Matrix.sub_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec, hfix]
  funext i
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, horth]
  ring

/-- If every eigenvalue of `H` is at most one, an eigenvector of `-(H - (1/beta)uuᵀ)` at `-1`
makes `-1` its bottom eigenvalue: `-H ≥ -I` and the update is positive semidefinite. -/
lemma complement_bottom_eq_neg_one {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hH : H.IsHermitian) (htop : ∀ i, hH.eigenvalues i ≤ 1) (beta : ℝ) (hb : 0 < beta)
    (u v : Fin (k + 1) → ℝ) (hv : v ≠ 0)
    (heig : (-weightedComplement H beta u) *ᵥ v = (-1 : ℝ) • v) :
    orderedValue (weightedComplement_isHermitian H hH beta u).neg (Fin.last k) = -1 := by
  set hT := (weightedComplement_isHermitian H hH beta u).neg
  apply le_antisymm
  · obtain ⟨i, hi⟩ := ordered_eigenvalue_of_vector _ hT v hv (-1) heig
    have ho := orderedValue_antitone hT (Fin.le_last i)
    rw [hi] at ho
    exact ho
  · set x := orderedVector hT (Fin.last k)
    have hx : x ⬝ᵥ x = 1 := orderedVector_unit hT (Fin.last k)
    have hval : x ⬝ᵥ (-weightedComplement H beta u *ᵥ x) = orderedValue hT (Fin.last k) := by
      rw [orderedVector_eigen hT (Fin.last k), dotProduct_smul, smul_eq_mul, hx, mul_one]
    have hquad := negative_weighted_quadratic H beta u x
    have hHx := quadratic_le_of_eigenvalues_le H hH 1 htop x
    have hcoeff : 0 ≤ 1 / beta := div_nonneg (by norm_num) hb.le
    have hsq := mul_nonneg hcoeff (sq_nonneg (x ⬝ᵥ u))
    rw [hx] at hHx
    linarith

/-- The zero-sum bottom: top eigenvalue at most one and a fixed vector orthogonal to the update. -/
lemma zero_sum_bottom {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hH : H.IsHermitian) (htop : ∀ i, hH.eigenvalues i ≤ 1) (beta : ℝ) (hb : 0 < beta)
    (u v : Fin (k + 1) → ℝ) (hv : v ≠ 0) (hfix : H *ᵥ v = v) (horth : u ⬝ᵥ v = 0) :
    orderedValue (weightedComplement_isHermitian H hH beta u).neg (Fin.last k) = -1 :=
  complement_bottom_eq_neg_one H hH htop beta hb u v hv
    (fixed_orthogonal_witness H beta u v hfix horth)

/-- Perron root one on a support (§6.6): a nonnegative nonzero `g` with `K g = g`, where the
kernel rows vanish off the support of `g`, gives the cell array top eigenvalue exactly one. -/
lemma support_fixed_root_eq_one {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hentries : ∀ i j, 0 ≤ D i j)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (i0 : Fin n) (hi0 : 0 < g i0)
    (hrow : ∀ i j, g i = 0 → D i j = 0) (heq : ∀ i, kernelAction w D g i = g i) :
    sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) = 1 := by
  set C := weightedArray w D
  set hC := weightedArray_isHermitian w D hD
  set q := sSup (Set.range hC.eigenvalues)
  have hCnn : ∀ i j, 0 ≤ C i j := fun i j => by
    simp only [C, weightedArray_apply]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hentries i j)) (Real.sqrt_nonneg _)
  set x : Fin n → ℝ := fun i => Real.sqrt (w i) * g i
  have hx : C *ᵥ x = x := by
    funext i
    rw [weightedArray_mulVec_kernel w (fun i => (hw i).le) D g i, heq i]
  have hxnn : ∀ i, 0 ≤ x i := fun i => mul_nonneg (Real.sqrt_nonneg _) (hg i)
  have hxi0 : 0 < x i0 := mul_pos (Real.sqrt_pos.mpr (hw i0)) hi0
  have hxx : 0 < x ⬝ᵥ x := by
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ x j * x j := fun j _ => mul_self_nonneg _
    calc
      0 < x i0 * x i0 := mul_pos hxi0 hxi0
      _ ≤ ∑ j, x j * x j := Finset.single_le_sum hterm (Finset.mem_univ i0)
  have hq1 : 1 ≤ q := by
    have h := quadratic_le_of_eigenvalues_le C hC q
      (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) x
    rw [hx] at h
    nlinarith
  obtain ⟨φ, hφ, hnorm, heig⟩ := nonnegative_top_eigenvector hn C hC hCnn
  have hpair : φ ⬝ᵥ x = q * (φ ⬝ᵥ x) := by
    have h := real_symmetric_dot C hC φ x
    rw [hx, heig, smul_dotProduct, smul_eq_mul] at h
    exact h
  have hφx : 0 < φ ⬝ᵥ x := by
    have hnn : 0 ≤ φ ⬝ᵥ x := Finset.sum_nonneg (fun j _ => mul_nonneg (hφ j) (hxnn j))
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hφ j) (hxnn j))).mp h0.symm
      have hzero : ∀ j, φ j = 0 := by
        intro j
        by_cases hgj : g j = 0
        · have hrowC : ∀ k, C j k = 0 := fun k => by
            simp only [C, weightedArray_apply, hrow j k hgj, mul_zero, zero_mul]
          have hj := congrFun heig j
          simp only [Matrix.mulVec, dotProduct, hrowC, zero_mul, Finset.sum_const_zero,
            Pi.smul_apply, smul_eq_mul] at hj
          rcases mul_eq_zero.mp hj.symm with h | h
          · linarith
          · exact h
        · have hxj : 0 < x j :=
            mul_pos (Real.sqrt_pos.mpr (hw j)) (lt_of_le_of_ne (hg j) (Ne.symm hgj))
          rcases mul_eq_zero.mp (hall j (Finset.mem_univ j)) with h | h
          · exact h
          · linarith
      have : φ ⬝ᵥ φ = 0 := by simp [dotProduct, hzero]
      rw [this] at hnorm
      exact zero_ne_one hnorm
    · exact hpos
  have h0 : (q - 1) * (φ ⬝ᵥ x) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · linarith
  · linarith

end NLA.SP08.Proof

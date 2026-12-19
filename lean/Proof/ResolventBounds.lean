/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WeightedCompression

/-! Weighted resolvent equations and their small-mass positivity bound (§6.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

def weightedPair {n : ℕ} (w f g : Fin n → ℝ) : ℝ := ∑ i, w i * f i * g i

def kernelAction {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, w j * (D i j * g j)

lemma weightedPair_comm {n : ℕ} (w f g : Fin n → ℝ) :
    weightedPair w f g = weightedPair w g f := by
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma weightedPair_action {n : ℕ} (w : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (f g : Fin n → ℝ) :
    weightedPair w f (kernelAction w D g) = weightedPair w (kernelAction w D f) g := by
  have hsym (i j : Fin n) : D i j = D j i := by
    have h := congrFun (congrFun hD.eq j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  simp only [weightedPair, kernelAction, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym i j]
  ring

lemma kernelAction_upper {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (g : Fin n → ℝ) (v : ℝ) (hv : 0 ≤ v) (hgv : ∀ i, g i ≤ v) (i : Fin n) :
    kernelAction w D g i ≤ (∑ j, w j) * v := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h1 := mul_le_mul_of_nonneg_left (hgv j) (hD i j).1
  have h2 := mul_le_mul_of_nonneg_right (hD i j).2 hv
  exact mul_le_mul_of_nonneg_left (le_trans h1 (by simpa using h2)) (hw j)

lemma kernelAction_lower {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1)
    (g : Fin n → ℝ) (u : ℝ) (hu : u ≤ 0) (hug : ∀ i, u ≤ g i) (i : Fin n) :
    (∑ j, w j) * u ≤ kernelAction w D g i := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h1 := mul_le_mul_of_nonneg_left (hug j) (hD i j).1
  have h2 := mul_le_mul_of_nonpos_right (hD i j).2 hu
  exact mul_le_mul_of_nonneg_left (le_trans (by simpa using h2) h1) (hw j)

lemma small_mass_resolvent_bounds {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (eta : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta * (∑ i, w i) < 1) (g : Fin n → ℝ)
    (heq : ∀ i, g i + eta * kernelAction w D g i = 1) :
    ∀ i, 1 - eta * (∑ j, w j) ≤ g i ∧ g i ≤ 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hmin' : ∀ i, g imin ≤ g i := fun i => hmin i (Finset.mem_univ i)
  have hmax' : ∀ i, g i ≤ g imax := fun i => hmax i (Finset.mem_univ i)
  have hmass : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hv : 0 < g imax := by
    by_contra h
    have hnonpos : kernelAction w D g imax ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (hw j)
        (mul_nonpos_of_nonneg_of_nonpos (hD imax j).1 (le_trans (hmax' j) (le_of_not_gt h)))
    have he := heq imax
    have hprod := mul_nonpos_of_nonneg_of_nonpos heta hnonpos
    linarith
  have hu : 0 < g imin := by
    by_contra h
    have hu' : g imin ≤ 0 := le_of_not_gt h
    have hlo := kernelAction_lower w hw D hD g (g imin) hu' hmin' imax
    have hhi := kernelAction_upper w hw D hD g (g imax) hv.le hmax' imin
    have h1 := mul_le_mul_of_nonneg_left hlo heta
    have h2 := mul_le_mul_of_nonneg_left hhi heta
    have he1 := heq imin
    have he2 := heq imax
    have hs : 0 < 1 - (eta * (∑ i, w i)) ^ 2 := by
      nlinarith [mul_nonneg heta hmass]
    have hbound := mul_nonpos_of_nonneg_of_nonpos hs.le hu'
    have hscaled := mul_le_mul_of_nonneg_left
      (show g imax ≤ 1 - eta * (∑ i, w i) * g imin by nlinarith [h1, he2])
      (mul_nonneg heta hmass)
    nlinarith [h2, he1, hscaled, hbound]
  have hg : ∀ i, 0 ≤ g i := fun i => le_trans hu.le (hmin' i)
  have hub : ∀ i, g i ≤ 1 := by
    intro i
    have hn : 0 ≤ kernelAction w D g i := by
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (hw j) (mul_nonneg (hD i j).1 (hg j))
    have he := heq i
    have hp := mul_nonneg heta hn
    linarith
  intro i
  have hupper := kernelAction_upper w hw D hD g 1 (by norm_num) hub i
  have hscaled := mul_le_mul_of_nonneg_left hupper heta
  have he := heq i
  exact ⟨by nlinarith, hub i⟩

lemma weighted_kernel_frobenius_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    frobeniusSq (weightedArray w D) ≤ (∑ i, w i) ^ 2 := by
  rw [weightedArray_frobenius w hw, sq, sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hs : D i j ^ 2 ≤ 1 := by nlinarith [(hD i j).1, (hD i j).2]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (mul_nonneg (hw i) (hw j))

lemma weighted_kernel_spectral_bounds {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) :
    ∀ i, -(∑ j, w j) ≤ (weightedArray_isHermitian w D hD).eigenvalues i ∧
      (weightedArray_isHermitian w D hD).eigenvalues i ≤ ∑ j, w j := by
  let hC := weightedArray_isHermitian w D hD
  intro i
  have hq := quadratic_sq_le_frobenius (weightedArray w D) (hC.eigenvectorBasis i)
  rw [hC.mulVec_eigenvectorBasis, dotProduct_smul,
    eigenvector_dot_self _ hC i] at hq
  simp only [smul_eq_mul, mul_one, one_pow] at hq
  have hmass : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hf := weighted_kernel_frobenius_le w hw D hentries
  constructor <;> nlinarith

lemma small_mass_resolvent_posDef {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (eta : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta * (∑ i, w i) < 1) :
    (1 + eta • weightedArray w D).PosDef := by
  let hC := weightedArray_isHermitian w D hD
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_one.add (hC.smul (by simp [IsSelfAdjoint])), ?_⟩
  intro x hx
  have hbound := le_quadratic_of_le_eigenvalues (weightedArray w D) hC (-(∑ i, w i))
    (fun i => (weighted_kernel_spectral_bounds w hw D hD hentries i).1) x
  have hnorm : 0 < x ⬝ᵥ x := by
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    exact lt_of_le_of_ne' hn (fun hz => hx (dotProduct_self_eq_zero.mp hz))
  have hb := mul_le_mul_of_nonneg_left hbound heta
  have hp := mul_pos (sub_pos.mpr hsmall) hnorm
  simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith

lemma weightedArray_mulVec_kernel {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (i : Fin n) :
    (weightedArray w D *ᵥ (fun j => Real.sqrt (w j) * g j)) i =
      Real.sqrt (w i) * kernelAction w D g i := by
  simp only [Matrix.mulVec, dotProduct, weightedArray_apply, kernelAction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = Real.sqrt (w i) * (Real.sqrt (w j) ^ 2 * (D i j * g j)) := by ring
    _ = _ := by rw [Real.sq_sqrt (hw j)]

lemma small_mass_resolvent_exists {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (eta : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta * (∑ i, w i) < 1) :
    ∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction w D g i = 1) ∧
      ∀ i, 1 - eta * (∑ j, w j) ≤ g i ∧ g i ≤ 1 := by
  have hpd := small_mass_resolvent_posDef w (fun i => (hw i).le) D hD hentries eta heta hsmall
  obtain ⟨x, hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hpd.isUnit)
    (fun i => Real.sqrt (w i))
  let g := fun i => x i / Real.sqrt (w i)
  have hxg : x = fun i => Real.sqrt (w i) * g i := by
    funext i
    dsimp [g]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hw i))]
  have heq : ∀ i, g i + eta * kernelAction w D g i = 1 := by
    intro i
    have hi := congrFun hx i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hxg] at hi
    change Real.sqrt (w i) * g i + eta *
      (weightedArray w D *ᵥ (fun j => Real.sqrt (w j) * g j)) i = Real.sqrt (w i) at hi
    rw [weightedArray_mulVec_kernel w (fun j => (hw j).le) D g i] at hi
    have hr : Real.sqrt (w i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hw i))
    apply (mul_left_cancel₀ hr)
    nlinarith [hi]
  exact ⟨g, heq, small_mass_resolvent_bounds hn w (fun i => (hw i).le)
    D hentries eta heta hsmall g heq⟩

end NLA.SP08.Proof

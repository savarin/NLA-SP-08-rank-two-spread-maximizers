/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NoTies
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite Frobenius bounds and the loss after removing the two extreme eigenvectors. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Squared Frobenius norm, using ordered pairs of entries. -/
def frobeniusSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma sum_mul_sum {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

lemma linearScore_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    linearScore A B = linearScore B A := by
  unfold linearScore
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma linearScore_smul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    linearScore A (c • B) = c * linearScore A B := by
  simp [linearScore, Finset.mul_sum, mul_left_comm]

lemma outer_score {n : ℕ} (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    linearScore (vecMulVec x x) A = x ⬝ᵥ (A *ᵥ x) := by
  unfold linearScore
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [vecMulVec]
  ring

lemma outer_outer_score {n : ℕ} (x y : Fin n → ℝ) :
    linearScore (vecMulVec x x) (vecMulVec y y) = (x ⬝ᵥ y) ^ 2 := by
  rw [sq, show x ⬝ᵥ y = ∑ i, x i * y i from rfl, sum_mul_sum]
  unfold linearScore
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [vecMulVec]
  ring

lemma frobeniusSq_outer {n : ℕ} (x : Fin n → ℝ) :
    frobeniusSq (vecMulVec x x) = (x ⬝ᵥ x) ^ 2 := by
  rw [← outer_outer_score x x]
  simp only [frobeniusSq, linearScore, pow_two]

lemma frobeniusSq_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusSq (A + B) = frobeniusSq A + 2 * linearScore A B + frobeniusSq B := by
  have hentry (i j : Fin n) : (A i j + B i j) ^ 2 =
      A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 := by ring
  simp only [frobeniusSq, Matrix.add_apply, hentry, Finset.sum_add_distrib,
    ← Finset.mul_sum, linearScore]

lemma frobeniusSq_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusSq (A - B) = frobeniusSq A - 2 * linearScore A B + frobeniusSq B := by
  have hentry (i j : Fin n) : (A i j - B i j) ^ 2 =
      A i j ^ 2 - 2 * (A i j * B i j) + B i j ^ 2 := by ring
  simp only [frobeniusSq, Matrix.sub_apply, hentry, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, linearScore]

lemma frobeniusSq_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    frobeniusSq (c • A) = c ^ 2 * frobeniusSq A := by
  simp [frobeniusSq, mul_pow, Finset.mul_sum]

lemma frobeniusSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobeniusSq A := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma quadratic_sq_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (x ⬝ᵥ (A *ᵥ x)) ^ 2 ≤ frobeniusSq A * (x ⬝ᵥ x) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun ij => A ij.1 ij.2) (fun ij => x ij.1 * x ij.2)
  simp only [Fintype.sum_prod_type] at h
  have hquad : (∑ i, ∑ j, A i j * (x i * x j)) = x ⬝ᵥ (A *ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hquad] at h
  have hnorm : (∑ i, ∑ j, (x i * x j) ^ 2) = (x ⬝ᵥ x) ^ 2 := frobeniusSq_outer x
  rwa [hnorm] at h

lemma frobeniusSq_le_order_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) : frobeniusSq A ≤ (n : ℝ) ^ 2 := by
  calc
    frobeniusSq A ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := hA i j
      nlinarith
    _ = _ := by simp; ring

lemma ExtremePair.extrema_sq_le_frobenius {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} (p : ExtremePair A hA) :
    sSup (Set.range hA.eigenvalues) ^ 2 ≤ frobeniusSq A ∧
      sInf (Set.range hA.eigenvalues) ^ 2 ≤ frobeniusSq A := by
  have hx := quadratic_sq_le_frobenius A p.x
  have hy := quadratic_sq_le_frobenius A p.y
  rw [p.top_eigen, dotProduct_smul, p.x_unit] at hx
  rw [p.bottom_eigen, dotProduct_smul, p.y_unit] at hy
  simpa only [smul_eq_mul, mul_one, one_pow] using And.intro hx hy

lemma maximizer_extreme_signs {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) :
    sInf (Set.range hA.eigenvalues) < 0 ∧ 0 < sSup (Set.range hA.eigenvalues) := by
  have hnorm := frobeniusSq_le_order_sq A (by
    intro i j
    have h := hbox i j
    constructor <;> linarith [ha.1])
  obtain ⟨hu, hl⟩ := p.extrema_sq_le_frobenius
  have hs := maximizer_spread_gt_order hn a ha A hA hmax
  dsimp [spread] at hs
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hupper : sSup (Set.range hA.eigenvalues) ≤ n := by nlinarith
  have hlower : -(n : ℝ) ≤ sInf (Set.range hA.eigenvalues) := by nlinarith
  constructor <;> linarith

/-- Remove the two actual extreme spectral rank-one terms. -/
noncomputable def spectralRemainder {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (p : ExtremePair A hA) : Matrix (Fin n) (Fin n) ℝ :=
  A - (sSup (Set.range hA.eigenvalues) • vecMulVec p.x p.x +
    sInf (Set.range hA.eigenvalues) • vecMulVec p.y p.y)

lemma spectralRemainder_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (p : ExtremePair A hA) :
    frobeniusSq (spectralRemainder A hA p) = frobeniusSq A -
      sSup (Set.range hA.eigenvalues) ^ 2 - sInf (Set.range hA.eigenvalues) ^ 2 := by
  have hyx : p.y ⬝ᵥ p.x = 0 := (dotProduct_comm _ _).trans p.perpendicular
  dsimp [spectralRemainder]
  rw [frobeniusSq_sub, linearScore_add, frobeniusSq_add,
    linearScore_smul, linearScore_smul, frobeniusSq_smul, frobeniusSq_smul,
    linearScore_smul, linearScore_comm (sSup _ • _) _, linearScore_smul]
  rw [linearScore_comm A _, linearScore_comm A _, outer_score, outer_score,
    outer_outer_score, frobeniusSq_outer, frobeniusSq_outer,
    p.top_eigen, p.bottom_eigen, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, p.x_unit, p.y_unit, hyx, mul_one]
  ring

lemma spread_sq_le_twice_frobenius_loss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (p : ExtremePair A hA) (c : ℝ)
    (hc : c ≤ frobeniusSq (spectralRemainder A hA p)) :
    spread A hA ^ 2 ≤ 2 * (frobeniusSq A - c) := by
  rw [spectralRemainder_frobenius] at hc
  dsimp [spread]
  nlinarith [sq_nonneg (sSup (Set.range hA.eigenvalues) + sInf (Set.range hA.eigenvalues))]

lemma quadratic_outer {n : ℕ} (x v : Fin n → ℝ) :
    v ⬝ᵥ (vecMulVec x x *ᵥ v) = (v ⬝ᵥ x) ^ 2 := by
  rw [← outer_score, outer_outer_score]

lemma spectralRemainder_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (p : ExtremePair A hA) (v : Fin n → ℝ) :
    v ⬝ᵥ (spectralRemainder A hA p *ᵥ v) = v ⬝ᵥ (A *ᵥ v) -
      sSup (Set.range hA.eigenvalues) * (v ⬝ᵥ p.x) ^ 2 -
      sInf (Set.range hA.eigenvalues) * (v ⬝ᵥ p.y) ^ 2 := by
  simp only [spectralRemainder, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, quadratic_outer]
  ring

lemma spectralRemainder_loss_ge_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (p : ExtremePair A hA) (hbottom : sInf (Set.range hA.eigenvalues) ≤ 0)
    (v : Fin n → ℝ) (hv : 0 < v ⬝ᵥ v) (horth : v ⬝ᵥ p.x = 0)
    (hquad : v ⬝ᵥ v ≤ v ⬝ᵥ (A *ᵥ v)) :
    1 ≤ frobeniusSq (spectralRemainder A hA p) := by
  have hid := spectralRemainder_quadratic A hA p v
  simp only [horth] at hid
  norm_num only [zero_pow, mul_zero, sub_zero] at hid
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg hbottom (sq_nonneg (v ⬝ᵥ p.y))
  have hRquad : v ⬝ᵥ v ≤ v ⬝ᵥ (spectralRemainder A hA p *ᵥ v) := by linarith
  have hCS := quadratic_sq_le_frobenius (spectralRemainder A hA p) v
  have hsq : (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (spectralRemainder A hA p *ᵥ v)) ^ 2 := by nlinarith
  have hpositive : 0 < (v ⬝ᵥ v) ^ 2 := sq_pos_of_pos hv
  nlinarith

end NLA.SP08.Proof

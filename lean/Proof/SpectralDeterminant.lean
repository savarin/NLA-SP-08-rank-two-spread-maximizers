/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.EigenvalueLists
public import Proof.RankOneDeterminant

/-! Evaluate a rank-one downdate's characteristic polynomial at the original top root (§3.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

noncomputable def orderedFrame {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℝ := fun i j => orderedVector hA j i

lemma orderedFrame_gram {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (orderedFrame hA)ᵀ * orderedFrame hA = 1 := by
  apply Matrix.ext
  intro i j
  change orderedVector hA i ⬝ᵥ orderedVector hA j = if i = j then 1 else 0
  exact orderedVector_dot hA i j

lemma orderedFrame_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A * orderedFrame hA = orderedFrame hA * diagonal (orderedValue hA) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  have h := congrFun (orderedVector_eigen hA j) i
  change (A *ᵥ orderedVector hA j) i = orderedVector hA j i * orderedValue hA j
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using h

lemma orderedFrame_diagonalizes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (orderedFrame hA)ᵀ * A * orderedFrame hA = diagonal (orderedValue hA) := by
  rw [Matrix.mul_assoc, orderedFrame_mul A hA, ← Matrix.mul_assoc,
    orderedFrame_gram hA, Matrix.one_mul]

lemma det_orderedFrame_congr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((orderedFrame hA)ᵀ * M * orderedFrame hA).det = M.det := by
  have hdet := congrArg Matrix.det (orderedFrame_gram hA)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    _ = ((orderedFrame hA)ᵀ.det * (orderedFrame hA).det) * M.det := by ring
    _ = _ := by rw [hdet, one_mul]

lemma orderedFrame_outer {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (w : Fin n → ℝ) :
    (orderedFrame hA)ᵀ * vecMulVec w w * orderedFrame hA =
      vecMulVec ((orderedFrame hA)ᵀ *ᵥ w) ((orderedFrame hA)ᵀ *ᵥ w) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have h : w ᵥ* orderedFrame hA = (orderedFrame hA)ᵀ *ᵥ w := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose (orderedFrame hA)ᵀ w
  rw [h]

lemma orderedFrame_shift {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (w : Fin n → ℝ) (t p : ℝ) (hAB : B = A - t • vecMulVec w w) :
    (orderedFrame hA)ᵀ * (p • (1 : Matrix (Fin n) (Fin n) ℝ) - B) * orderedFrame hA =
      diagonal (fun i => p - orderedValue hA i) +
        t • vecMulVec ((orderedFrame hA)ᵀ *ᵥ w) ((orderedFrame hA)ᵀ *ᵥ w) := by
  have hM : p • (1 : Matrix (Fin n) (Fin n) ℝ) - B =
      p • (1 : Matrix (Fin n) (Fin n) ℝ) - A + t • vecMulVec w w := by rw [hAB]; abel
  rw [hM]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [orderedFrame_gram hA, orderedFrame_diagonalizes A hA, orderedFrame_outer hA w]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

lemma rank_one_charpoly_at_top {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : A.IsHermitian) (w : Fin (n + 1) → ℝ) (t : ℝ)
    (hAB : B = A - t • vecMulVec w w) :
    B.charpoly.eval (orderedValue hA 0) =
      t * (orderedVector hA 0 ⬝ᵥ w) ^ 2 *
        ∏ i : Fin n, (orderedValue hA 0 - orderedValue hA i.succ) := by
  rw [Matrix.eval_charpoly]
  have hscalar (p : ℝ) : Matrix.scalar (Fin (n + 1)) p =
      p • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal, hij]
  rw [hscalar]
  rw [← det_orderedFrame_congr hA, orderedFrame_shift A B hA w t (orderedValue hA 0) hAB]
  rw [diagonal_rank_one_det _ _ t (sub_self _)]
  rfl

lemma padded_determinant_identity {k : ℕ}
    (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (w : Fin (k + 2) → ℝ) (t : ℝ) (hAB : B = A - t • vecMulVec w w) :
    let p := orderedValue hA 0
    (p - orderedValue hB 0) * (p - orderedValue hB (Fin.last (k + 1))) *
      ((paddedInterior hB).map (fun x => p - x)).prod =
      t * (orderedVector hA 0 ⬝ᵥ w) ^ 2 * ((paddedTail hA).map (fun x => p - x)).prod := by
  dsimp only
  let p := orderedValue hA 0
  have hcp : B.charpoly.eval p = (p - orderedValue hB 0) *
      ((interiorEigenvalues hB).map (fun x => p - x)).prod *
        (p - orderedValue hB (Fin.last (k + 1))) := by
    rw [ordered_charpoly_eval B hB p, ordered_prod_interior B hB]
  have hdet := rank_one_charpoly_at_top A B hA w t hAB
  have hdet' : B.charpoly.eval p = t * (orderedVector hA 0 ⬝ᵥ w) ^ 2 *
      ((tailEigenvalues hA).map (fun x => p - x)).prod := by
    have hidx (i : Fin (k + 1)) : i.succ = (⟨i.val + 1, by omega⟩ : Fin (k + 2)) := by
      apply Fin.ext
      change i.val + 1 = i.val + 1
      rfl
    simpa only [tailEigenvalues, List.map_ofFn, List.prod_ofFn, Function.comp_apply, p, hidx]
      using hdet
  change (p - orderedValue hB 0) * (p - orderedValue hB (Fin.last (k + 1))) *
      ((paddedInterior hB).map (fun x => p - x)).prod =
    t * (orderedVector hA 0 ⬝ᵥ w) ^ 2 * ((paddedTail hA).map (fun x => p - x)).prod
  rw [paddedInterior, zero_padding_prod, paddedTail, zero_padding_prod]
  calc
    _ = p * B.charpoly.eval p := by rw [hcp]; ring
    _ = _ := by rw [hdet']; ring

end NLA.SP08.Proof

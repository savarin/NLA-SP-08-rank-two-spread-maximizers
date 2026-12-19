/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneInterlacing
public import Proof.InterlacingLists
public import Mathlib.Algebra.BigOperators.Fin

/-! Ordered trace, moment and determinant identities; the padded lists of §3.3. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix Polynomial Unitary

lemma ordered_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A.trace = ∑ i, orderedValue hA i := by
  have h : A.trace = ∑ i, hA.eigenvalues i := by simpa using hA.trace_eq_sum_eigenvalues
  rw [← (orderedIndex n).sum_comp hA.eigenvalues] at h
  exact h

lemma ordered_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A.charpoly = ∏ i, (X - C (orderedValue hA i)) := by
  rw [hA.charpoly_eq]
  change (∏ i, (X - C (hA.eigenvalues i))) = _
  exact ((orderedIndex n).prod_comp (fun i => X - C (hA.eigenvalues i))).symm

lemma ordered_charpoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (t : ℝ) : A.charpoly.eval t = ∏ i, (t - orderedValue hA i) := by
  rw [ordered_charpoly A hA]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

lemma trace_square_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (A ^ 2).trace = frobeniusSq A := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frobeniusSq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (congrFun hA.eq i) j
  have hs : A j i = A i j := by simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  rw [hs]

lemma ordered_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    frobeniusSq A = ∑ i, orderedValue hA i ^ 2 := by
  rw [← trace_square_frobenius A hA]
  conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply]
  rw [Matrix.trace_mul_pow_comm]
  rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp only [pow_two, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_diagonal]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  change (∑ i, hA.eigenvalues i * hA.eigenvalues i) =
    ∑ i, orderedValue hA i * orderedValue hA i
  rw [← (orderedIndex n).sum_comp (fun i => hA.eigenvalues i * hA.eigenvalues i)]
  rfl

lemma InterlacingLists.ofFn {k : ℕ} (x : Fin (k + 1) → ℝ) (y : Fin k → ℝ)
    (hxy : ∀ i, y i ≤ x i.castSucc) (hyx : ∀ i, x i.succ ≤ y i) :
    InterlacingLists (List.ofFn x) (List.ofFn y) := by
  induction k with
  | zero => simpa only [List.ofFn_zero, List.ofFn_succ] using InterlacingLists.single (x 0)
  | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      rw [List.ofFn_succ]
      apply InterlacingLists.step (hxy 0) (hyx 0)
      simpa only [List.ofFn_succ] using ih (fun i => x i.succ) (fun i => y i.succ)
        (fun i => hxy i.succ) (fun i => hyx i.succ)

noncomputable def tailEigenvalues {k : ℕ} {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hA : A.IsHermitian) : List ℝ :=
  List.ofFn (fun i : Fin (k + 1) => orderedValue hA ⟨i.val + 1, by omega⟩)

noncomputable def interiorEigenvalues {k : ℕ} {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hA : A.IsHermitian) : List ℝ :=
  List.ofFn (fun i : Fin k => orderedValue hA ⟨i.val + 1, by omega⟩)

noncomputable def paddedTail {k : ℕ} {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hA : A.IsHermitian) : List ℝ := insertDescending 0 (tailEigenvalues hA)

noncomputable def paddedInterior {k : ℕ} {A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hA : A.IsHermitian) : List ℝ := insertDescending 0 (interiorEigenvalues hA)

lemma rank_one_interior_lists {k : ℕ} (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin (k + 2) → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hAB : B = A - t • vecMulVec w w) :
    InterlacingLists (tailEigenvalues hA) (interiorEigenvalues hB) := by
  unfold tailEigenvalues interiorEigenvalues
  apply InterlacingLists.ofFn
  · intro i
    exact rank_one_downdate_value_le A B hA hB w t ht hAB ⟨i.val + 1, by omega⟩
  · intro i
    let j : Fin (k + 2) := ⟨i.val + 1, by omega⟩
    have hj : j.val + 1 < k + 2 := by dsimp [j]; omega
    exact rank_one_downdate_shift A B hA hB w t hAB j hj

lemma rank_one_padded_lists {k : ℕ} (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin (k + 2) → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hAB : B = A - t • vecMulVec w w) : InterlacingLists (paddedTail hA) (paddedInterior hB) := by
  exact (rank_one_interior_lists A B hA hB w t ht hAB).insert_same 0

lemma ordered_sum_split {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∑ i, f (orderedValue hA i)) = f (orderedValue hA 0) +
      ((tailEigenvalues hA).map f).sum := by
  rw [Fin.sum_univ_succ]
  simp only [tailEigenvalues, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rfl

lemma ordered_sum_interior {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∑ i, f (orderedValue hA i)) = f (orderedValue hA 0) +
      ((interiorEigenvalues hA).map f).sum + f (orderedValue hA (Fin.last (k + 1))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [interiorEigenvalues, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have hidx (i : Fin k) : i.castSucc.succ = (⟨i.val + 1, by omega⟩ : Fin (k + 2)) := by
    apply Fin.ext
    change i.val + 1 = i.val + 1
    rfl
  have hlast : (Fin.last k).succ = (Fin.last (k + 1) : Fin (k + 2)) := by
    apply Fin.ext
    change k + 1 = k + 1
    rfl
  simp only [hidx, hlast, add_assoc]

lemma ordered_prod_split {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∏ i, f (orderedValue hA i)) = f (orderedValue hA 0) *
      ((tailEigenvalues hA).map f).prod := by
  rw [Fin.prod_univ_succ]
  simp only [tailEigenvalues, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rfl

lemma ordered_prod_interior {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∏ i, f (orderedValue hA i)) = f (orderedValue hA 0) *
      ((interiorEigenvalues hA).map f).prod * f (orderedValue hA (Fin.last (k + 1))) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [interiorEigenvalues, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  have hidx (i : Fin k) : i.castSucc.succ = (⟨i.val + 1, by omega⟩ : Fin (k + 2)) := by
    apply Fin.ext
    change i.val + 1 = i.val + 1
    rfl
  have hlast : (Fin.last k).succ = (Fin.last (k + 1) : Fin (k + 2)) := by
    apply Fin.ext
    change k + 1 = k + 1
    rfl
  simp only [hidx, hlast, mul_assoc]

lemma zero_padding_sum (xs : List ℝ) : (insertDescending 0 xs).sum = xs.sum := by
  have h := insertDescending_sum_map 0 xs id
  simpa only [List.map_id, id_eq, zero_add] using h

lemma zero_padding_sq (xs : List ℝ) :
    ((insertDescending 0 xs).map (fun x => x ^ 2)).sum = (xs.map (fun x => x ^ 2)).sum := by
  rw [insertDescending_sum_map]
  norm_num

lemma zero_padding_prod (xs : List ℝ) (p : ℝ) :
    ((insertDescending 0 xs).map (fun x => p - x)).prod = p * (xs.map (fun x => p - x)).prod := by
  rw [insertDescending_prod_map, sub_zero]

lemma paddedTail_sum {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hA : A.IsHermitian) :
    (paddedTail hA).sum = A.trace - orderedValue hA 0 := by
  rw [paddedTail, zero_padding_sum]
  have h := ordered_sum_split A hA id
  simp only [List.map_id, id_eq] at h
  rw [← ordered_trace A hA] at h
  linarith

lemma paddedInterior_sum {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) : (paddedInterior hA).sum =
      A.trace - orderedValue hA 0 - orderedValue hA (Fin.last (k + 1)) := by
  rw [paddedInterior, zero_padding_sum]
  have h := ordered_sum_interior A hA id
  simp only [List.map_id, id_eq] at h
  rw [← ordered_trace A hA] at h
  linarith

lemma paddedTail_sq {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (hA : A.IsHermitian) :
    ((paddedTail hA).map (fun x => x ^ 2)).sum = frobeniusSq A - orderedValue hA 0 ^ 2 := by
  rw [paddedTail, zero_padding_sq]
  have h := ordered_sum_split A hA (fun x => x ^ 2)
  rw [← ordered_frobenius A hA] at h
  linarith

lemma paddedInterior_sq {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) : ((paddedInterior hA).map (fun x => x ^ 2)).sum =
      frobeniusSq A - orderedValue hA 0 ^ 2 - orderedValue hA (Fin.last (k + 1)) ^ 2 := by
  rw [paddedInterior, zero_padding_sq]
  have h := ordered_sum_interior A hA (fun x => x ^ 2)
  rw [← ordered_frobenius A hA] at h
  linarith

end NLA.SP08.Proof

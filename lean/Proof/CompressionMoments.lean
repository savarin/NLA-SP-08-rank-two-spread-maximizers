/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixData
public import Proof.PrincipalLower

/-! Endpoint identification and spectral moments used by the small compressions. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma paddedTail_endpoints {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (ys : List ℝ) (D : AlternatingEndpoints (paddedTail hH) ys) :
    D.hi = max (orderedValue hH 1) 0 ∧
      D.lo = min (orderedValue hH (Fin.last (k + 1))) 0 := by
  have hlastmem : orderedValue hH (Fin.last (k + 1)) ∈ paddedTail hH := by
    apply (insertDescending_mem 0 _ (tailEigenvalues hH)).mpr
    right
    apply List.mem_ofFn.mpr
    refine ⟨Fin.last k, ?_⟩
    congr 1
  have hzero := D.bounds 0 (paddedTail_zero_mem H hH)
  have hsecond := D.bounds _ (paddedTail_second_mem H hH)
  have hlast := D.bounds _ hlastmem
  have hupper : ∀ x ∈ paddedTail hH, x ≤ max (orderedValue hH 1) 0 := by
    intro x hx
    rcases (insertDescending_mem 0 x (tailEigenvalues hH)).mp hx with rfl | hx
    · exact le_max_right _ _
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (orderedValue_antitone hH (by change 1 ≤ i.val + 1; omega)).trans (le_max_left _ _)
  have hlower : ∀ x ∈ paddedTail hH, min (orderedValue hH (Fin.last (k + 1))) 0 ≤ x := by
    intro x hx
    rcases (insertDescending_mem 0 x (tailEigenvalues hH)).mp hx with rfl | hx
    · exact min_le_right _ _
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (min_le_left _ _).trans
        (orderedValue_antitone hH (by change i.val + 1 ≤ k + 1; omega))
  exact ⟨le_antisymm (hupper _ D.hi_mem) (max_le hsecond.2 hzero.2),
    le_antisymm (le_min hlast.1 hzero.1) (hlower _ D.lo_mem)⟩

lemma four_eigenvalue_squares_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    orderedValue hA i ^ 2 + orderedValue hA j ^ 2 +
      orderedValue hA k ^ 2 + orderedValue hA l ^ 2 ≤ frobeniusSq A := by
  classical
  rw [ordered_frobenius A hA]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j, k, l} : Finset (Fin n)))
    (fun r _ _ => sq_nonneg (orderedValue hA r))
  have he : (∑ r ∈ ({i, j, k, l} : Finset (Fin n)), orderedValue hA r ^ 2) =
      orderedValue hA i ^ 2 + orderedValue hA j ^ 2 +
        orderedValue hA k ^ 2 + orderedValue hA l ^ 2 := by
    simp [hij, hik, hil, hjk, hjl, hkl]
    ring
  rw [he] at hs
  exact hs

lemma padded_rho_third_lower {n : ℕ} (H : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (hH : H.IsHermitian) (ys : List ℝ) (D : AlternatingEndpoints (paddedTail hH) ys)
    (hsecond : 0 ≤ orderedValue hH 1) (hbottom : orderedValue hH (Fin.last (n + 3)) ≤ 0) :
    orderedValue hH 2 ^ 2 ≤ frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2 := by
  have he := paddedTail_endpoints H hH ys D
  rw [max_eq_left hsecond, min_eq_left hbottom] at he
  rw [he.1, he.2]
  have hv0 : (0 : Fin (n + 4)).val = 0 := rfl
  have hv1 : (1 : Fin (n + 4)).val = 1 := by
    change 1 % (n + 4) = 1
    exact Nat.mod_eq_of_lt (by omega : 1 < n + 4)
  have hv2 : (2 : Fin (n + 4)).val = 2 := by
    change 2 % (n + 4) = 2
    exact Nat.mod_eq_of_lt (by omega : 2 < n + 4)
  have hvlast : (Fin.last (n + 3)).val = n + 3 := rfl
  have h01 : (0 : Fin (n + 4)) ≠ 1 := by
    intro he; have hh := congrArg (fun q : Fin (n + 4) => q.val) he
    rw [hv0, hv1] at hh
    omega
  have h02 : (0 : Fin (n + 4)) ≠ 2 := by
    intro he; have hh := congrArg (fun q : Fin (n + 4) => q.val) he
    rw [hv0, hv2] at hh
    omega
  have h03 : (0 : Fin (n + 4)) ≠ Fin.last (n + 3) := by
    intro h
    have hh := congrArg (fun q : Fin (n + 4) => q.val) h
    change 0 = n + 3 at hh
    omega
  have h12 : (1 : Fin (n + 4)) ≠ 2 := by
    intro he; have hh := congrArg (fun q : Fin (n + 4) => q.val) he
    rw [hv1, hv2] at hh
    omega
  have h13 : (1 : Fin (n + 4)) ≠ Fin.last (n + 3) := by
    intro he; have hh := congrArg (fun q : Fin (n + 4) => q.val) he
    rw [hv1, hvlast] at hh
    omega
  have h23 : (2 : Fin (n + 4)) ≠ Fin.last (n + 3) := by
    intro he; have hh := congrArg (fun q : Fin (n + 4) => q.val) he
    rw [hv2, hvlast] at hh
    omega
  have hs := four_eigenvalue_squares_le_frobenius H hH 0 1 2 (Fin.last (n + 3))
    h01 h02 h03 h12 h13 h23
  linarith

lemma compressed_middle_square_bound {n : ℕ} (A : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ)
    (hA : A.IsHermitian) (f : Fin 4 ↪ Fin (n + 4))
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hupper : u ≤ orderedValue (hA.submatrix f) 1)
    (hlower : orderedValue (hA.submatrix f) 2 ≤ -v) :
    u ^ 2 + v ^ 2 ≤ frobeniusSq A - orderedValue hA 0 ^ 2 -
      orderedValue hA (Fin.last (n + 3)) ^ 2 := by
  have h1 := principal_compression_ordered_le f A hA (hA.submatrix f) 1
  have h2 := principal_compression_ordered_lower f A hA (hA.submatrix f) 2
  change orderedValue (hA.submatrix f) 1 ≤ orderedValue hA 1 at h1
  have hind : (⟨n + 4 - 4 + (2 : Fin 4).val,
      by change n + 4 - 4 + 2 < n + 4; omega⟩ : Fin (n + 4)) = ⟨n + 2, by omega⟩ := by
    apply Fin.ext
    change n + 4 - 4 + 2 = n + 2
    omega
  rw [hind] at h2
  have hs := four_eigenvalue_squares_le_frobenius A hA 0 1 ⟨n + 2, by omega⟩
    (Fin.last (n + 3))
    (by intro h; have hh := congrArg Fin.val h; change 0 = 1 % (n + 4) at hh;
        rw [Nat.mod_eq_of_lt (by omega : 1 < n + 4)] at hh; omega)
    (by intro h; have hh := congrArg Fin.val h; change 0 = n + 2 at hh; omega)
    (by intro h; have hh := congrArg Fin.val h; change 0 = n + 3 at hh; omega)
    (by intro h; have hh := congrArg Fin.val h; change 1 % (n + 4) = n + 2 at hh;
        rw [Nat.mod_eq_of_lt (by omega : 1 < n + 4)] at hh; omega)
    (by intro h; have hh := congrArg Fin.val h; change 1 % (n + 4) = n + 3 at hh;
        rw [Nat.mod_eq_of_lt (by omega : 1 < n + 4)] at hh; omega)
    (by intro h; have hh := congrArg Fin.val h; change n + 2 = n + 3 at hh; omega)
  nlinarith

end NLA.SP08.Proof

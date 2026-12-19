/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PerronVector
public import Proof.ThresholdWords
public import Proof.CutStructure

/-! Positive top vectors and the actual maximizer's threshold-word sign sets (§6.2). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma positive_unit_eigenvector_strict {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hunit : w ⬝ᵥ w = 1) (q : ℝ) (heigen : A *ᵥ w = q • w) : ∀ i, 0 < w i := by
  have hsum := nonnegative_unit_sum_pos w hw hunit
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hsum
  intro i
  have hrow : 0 < (A *ᵥ w) i := by
    change 0 < ∑ j, A i j * w j
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hA i j).le (hw j))
      ⟨j, Finset.mem_univ j, mul_pos (hA i j) hj⟩
  have he := congrFun heigen i
  change (A *ᵥ w) i = q * w i at he
  by_contra h
  have hz : w i = 0 := le_antisymm (le_of_not_gt h) (hw i)
  rw [hz, mul_zero] at he
  linarith

lemma real_symmetric_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  have ht : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA
  rw [dotProduct_mulVec]
  have hv : x ᵥ* A = A *ᵥ x := by
    nth_rw 1 [← ht]
    exact Matrix.vecMul_transpose A x
  rw [hv]

lemma positive_extremePair_exists {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hentries : ∀ i j, 0 < A i j) (hs : 0 < spread A hA) :
    ∃ p : ExtremePair A hA, ∀ i, 0 < p.x i := by
  obtain ⟨x, hx, hxunit, hxeigen⟩ := nonnegative_top_eigenvector hn A hA
    (fun i j => (hentries i j).le)
  have hxpos := positive_unit_eigenvector_strict A hentries x hx hxunit _ hxeigen
  have hne : (Set.range hA.eigenvalues).Nonempty := ⟨_, ⟨⟨0, hn⟩, rfl⟩⟩
  obtain ⟨i, hi⟩ := hne.csInf_mem (Set.finite_range hA.eigenvalues)
  let y : Fin n → ℝ := hA.eigenvectorBasis i
  have hy : y ⬝ᵥ y = 1 := eigenvector_dot_self A hA i
  have hyeigen : A *ᵥ y = sInf (Set.range hA.eigenvalues) • y := by
    rw [hA.mulVec_eigenvectorBasis, hi]
  have hperp : x ⬝ᵥ y = 0 := by
    have heq := real_symmetric_dot A hA x y
    rw [hxeigen, hyeigen, dotProduct_smul, smul_dotProduct] at heq
    simp only [smul_eq_mul] at heq
    have hprod : spread A hA * (x ⬝ᵥ y) = 0 := by dsimp [spread]; nlinarith
    exact (mul_eq_zero.mp hprod).resolve_left hs.ne'
  exact ⟨⟨x, y, hxunit, hy, hperp, hxeigen, hyeigen⟩, hxpos⟩

lemma maximizer_lower_endpoint_iff {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (i j : Fin n) :
    A i j = a ↔ p.x i * p.x j < p.y i * p.y j := by
  have hn := maximizer_has_no_ties a ha A hA hbox hmax p i j
  have hs := maximizer_endpoint_signs a ha A hA hbox hmax p i j
  dsimp [rayleighCoefficient] at hn hs
  constructor
  · intro heq
    by_contra h
    have hp : 0 < p.x i * p.x j - p.y i * p.y j := by
      have hle := le_of_not_gt h
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · linarith
      · exact hpos
    have hone := hs.2 hp
    rw [heq] at hone
    linarith
  · intro h
    exact hs.1 (sub_neg.mpr h)

lemma ratio_threshold_iff (xi xj yi yj : ℝ) (hxi : 0 < xi) (hxj : 0 < xj)
    (hy : 0 < yi * yj) : 1 < (|yi| / xi) * (|yj| / xj) ↔ xi * xj < yi * yj := by
  rw [div_mul_div_comm, ← abs_mul, abs_of_pos hy, lt_div_iff₀ (mul_pos hxi hxj), one_mul]

lemma maximizer_sign_set_word {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, ∀ j ∈ s, 0 < p.y i * p.y j) :
    ∃ word : List (Fin n × RunKind),
      (word.map Prod.fst).Nodup ∧ (∀ i, i ∈ word.map Prod.fst ↔ i ∈ s) ∧
        ∀ i ∈ s, ∀ j ∈ s, wordEdge word i j ↔ A i j = a := by
  obtain ⟨word, hword⟩ := threshold_word_representation (fun i => |p.y i| / p.x i) s
    (fun i _ => div_nonneg (abs_nonneg _) (hx i).le)
  refine ⟨word, hword.1, hword.2.1, ?_⟩
  intro i hi j hj
  rw [hword.2.2 i hi j hj, ratio_threshold_iff _ _ _ _ (hx i) (hx j) (hs i hi j hj),
    maximizer_lower_endpoint_iff a ha A hA hbox hmax p i j]

end NLA.SP08.Proof

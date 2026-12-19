/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.EigenvalueLists

/-! Endpoint removal and moment/product comparisons for the padded lists (§3.3). -/

@[expose] public section

namespace NLA.SP08.Proof

structure AlternatingEndpoints (xs ys : List ℝ) where
  hi : ℝ
  lo : ℝ
  middle : List ℝ
  longer_eq : xs = hi :: (middle ++ [lo])
  interior : InterlacingLists ys middle
  bounds : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi

lemma insertDescending_length (x : ℝ) (xs : List ℝ) :
    (insertDescending x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [insertDescending]
      split <;> simp only [List.length_cons, ih, Nat.add_assoc]

lemma InterlacingLists.length_eq {xs ys : List ℝ} (h : InterlacingLists xs ys) :
    xs.length = ys.length + 1 := by
  induction h with
  | single x => rfl
  | step _ _ _ ih => simp only [List.length_cons] at ih ⊢; omega

lemma alternating_endpoints_exist (xs ys : List ℝ) (h : InterlacingLists xs ys)
    (hlength : 2 ≤ xs.length) : Nonempty (AlternatingEndpoints xs ys) := by
  have hys : ys ≠ [] := by
    intro hy
    have hl := h.length_eq
    rw [hy, List.length_nil] at hl
    omega
  cases hxs : xs with
  | nil => simp only [hxs, List.length_nil] at hlength; omega
  | cons a tail =>
      rw [hxs] at h
      obtain ⟨middle, b, htail, hmid, hb⟩ := InterlacingLists.remove_endpoints ys a tail h hys
      exact ⟨⟨a, b, middle, by rw [htail], hmid, by simpa only [hxs] using hb⟩⟩

noncomputable def AlternatingEndpoints.delta {xs ys : List ℝ} (_D : AlternatingEndpoints xs ys) :
    ℝ := xs.sum - ys.sum

noncomputable def AlternatingEndpoints.survivor {xs ys : List ℝ} (D : AlternatingEndpoints xs ys) :
    ℝ := ys.sum - D.middle.sum

lemma AlternatingEndpoints.survivor_eq {xs ys : List ℝ} (D : AlternatingEndpoints xs ys) :
    D.survivor = D.hi + D.lo - D.delta := by
  have heq := congrArg List.sum D.longer_eq
  simp only [List.sum_cons, List.sum_append, List.sum_nil, add_zero] at heq
  dsimp [survivor, delta]
  linarith

lemma AlternatingEndpoints.shorter_bounds {xs ys : List ℝ} (D : AlternatingEndpoints xs ys)
    (h : InterlacingLists xs ys) : ∀ y ∈ ys, D.lo ≤ y ∧ y ≤ D.hi :=
  h.shorter_bounds D.lo D.hi D.bounds

lemma AlternatingEndpoints.comparison {xs ys : List ℝ} (D : AlternatingEndpoints xs ys)
    (h : InterlacingLists xs ys) (p : ℝ) (hp : D.hi ≤ p) :
    (D.lo ≤ D.delta ∧ D.delta ≤ D.hi) ∧ (D.lo ≤ D.survivor ∧ D.survivor ≤ D.hi) ∧
      D.survivor ^ 2 + (D.middle.map (fun x => x ^ 2)).sum ≤ (ys.map (fun y => y ^ 2)).sum ∧
      (ys.map (fun y => p - y)).prod ≤
        (p - D.survivor) * (D.middle.map (fun x => p - x)).prod := by
  have hfirst := interlacing_list_comparison xs ys h D.lo D.hi p D.bounds hp
  have hsecond := interlacing_list_comparison ys D.middle D.interior D.lo D.hi p
    (D.shorter_bounds h) hp
  exact ⟨⟨hfirst.1, hfirst.2.1⟩, ⟨hsecond.1, hsecond.2.1⟩, hsecond.2.2⟩

lemma AlternatingEndpoints.hi_mem {xs ys : List ℝ} (D : AlternatingEndpoints xs ys) :
    D.hi ∈ xs := by
  have heq := congrArg (fun zs : List ℝ => D.hi ∈ zs) D.longer_eq
  exact Eq.mpr heq (by simp)

lemma AlternatingEndpoints.lo_mem {xs ys : List ℝ} (D : AlternatingEndpoints xs ys) :
    D.lo ∈ xs := by
  have heq := congrArg (fun zs : List ℝ => D.lo ∈ zs) D.longer_eq
  exact Eq.mpr heq (by simp)

lemma AlternatingEndpoints.product_eq {xs ys : List ℝ} (D : AlternatingEndpoints xs ys) (p : ℝ) :
    (xs.map (fun x => p - x)).prod =
      (p - D.hi) * (p - D.lo) * (D.middle.map (fun x => p - x)).prod := by
  conv_lhs => rw [D.longer_eq]
  simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons,
    List.prod_append, List.prod_nil, mul_one]
  ring

lemma AlternatingEndpoints.middle_sq {xs ys : List ℝ} (D : AlternatingEndpoints xs ys) :
    (D.middle.map (fun x => x ^ 2)).sum = (xs.map (fun x => x ^ 2)).sum - D.hi ^ 2 - D.lo ^ 2 := by
  have heq := congrArg (fun zs : List ℝ => (zs.map (fun x => x ^ 2)).sum) D.longer_eq
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons,
    List.sum_append, List.sum_nil, add_zero] at heq
  linarith

lemma AlternatingEndpoints.middle_product_pos {xs ys : List ℝ} (D : AlternatingEndpoints xs ys)
    (p : ℝ) (hp : D.hi < p) : 0 < (D.middle.map (fun x => p - x)).prod := by
  apply List.prod_pos
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hxlong : x ∈ xs := by rw [D.longer_eq]; simp [hx]
  exact sub_pos.mpr (lt_of_le_of_lt (D.bounds x hxlong).2 hp)

lemma rank_one_padded_endpoints {k : ℕ} (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (w : Fin (k + 2) → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hAB : B = A - t • Matrix.vecMulVec w w) :
    Nonempty (AlternatingEndpoints (paddedTail hA) (paddedInterior hB)) := by
  apply alternating_endpoints_exist _ _ (rank_one_padded_lists A B hA hB w t ht hAB)
  simp only [paddedTail, insertDescending_length, tailEigenvalues, List.length_ofFn]
  omega

lemma paddedTail_upper {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) (hp : 0 ≤ orderedValue hA 0) :
    ∀ x ∈ paddedTail hA, x ≤ orderedValue hA 0 := by
  intro x hx
  rcases (insertDescending_mem 0 x (tailEigenvalues hA)).mp hx with rfl | hx
  · exact hp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact orderedValue_antitone hA (by change 0 ≤ i.val + 1; omega)

lemma paddedTail_second_mem {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) : orderedValue hA 1 ∈ paddedTail hA := by
  apply (insertDescending_mem 0 _ (tailEigenvalues hA)).mpr
  right
  apply List.mem_ofFn.mpr
  exact ⟨0, rfl⟩

lemma paddedTail_zero_mem {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) : (0 : ℝ) ∈ paddedTail hA := by
  exact (insertDescending_mem 0 0 (tailEigenvalues hA)).mpr (Or.inl rfl)

end NLA.SP08.Proof

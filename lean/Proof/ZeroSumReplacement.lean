/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ZeroSumCase
public import Proof.ReplacementTwoCliques
public import Proof.PositiveMaximizerSigns
public import Proof.PositiveSidePressure
public import Proof.MaskedResolvent

/-! The zero-sum replacement (§6.6): each sign side carries mass at least one, and two cliques
of mass one with isolates have bottom eigenvalue `-1`. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A nonnegative nonzero fixed vector of `K` on its support, with kernel entries at most one,
has support mass at least one: compare the largest coordinate with its own equation. -/
lemma fixed_support_mass_ge_one {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, D i j ≤ 1) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i)
    (i0 : Fin n) (hi0 : 0 < g i0) (heq : ∀ i, 0 < g i → kernelAction w D g i = g i) :
    1 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < g i), w i := by
  obtain ⟨m, -, hmax⟩ := Finset.univ.exists_max_image g ⟨i0, Finset.mem_univ _⟩
  have hm : 0 < g m := lt_of_lt_of_le hi0 (hmax i0 (Finset.mem_univ _))
  have hbound :
      kernelAction w D g m ≤ (∑ i ∈ Finset.univ.filter (fun i => 0 < g i), w i) * g m := by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with hj
    · have h1 := mul_le_mul_of_nonneg_right (hD m j) (hg j)
      have h2 : D m j * g j ≤ g m := by linarith [hmax j (Finset.mem_univ _)]
      exact mul_le_mul_of_nonneg_left h2 (hw j)
    · have hz : g j = 0 := le_antisymm (not_lt.mp hj) (hg j)
      simp [hz]
  rw [heq m hm] at hbound
  by_contra h
  push Not at h
  nlinarith

/-- The bottom bridge with the quadratic bound `x·Hx ≤ x·x` in place of eigenvalue bounds. -/
lemma complement_bottom_of_quadratic {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hH : H.IsHermitian) (hquad : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ x ⬝ᵥ x) (beta : ℝ) (hb : 0 < beta)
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
    have hq := negative_weighted_quadratic H beta u x
    have hHx := hquad x
    have hcoeff : 0 ≤ 1 / beta := div_nonneg (by norm_num) hb.le
    have hsq := mul_nonneg hcoeff (sq_nonneg (x ⬝ᵥ u))
    rw [hx] at hHx
    linarith

/-- The zero-sum replacement: two cliques of mass one and isolates of mass `N-2`, with update
`sqrt(mass)`, have bottom eigenvalue `-1`; the witness is the difference of the clique cells.
The bound holds for every `N`; the replacement is a cell array when `N ≥ 2`. -/
lemma zero_sum_two_clique_bottom (N beta : ℝ) (hbeta : 0 < beta) :
    orderedValue (weightedComplement_isHermitian (diagonal ![1, 1, 0])
      (isHermitian_diagonal_of_self_adjoint ![1, 1, 0] (by simp [IsSelfAdjoint, star_trivial]))
      beta ![1, 1, Real.sqrt (N - 2)]).neg (Fin.last 2) = -1 := by
  refine complement_bottom_of_quadratic (diagonal ![1, 1, 0])
    (isHermitian_diagonal_of_self_adjoint ![1, 1, 0] (by simp [IsSelfAdjoint, star_trivial]))
    (fun x => ?_) beta hbeta _ ![1, -1, 0] ?_ ?_
  · have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
    rw [diagonal_three_quadratic, hxx]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 2)]
  · intro h
    have := congrFun h 0
    simp at this
  · apply fixed_orthogonal_witness
    · ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    · simp [dotProduct, Fin.sum_univ_three]

/-- The zero-sum case at a maximizer (§6.6): with `x > 0`, bottom eigenvalue `-(1-a) r < 0` and
`Σ y = 0`, both sign sides have mass at least one for cell masses `1/r`, they fit in `n/r`, and
the two unit cliques with isolates of mass `n/r-2` have bottom eigenvalue `-1`. -/
lemma zero_sum_maximizer_replacement {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    1 ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < p.y i), 1 / r ∧
      1 ≤ ∑ _i ∈ Finset.univ.filter (fun i => p.y i < 0), 1 / r ∧
      (∑ _i ∈ Finset.univ.filter (fun i => 0 < p.y i), 1 / r) +
        ∑ _i ∈ Finset.univ.filter (fun i => p.y i < 0), 1 / r ≤ n * (1 / r) ∧
      orderedValue (weightedComplement_isHermitian (diagonal ![1, 1, 0])
        (isHermitian_diagonal_of_self_adjoint ![1, 1, 0] (by simp [IsSelfAdjoint, star_trivial]))
        (1 - a) ![1, 1, Real.sqrt (n * (1 / r) - 2)]).neg (Fin.last 2) = -1 := by
  intro r
  set H := endpointDeficit a A
  set y := p.y
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hD : ∀ i j, H i j ≤ 1 := by
    intro i j
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hfix : ∀ i, kernelAction (fun _ => 1 / r) H y i = y i := by
    intro i
    have hrowA : (A *ᵥ y) i = (∑ j, y j) - (1 - a) * (H *ᵥ y) i := by
      have h := binaryComplement_mulVec a H y i
      rwa [binaryComplement_endpointDeficit a ha A] at h
    have h := congrFun p.bottom_eigen i
    rw [hrowA, hY] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hlam : sInf (Set.range hA.eigenvalues) = -(1 - a) * r := by
      simp only [r]
      field_simp
    rw [hlam] at h
    have hHy : (H *ᵥ y) i = r * y i := by
      have h' : (1 - a) * ((H *ᵥ y) i - r * y i) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h0 | h0
      · linarith
      · linarith
    have hk : kernelAction (fun _ => 1 / r) H y i = 1 / r * (H *ᵥ y) i := by
      simp only [kernelAction, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hk, hHy]
    field_simp
  have hcut : ∀ i j, y i * y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha A hA hbox hmax p hx i j hij
  obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := orthogonal_both_signs p.x y hx p.perpendicular
    (fun h => by
      have hu : y ⬝ᵥ y = 1 := p.y_unit
      rw [h, dotProduct_zero] at hu
      exact zero_ne_one hu)
  -- the positive part
  set t : Fin n → ℝ := fun i => if 0 < y i then y i else 0
  have ht : ∀ i, 0 ≤ t i := fun _ => by simp only [t]; split_ifs with h <;> linarith
  have htpos : ∀ i, 0 < t i ↔ 0 < y i := by
    intro i
    simp only [t]
    split_ifs with h <;> simp [h]
  have htfix : ∀ i, 0 < t i → kernelAction (fun _ => 1 / r) H t i = t i := by
    intro i hti
    have hyi : 0 < y i := (htpos i).mp hti
    have hsplit : kernelAction (fun _ => 1 / r) H y i = kernelAction (fun _ => 1 / r) H t i := by
      simp only [kernelAction, t]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : 0 < y j
      · simp only [hj, ite_true]
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hneg
        · simp [h0]
        · simp only [hcut i j (mul_neg_of_pos_of_neg hyi hneg), hj, ite_false]
          ring
    rw [← hsplit, hfix i]
    simp only [t, hyi, ite_true]
  have hP := fixed_support_mass_ge_one (fun _ => 1 / r) (fun _ => by positivity) H hD t ht i0
    ((htpos i0).mpr hi0) htfix
  -- the negative part
  set g : Fin n → ℝ := fun i => if y i < 0 then -y i else 0
  have hg : ∀ i, 0 ≤ g i := fun _ => by simp only [g]; split_ifs with h <;> linarith
  have hgpos : ∀ i, 0 < g i ↔ y i < 0 := by
    intro i
    simp only [g]
    split_ifs with h <;> simp [h]
  have hgfix : ∀ i, 0 < g i → kernelAction (fun _ => 1 / r) H g i = g i := by
    intro i hgi
    have hyi : y i < 0 := (hgpos i).mp hgi
    have hsplit : kernelAction (fun _ => 1 / r) H y i =
        -kernelAction (fun _ => 1 / r) H g i := by
      simp only [kernelAction, g, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : y j < 0
      · simp only [hj, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · simp [← h0]
        · simp only [hcut i j (mul_neg_of_neg_of_pos hyi hpos), hj, ite_false]
          ring
    have := hfix i
    simp only [g, hyi, ite_true]
    linarith
  have hQ := fixed_support_mass_ge_one (fun _ => 1 / r) (fun _ => by positivity) H hD g hg j0
    ((hgpos j0).mpr hj0) hgfix
  have hfP : Finset.univ.filter (fun i => 0 < t i) = Finset.univ.filter (fun i => 0 < y i) := by
    ext i
    simp [htpos i]
  have hfQ : Finset.univ.filter (fun i => 0 < g i) = Finset.univ.filter (fun i => y i < 0) := by
    ext i
    simp [hgpos i]
  rw [hfP] at hP
  rw [hfQ] at hQ
  refine ⟨hP, hQ, ?_, zero_sum_two_clique_bottom _ (1 - a) hb⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < y i)
    (fun _ => 1 / r)
  have hsub : Finset.univ.filter (fun i => y i < 0) ⊆ Finset.univ.filter (fun i => ¬ 0 < y i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    linarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => le_of_lt (by positivity : (0 : ℝ) < 1 / r))
  have hU : ∑ _i : Fin n, 1 / r = n * (1 / r) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- At a zero-sum maximizer the bottom vector is fixed by the kernel with cell masses `1/r`. -/
lemma zero_sum_kernel_fixed {n : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (p : ExtremePair A hA)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) (i : Fin n) :
    kernelAction (fun _ => 1 / (-sInf (Set.range hA.eigenvalues) / (1 - a)))
      (endpointDeficit a A) p.y i = p.y i := by
  set r := -sInf (Set.range hA.eigenvalues) / (1 - a)
  set H := endpointDeficit a A
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hrowA : (A *ᵥ p.y) i = (∑ j, p.y j) - (1 - a) * (H *ᵥ p.y) i := by
    have h := binaryComplement_mulVec a H p.y i
    rwa [binaryComplement_endpointDeficit a ha A] at h
  have h := congrFun p.bottom_eigen i
  rw [hrowA, hY] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have hlam : sInf (Set.range hA.eigenvalues) = -(1 - a) * r := by
    simp only [r]
    field_simp
  rw [hlam] at h
  have hHy : (H *ᵥ p.y) i = r * p.y i := by
    have h' : (1 - a) * ((H *ᵥ p.y) i - r * p.y i) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · linarith
    · linarith
  have hk : kernelAction (fun _ => 1 / r) H p.y i = 1 / r * (H *ᵥ p.y) i := by
    simp only [kernelAction, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hk, hHy]
  field_simp

/-- The zero-sum roots (§6.6): at a maximizer with `x > 0`, negative bottom eigenvalue and
`Σ y = 0`, both sign sides of the bottom vector have Perron root exactly one. -/
lemma zero_sum_maximizer_roots {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let H := endpointDeficit a A
    sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (positiveMask p.y H)
      (positiveMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA))).eigenvalues) = 1 ∧
    sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r) (negativeMask p.y H)
      (negativeMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA))).eigenvalues) = 1 := by
  intro r H
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hfix : ∀ i, kernelAction (fun _ => 1 / r) H p.y i = p.y i :=
    zero_sum_kernel_fixed a ha A hA p hbottom hY
  have hcut : ∀ i j, p.y i * p.y j < 0 → H i j = 0 := fun i j hij =>
    positive_maximizer_cut a ha A hA hbox hmax p hx i j hij
  have hHnn : ∀ i j, 0 ≤ H i j := fun i j =>
    div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le
  obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := orthogonal_both_signs p.x p.y hx p.perpendicular
    (fun h => by
      have hu : p.y ⬝ᵥ p.y = 1 := p.y_unit
      rw [h, dotProduct_zero] at hu
      exact zero_ne_one hu)
  constructor
  · set t : Fin n → ℝ := fun i => if 0 < p.y i then p.y i else 0
    have ht : ∀ i, 0 ≤ t i := fun _ => by simp only [t]; split_ifs with h <;> linarith
    have heqP : ∀ i, kernelAction (fun _ => 1 / r) (positiveMask p.y H) t i = t i := by
      intro i
      by_cases hyi : 0 < p.y i
      · have hsplit : kernelAction (fun _ => 1 / r) H p.y i =
            kernelAction (fun _ => 1 / r) (positiveMask p.y H) t i := by
          simp only [kernelAction, positiveMask, t, hyi, true_and]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : 0 < p.y j
          · simp only [hj, ite_true]
          · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hneg
            · simp [h0]
            · simp only [hcut i j (mul_neg_of_pos_of_neg hyi hneg), hj, ite_false]
              ring
        rw [← hsplit, hfix i]
        simp only [t, hyi, ite_true]
      · simp [kernelAction, positiveMask, t, hyi]
    exact support_fixed_root_eq_one hn (fun _ => 1 / r) (fun _ => by positivity) _
      (positiveMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA))
      (fun i j => by unfold positiveMask; split_ifs <;> simp [hHnn i j]) t ht i0
      (by simp only [t, hi0, ite_true])
      (fun i j hti => by
        have : ¬ 0 < p.y i := fun h => by simp only [t, h, ite_true] at hti; linarith
        simp [positiveMask, this]) heqP
  · set g : Fin n → ℝ := fun i => if p.y i < 0 then -p.y i else 0
    have hg : ∀ i, 0 ≤ g i := fun _ => by simp only [g]; split_ifs with h <;> linarith
    have heqQ : ∀ i, kernelAction (fun _ => 1 / r) (negativeMask p.y H) g i = g i := by
      intro i
      by_cases hyi : p.y i < 0
      · have hfi := hfix i
        have hsplit : kernelAction (fun _ => 1 / r) H p.y i =
            -kernelAction (fun _ => 1 / r) (negativeMask p.y H) g i := by
          simp only [kernelAction, negativeMask, g, hyi, true_and, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : p.y j < 0
          · simp only [hj, ite_true]
            ring
          · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
            · simp [← h0]
            · simp only [hcut i j (mul_neg_of_neg_of_pos hyi hpos), hj, ite_false]
              ring
        simp only [g, hyi, ite_true]
        linarith
      · simp [kernelAction, negativeMask, g, hyi]
    exact support_fixed_root_eq_one hn (fun _ => 1 / r) (fun _ => by positivity) _
      (negativeMask_isHermitian p.y H (endpointDeficit_isHermitian a A hA))
      (fun i j => by unfold negativeMask; split_ifs <;> simp [hHnn i j]) g hg j0
      (by simp only [g, hj0, ite_true]; linarith)
      (fun i j hgi => by
        have : ¬ p.y i < 0 := fun h => by simp only [g, h, ite_true] at hgi; linarith
        simp [negativeMask, this]) heqQ

/-- The zero-sum cost saving on the positive side (§6.6): if `eta (N-1) < 1` with `N = n/r`, the
masked resolvent at `-eta` exists, is nonnegative, and the side's cost is at least the unit
clique cost `K_1 = 1/(1+eta)`. -/
lemma zero_sum_positive_side_cost {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) (eta : ℝ)
    (heta : 0 ≤ eta)
    (hsmall : eta * (n * (1 / (-sInf (Set.range hA.eigenvalues) / (1 - a))) - 1) < 1) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let D := positiveMask p.y (endpointDeficit a A)
    ∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction (fun _ => 1 / r) D g i = 1) ∧
      (∀ i, 0 ≤ g i) ∧ cliqueCost eta 1 ≤ weightedPair (fun _ => 1 / r) 1
        (kernelAction (fun _ => 1 / r) D g) := by
  intro r D
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨hP1, hQ1, hsum, -⟩ := zero_sum_maximizer_replacement a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨hroot, -⟩ := zero_sum_maximizer_roots hn a ha A hA hbox hmax p hx hbottom hY
  set S := Finset.univ.filter (fun i => 0 < p.y i)
  have hS : ∀ i j, j ∉ S → D i j = 0 := by
    intro i j hj
    have : ¬ 0 < p.y j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [D, positiveMask, this]
  have hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1 := by
    intro i j
    simp only [D, positiveMask]
    split_ifs
    · refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
      apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
    · exact ⟨le_rfl, zero_le_one⟩
  have hTP : ∑ _i ∈ S, 1 / r ≤ n * (1 / r) - 1 := by simp only [r]; linarith
  have hsmallS : eta * (∑ _i ∈ S, 1 / r) < 1 := by
    have h := mul_le_mul_of_nonneg_left hTP heta
    simp only [r] at h ⊢
    linarith
  obtain ⟨g, hg, hgb⟩ := masked_small_mass_resolvent_exists hn (fun _ => 1 / r)
    (fun _ => by positivity) D (positiveMask_isHermitian p.y _ (endpointDeficit_isHermitian a A hA))
    hD S hS eta heta hsmallS
  refine ⟨g, hg, fun i => (hgb i).1, ?_⟩
  exact replacement_clique_cost_lower hn (fun _ => 1 / r) (fun _ => by positivity) D
    (positiveMask_isHermitian p.y _ (endpointDeficit_isHermitian a A hA)) hD eta 1 heta
    zero_le_one (le_of_eq hroot.symm) g (fun i => (hgb i).1) hg

/-- The zero-sum cost saving on the negative side (§6.6): if `eta (N-1) < 1` with `N = n/r`, the
masked resolvent at `-eta` exists, is nonnegative, and the side's cost is at least the unit
clique cost `K_1 = 1/(1+eta)`. -/
lemma zero_sum_negative_side_cost {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : ∑ j, p.y j = 0) (eta : ℝ)
    (heta : 0 ≤ eta)
    (hsmall : eta * (n * (1 / (-sInf (Set.range hA.eigenvalues) / (1 - a))) - 1) < 1) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let D := negativeMask p.y (endpointDeficit a A)
    ∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction (fun _ => 1 / r) D g i = 1) ∧
      (∀ i, 0 ≤ g i) ∧ cliqueCost eta 1 ≤ weightedPair (fun _ => 1 / r) 1
        (kernelAction (fun _ => 1 / r) D g) := by
  intro r D
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  obtain ⟨hP1, hQ1, hsum, -⟩ := zero_sum_maximizer_replacement a ha A hA hbox hmax p hx hbottom hY
  obtain ⟨-, hroot⟩ := zero_sum_maximizer_roots hn a ha A hA hbox hmax p hx hbottom hY
  set S := Finset.univ.filter (fun i => p.y i < 0)
  have hS : ∀ i j, j ∉ S → D i j = 0 := by
    intro i j hj
    have : ¬ p.y j < 0 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [D, negativeMask, this]
  have hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1 := by
    intro i j
    simp only [D, negativeMask]
    split_ifs
    · refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
      apply (div_le_one hb).mpr
      linarith [(hbox i j).1]
    · exact ⟨le_rfl, zero_le_one⟩
  have hTP : ∑ _i ∈ S, 1 / r ≤ n * (1 / r) - 1 := by simp only [r]; linarith
  have hsmallS : eta * (∑ _i ∈ S, 1 / r) < 1 := by
    have h := mul_le_mul_of_nonneg_left hTP heta
    simp only [r] at h ⊢
    linarith
  obtain ⟨g, hg, hgb⟩ := masked_small_mass_resolvent_exists hn (fun _ => 1 / r)
    (fun _ => by positivity) D (negativeMask_isHermitian p.y _ (endpointDeficit_isHermitian a A hA))
    hD S hS eta heta hsmallS
  refine ⟨g, hg, fun i => (hgb i).1, ?_⟩
  exact replacement_clique_cost_lower hn (fun _ => 1 / r) (fun _ => by positivity) D
    (negativeMask_isHermitian p.y _ (endpointDeficit_isHermitian a A hA)) hD eta 1 heta
    zero_le_one (le_of_eq hroot.symm) g (fun i => (hgb i).1) hg

end NLA.SP08.Proof

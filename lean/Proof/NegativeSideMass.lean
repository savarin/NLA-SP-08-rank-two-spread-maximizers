/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ReplacementTwoCliques
public import Proof.PositiveSidePressure

/-! The resolvent mass of the negative side (§6.5): `T_Q ≤ U`, and for `T_Q<1` the comparison
`U-T_Q ≤ T_Q^2/(1-T_Q)` with the full clique, by a maximum-coordinate argument. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- A nonnegative solution of `K g = g - 1` on a set `S`, vanishing off `S`, with kernel entries
in `[0,1]`: its mass `U=Σ w g` is at least `T=Σ_S w`, and at most `T/(1-T)` when `T<1`. -/
lemma set_resolvent_mass {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (S : Finset (Fin n))
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (hoff : ∀ i ∉ S, g i = 0)
    (heq : ∀ i ∈ S, kernelAction w D g i = g i - 1) :
    ∑ i ∈ S, w i ≤ ∑ i, w i * g i ∧
      (∑ i ∈ S, w i < 1 →
        ∑ i, w i * g i - ∑ i ∈ S, w i ≤ (∑ i ∈ S, w i) ^ 2 / (1 - ∑ i ∈ S, w i)) := by
  have hrestrict : ∀ f : Fin n → ℝ, ∑ i, f i * g i = ∑ i ∈ S, f i * g i := by
    intro f
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    rw [hoff i hi, mul_zero]
  have hK : ∀ i, 0 ≤ kernelAction w D g i := fun i =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (mul_nonneg (hD i j).1 (hg j)))
  have hge : ∀ i ∈ S, 1 ≤ g i := fun i hi => by linarith [heq i hi, hK i]
  have hlow : ∑ i ∈ S, w i ≤ ∑ i, w i * g i := by
    rw [hrestrict]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [hw i, hge i hi]
  refine ⟨hlow, fun hT => ?_⟩
  set T := ∑ i ∈ S, w i
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hU : ∑ i, w i * g i = 0 := by rw [hrestrict, hS, Finset.sum_empty]
    simp only [T, hS, Finset.sum_empty] at hT ⊢
    rw [hU]
    norm_num
  · obtain ⟨m, hm, hmax⟩ := S.exists_max_image g hS
    have hT1 : 0 < 1 - T := by linarith
    have hupper : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) → ∑ i, f i * g i ≤ (∑ i ∈ S, f i) * g m := by
      intro f hf
      rw [hrestrict, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hf i))
    have hKm : kernelAction w D g m ≤ T * g m := by
      have h := hupper (fun j => w j * D m j) (fun j => mul_nonneg (hw j) (hD m j).1)
      have hle : ∑ i ∈ S, w i * D m i ≤ T :=
        Finset.sum_le_sum (fun i _ => by nlinarith [hw i, (hD m i).2])
      have hK' : kernelAction w D g m = ∑ j, w j * D m j * g j := by
        simp only [kernelAction, mul_assoc]
      rw [hK']
      calc
        _ ≤ (∑ i ∈ S, w i * D m i) * g m := h
        _ ≤ T * g m := mul_le_mul_of_nonneg_right hle (hg m)
    have hgm : g m * (1 - T) ≤ 1 := by linarith [heq m hm]
    have hU : ∑ i, w i * g i ≤ T * g m := hupper w hw
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => hw i)
    rw [le_div_iff₀ hT1]
    have h1 := mul_le_mul_of_nonneg_left hgm hT0
    nlinarith [mul_le_mul_of_nonneg_right hU hT1.le]

/-- The positive-sum replacement at a maximizer (§6.5). With `x > 0`, bottom eigenvalue
`-(1-a) r < 0` and a positive bottom sum, the cell masses `1/r` split into the positive and
negative sides of the scaled bottom vector `z`, of masses `TP+TQ=n/r`; `U ≥ TQ` is the resolvent
mass of the negative side, so `G_Q=U-TQ`. The pressure root `1<p≤min(2,TP)`, at most the
positive-side Perron root `q_P`, and the clique size `b ≤ TQ` exist, and the two-clique
replacement has bottom eigenvalue `-1`. -/
lemma positive_maximizer_replacement {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ j, p.y j) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TP := ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    TP + TQ = n * (1 / r) ∧ TQ ≤ U ∧ ∃ q b : ℝ, 1 < q ∧ q ≤ 2 ∧ q ≤ TP ∧
      q ≤ sSup (Set.range (weightedArray_isHermitian (fun _ => 1 / r)
        (positiveMask z (endpointDeficit a A))
        (positiveMask_isHermitian z _ (endpointDeficit_isHermitian a A hA))).eigenvalues) ∧
      q ^ 2 / (q - 1) = (TP + TQ) + (1 - a) + (U - TQ) ∧
      0 ≤ b ∧ b < 1 ∧ b ≤ TQ ∧ b ^ 2 / (1 - b) = U - TQ ∧
      orderedValue (weightedComplement_isHermitian (diagonal ![q, b, 0])
        (isHermitian_diagonal_of_self_adjoint ![q, b, 0] (by simp [IsSelfAdjoint, star_trivial]))
        (1 - a) ![Real.sqrt q, Real.sqrt b, Real.sqrt (TP + TQ - q - b)]).neg
          (Fin.last 2) = -1 := by
  intro r z0 TP0 TQ0 U0
  obtain ⟨hz, hsum, hnz, -⟩ :=
    positive_maximizer_negative_root hn a ha A hA hbox hmax p hx hbottom hY
  set H := endpointDeficit a A
  set z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
  have hb : 0 < 1 - a := sub_pos.mpr ha
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb
  have hc : 0 < (1 - a) * r / (∑ j, p.y j) := div_pos (mul_pos hb hr) hY
  have hD : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    refine ⟨div_nonneg (sub_nonneg.mpr (hbox i j).2) hb.le, ?_⟩
    apply (div_le_one hb).mpr
    linarith [(hbox i j).1]
  have hcut : ∀ i j, z i * z j < 0 → H i j = 0 := by
    intro i j hij
    apply positive_maximizer_cut a ha A hA hbox hmax p hx i j
    have hzz : z i * z j = ((1 - a) * r / (∑ j, p.y j)) ^ 2 * (p.y i * p.y j) := by
      simp only [z]
      ring
    rw [hzz] at hij
    by_contra hge
    push Not at hge
    linarith [mul_nonneg (sq_nonneg ((1 - a) * r / (∑ j, p.y j))) hge]
  obtain ⟨⟨i0, hi0⟩, -⟩ := orthogonal_both_signs p.x p.y hx p.perpendicular
    (fun h => by have := p.y_unit; rw [h, dotProduct_zero] at this; exact zero_ne_one this)
  have hzi0 : 0 < z i0 := mul_pos hc hi0
  obtain ⟨hB, hTP, hqP⟩ := positive_side_pressure H (endpointDeficit_isHermitian a A hA)
    (fun i j => (hD i j).2) r hr z hcut i0 hzi0 hz
  set t : Fin n → ℝ := fun i => if 0 < z i then z i else 0
  set g : Fin n → ℝ := fun i => if z i < 0 then -z i else 0
  set SQ := Finset.univ.filter (fun i => z i < 0)
  have hgeq : ∀ i ∈ SQ, kernelAction (fun _ => 1 / r) H g i = g i - 1 := by
    intro i hi
    have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
    have hsplit : kernelAction (fun _ => 1 / r) H z i =
        -kernelAction (fun _ => 1 / r) H g i := by
      simp only [kernelAction, g, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j < 0
      · simp only [hj, ite_true]
        ring
      · rcases eq_or_lt_of_le (not_lt.mp hj) with h0 | hpos
        · simp [← h0]
        · simp only [hcut i j (mul_neg_of_neg_of_pos hzi hpos), hj, ite_false]
          ring
    have hzi1 : kernelAction (fun _ => 1 / r) H z i = z i + 1 := hz i
    simp only [g, hzi, ite_true]
    linarith
  obtain ⟨hU, hcmp⟩ := set_resolvent_mass (fun _ => 1 / r) (fun _ => by positivity) H hD SQ g
    (fun i => by simp only [g]; split_ifs with h <;> linarith)
    (fun i hi => by
      have : ¬ z i < 0 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [g, this]) hgeq
  have hdiff : weightedPair (fun _ => 1 / r) 1 t - ∑ i, 1 / r * g i = 1 - a := by
    rw [← hsum]
    simp only [weightedPair, Pi.one_apply, mul_one, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [t, g]
    by_cases h1 : 0 < z i
    · have h2 : ¬ z i < 0 := by linarith
      simp only [h1, h2, ↓reduceIte]
      ring
    · by_cases h2 : z i < 0
      · simp only [h1, h2, ↓reduceIte]
        ring
      · have h0 : z i = 0 := by linarith [not_lt.mp h1, not_lt.mp h2]
        simp only [h1, h2, ↓reduceIte]
        rw [h0]
        ring
  have hTQ0 : 0 ≤ ∑ _i ∈ SQ, 1 / r := Finset.sum_nonneg (fun _ _ => by positivity)
  obtain ⟨q, b, hq1, hq2, hqp0, hqTP, hqpress, hb0, hb1, hbTQ, hbG, hbottom'⟩ :=
    replacement_parameters _ _ _ _ (1 - a) hb hB hTP hTQ0 hU hdiff hcmp
  have hN : (∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r) + ∑ _i ∈ SQ, 1 / r =
      n * (1 / r) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < z i)
      (fun _ => 1 / r)
    have hset : Finset.univ.filter (fun i => ¬ 0 < z i) = SQ := by
      ext i
      simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      constructor
      · intro h
        exact lt_of_le_of_ne h (hnz i)
      · exact le_of_lt
    rw [hset] at hsplit
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hN, hU, q, b, hq1, hq2, hqTP, hqp0.trans hqP, hqpress, hb0, hb1, hbTQ, hbG, hbottom'⟩

/-- Zero resolvent cost (§6.6): if `U = T` then the set carries no kernel edges and its clique size
is `b = 0`, so it falls in the two-clique case `K_Q = K_b = 0`, not the join case. This is the
set-restricted form of `resolvent_pressure_zero_iff`, with the clique size added. -/
lemma zero_resolvent_cost_no_edges {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (S : Finset (Fin n))
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (hoff : ∀ i ∉ S, g i = 0)
    (heq : ∀ i ∈ S, kernelAction w D g i = g i - 1)
    (hzero : ∑ i, w i * g i = ∑ i ∈ S, w i) :
    (∀ i ∈ S, ∀ j ∈ S, D i j = 0) ∧ ∀ b : ℝ, 0 ≤ b → b < 1 →
      b ^ 2 / (1 - b) = ∑ i, w i * g i - ∑ i ∈ S, w i → b = 0 := by
  have hK : ∀ i, 0 ≤ kernelAction w D g i := fun i =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (mul_nonneg (hD i j).1 (hg j)))
  have hge : ∀ i ∈ S, 1 ≤ g i := fun i hi => by linarith [heq i hi, hK i]
  have hrestrict : ∑ i, w i * g i = ∑ i ∈ S, w i * g i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    rw [hoff i hi, mul_zero]
  have hone : ∀ i ∈ S, g i = 1 := by
    have hsum : ∑ i ∈ S, w i * (g i - 1) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hw i).le (by linarith [hge i hi]))).mp hsum
    intro i hi
    rcases mul_eq_zero.mp (hall i hi) with h | h
    · exact absurd h (hw i).ne'
    · linarith
  refine ⟨fun i hi j hj => ?_, fun b hb0 hb1 hbG => ?_⟩
  · have hKi : kernelAction w D g i = 0 := by rw [heq i hi, hone i hi]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hw k).le (mul_nonneg (hD i k).1 (hg k)))).mp hKi
    have hj0 := hall j (Finset.mem_univ j)
    rw [hone j hj, mul_one] at hj0
    rcases mul_eq_zero.mp hj0 with h | h
    · exact absurd h (hw j).ne'
    · exact h
  · rw [hzero, sub_self] at hbG
    exact negative_clique_size_unique b 0 0 ⟨hb0, hb1⟩ ⟨le_rfl, by norm_num⟩ hbG (by norm_num)

end NLA.SP08.Proof

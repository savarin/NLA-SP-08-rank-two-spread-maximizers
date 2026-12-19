/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ZeroSumReplacement
public import Proof.NegativeSideMass
public import Proof.PositiveNormalization

/-! The orientation of the bottom vector in the positive branch (§§6.5–6.6): at a maximizer with
`0<a<1` there is an extreme pair with `x>0`, negative bottom eigenvalue and `Σ y ≥ 0`, so the
positive-sum and zero-sum replacements exhaust the cases. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Replacing the bottom vector by its negative keeps an extreme pair. -/
def ExtremePair.negY {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsHermitian}
    (p : ExtremePair A hA) : ExtremePair A hA where
  x := p.x
  y := -p.y
  x_unit := p.x_unit
  y_unit := by rw [neg_dotProduct, dotProduct_neg, neg_neg]; exact p.y_unit
  perpendicular := by rw [dotProduct_neg, p.perpendicular, neg_zero]
  top_eigen := p.top_eigen
  bottom_eigen := by rw [Matrix.mulVec_neg, p.bottom_eigen, smul_neg]

/-- The positive-branch orientation: an extreme pair with `x>0`, negative bottom eigenvalue and
nonnegative bottom sum. -/
lemma positive_branch_orientation {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    ∃ p : ExtremePair A hA, (∀ i, 0 < p.x i) ∧ sInf (Set.range hA.eigenvalues) < 0 ∧
      0 ≤ ∑ i, p.y i := by
  have hpos : 0 < spread A hA := by
    have h := maximizer_spread_gt_order hn a ⟨by linarith [ha.1], ha.2⟩ A hA hmax
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  obtain ⟨p, hx⟩ := positive_extremePair_exists (by omega) A hA
    (fun i j => lt_of_lt_of_le ha.1 (hbox i j).1) hpos
  obtain ⟨r, -, -, hr, -, -, -, hrlam, -⟩ :=
    positive_maximizer_normalization hn a ha A hA hbox hmax p
  have hbottom : sInf (Set.range hA.eigenvalues) < 0 := by
    have hb : 0 < 1 - a := by linarith [ha.2]
    have := mul_pos hb hr
    linarith
  by_cases hY : 0 ≤ ∑ i, p.y i
  · exact ⟨p, hx, hbottom, hY⟩
  · refine ⟨p.negY, hx, hbottom, ?_⟩
    change 0 ≤ ∑ i, -p.y i
    rw [Finset.sum_neg_distrib]
    linarith

/-- The sign cases of §§6.5–6.6 are exhaustive: the oriented bottom sum is positive, where
`positive_maximizer_replacement` applies, or zero, where `zero_sum_maximizer_replacement` does. -/
lemma positive_branch_sum_cases {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    ∃ p : ExtremePair A hA, (∀ i, 0 < p.x i) ∧ sInf (Set.range hA.eigenvalues) < 0 ∧
      (0 < ∑ i, p.y i ∨ ∑ i, p.y i = 0) := by
  obtain ⟨p, hx, hbottom, hY⟩ := positive_branch_orientation hn a ha A hA hbox hmax
  exact ⟨p, hx, hbottom, (lt_or_eq_of_le hY).imp id Eq.symm⟩

end NLA.SP08.Proof

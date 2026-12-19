/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NoTies

/-! Sign switches and the cut inequality in expanded review §1.5. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Multiply vector coordinates by a real sign vector. -/
def signVector {n : ℕ} (d x : Fin n → ℝ) : Fin n → ℝ := fun i => d i * x i

/-- Reflect selected matrix entries about the midpoint of the interval. -/
noncomputable def switchMatrix {n : ℕ} (a : ℝ) (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 + a) / 2 + d i * d j * (A i j - (1 + a) / 2)

lemma signVector_dot_self {n : ℕ} (d x : Fin n → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) : signVector d x ⬝ᵥ signVector d x = x ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro i _
  rcases hd i with h | h <;> simp [signVector, h]

lemma switchMatrix_isHermitian {n : ℕ} (a : ℝ) (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (switchMatrix a d A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  have hsym : A j i = A i j := by
    have h := congrFun (congrFun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  change switchMatrix a d A j i = switchMatrix a d A i j
  dsimp [switchMatrix]
  rw [hsym]
  ring

lemma switchMatrix_in_interval {n : ℕ} (a : ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (A : Matrix (Fin n) (Fin n) ℝ)
    (hbox : EntriesInInterval a A) : EntriesInInterval a (switchMatrix a d A) := by
  intro i j
  have h := hbox i j
  rcases hd i with hi | hi <;> rcases hd j with hj | hj <;>
    simp only [switchMatrix, hi, hj, one_mul, neg_mul, mul_one, neg_neg] <;>
    constructor <;> linarith

lemma switch_score_identity {n : ℕ} (a : ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    linearScore (rayleighCoefficient (signVector d x) (signVector d y)) (switchMatrix a d A) =
      linearScore (rayleighCoefficient x y) A + (1 + a) / 2 *
        (linearScore (rayleighCoefficient x y) (fun i j => d i * d j) -
          linearScore (rayleighCoefficient x y) (fun _ _ => 1)) := by
  have hentry (i j : Fin n) :
      rayleighCoefficient (signVector d x) (signVector d y) i j * switchMatrix a d A i j =
      rayleighCoefficient x y i j * A i j + (1 + a) / 2 *
        (rayleighCoefficient x y i j * (d i * d j) - rayleighCoefficient x y i j * 1) := by
    rcases hd i with hi | hi <;> rcases hd j with hj | hj <;>
      simp only [rayleighCoefficient, signVector, switchMatrix, hi, hj] <;> ring
  unfold linearScore
  simp_rw [hentry]
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma maximizer_sign_switch_bound {n : ℕ} (a : ℝ) (ha : -1 < a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (d : Fin n → ℝ) (hd : ∀ i, d i = 1 ∨ d i = -1) :
    linearScore (rayleighCoefficient p.x p.y) (fun i j => d i * d j) ≤
      linearScore (rayleighCoefficient p.x p.y) (fun _ _ => 1) := by
  have hC := switchMatrix_isHermitian a d A hA
  have hx : signVector d p.x ⬝ᵥ signVector d p.x = 1 :=
    (signVector_dot_self d p.x hd).trans p.x_unit
  have hy : signVector d p.y ⬝ᵥ signVector d p.y = 1 :=
    (signVector_dot_self d p.y hd).trans p.y_unit
  have hle := (rayleigh_difference_le_spread _ hC _ _ hx hy).trans
    (hmax _ hC (switchMatrix_in_interval a d hd A hbox))
  rw [← rayleighScore_eq, switch_score_identity a d hd A p.x p.y, p.score_eq_spread] at hle
  have hm : 0 < (1 + a) / 2 := by linarith
  by_contra h
  have hp := mul_pos hm (sub_pos.mpr (lt_of_not_ge h))
  linarith

/-- Sum over the directed cut, with its first index in `S` and second outside `S`. -/
def cutScore {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then E i j else 0

/-- The sign vector which is negative on the cut set. -/
def cutSigns {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then -1 else 1

lemma cutSigns_values {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    cutSigns S i = 1 ∨ cutSigns S i = -1 := by
  simp only [cutSigns]
  split_ifs <;> simp

lemma cut_switch_identity {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, E i j = E j i) (S : Finset (Fin n)) :
    linearScore E (fun _ _ => 1) - linearScore E (fun i j => cutSigns S i * cutSigns S j) =
      4 * cutScore E S := by
  classical
  have hentry (i j : Fin n) :
      E i j * 1 - E i j * (cutSigns S i * cutSigns S j) =
        2 * (if i ∈ S ∧ j ∉ S then E i j else 0) +
        2 * (if j ∈ S ∧ i ∉ S then E i j else 0) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [cutSigns, hi, hj] <;> ring
  have htranspose : (∑ i : Fin n, ∑ j : Fin n, if j ∈ S ∧ i ∉ S then E i j else 0) =
      cutScore E S := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  unfold linearScore
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hentry]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [htranspose]
  change 2 * cutScore E S + 2 * cutScore E S = _
  ring

lemma maximizer_cut_nonneg {n : ℕ} (a : ℝ) (ha : -1 < a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (S : Finset (Fin n)) : 0 ≤ cutScore (rayleighCoefficient p.x p.y) S := by
  have h := maximizer_sign_switch_bound a ha A hA hbox hmax p (cutSigns S) (cutSigns_values S)
  have hid := cut_switch_identity (rayleighCoefficient p.x p.y) (rayleighCoefficient_symm p.x p.y) S
  linarith

/-- Off-diagonal sum in a fixed row. -/
def offDiagonalSum {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j, if j = i then 0 else E i j

lemma cutScore_eq_sum {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    cutScore E S = ∑ i ∈ S, ∑ j : Fin n, if j ∈ S then 0 else E i j := by
  classical
  have hrow (i : Fin n) :
      (∑ j, if i ∈ S ∧ j ∉ S then E i j else 0) =
      if i ∈ S then (∑ j, if j ∈ S then 0 else E i j) else 0 := by
    by_cases hi : i ∈ S <;> simp [hi, ite_not]
  unfold cutScore
  simp_rw [hrow]
  simp [Finset.sum_ite]

lemma cutScore_singleton {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    cutScore E {i} = offDiagonalSum E i := by
  rw [cutScore_eq_sum]
  simp [offDiagonalSum]

lemma cutScore_pair {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, E i j = E j i) (i j : Fin n) (hij : i ≠ j) :
    cutScore E {i, j} = offDiagonalSum E i + offDiagonalSum E j - 2 * E i j := by
  classical
  rw [cutScore_eq_sum]
  simp only [Finset.sum_pair hij, Finset.mem_insert, Finset.mem_singleton]
  have hrow (p q : Fin n) (hpq : p ≠ q) :
      (∑ k : Fin n, if k = p ∨ k = q then 0 else E p k) = offDiagonalSum E p - E p q := by
    have hentry (k : Fin n) :
        (if k = p ∨ k = q then 0 else E p k) =
        (if k = p then 0 else E p k) - (if k = q then E p q else 0) := by
      by_cases hkp : k = p <;> by_cases hkq : k = q <;> simp_all
    simp_rw [hentry]
    rw [Finset.sum_sub_distrib]
    simp [offDiagonalSum]
  rw [hrow i j hij]
  have hswap : (∑ k : Fin n, if k = i ∨ k = j then 0 else E j k) =
      (∑ k : Fin n, if k = j ∨ k = i then 0 else E j k) := by simp only [or_comm]
  rw [hswap, hrow j i (Ne.symm hij), hsym j i]
  ring

lemma offDiagonalSum_add_diag {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    offDiagonalSum E i + E i i = ∑ j, E i j := by
  classical
  have hentry (j : Fin n) : E i j =
      (if j = i then 0 else E i j) + (if j = i then E i i else 0) := by
    by_cases hji : j = i <;> simp [hji]
  conv_rhs => enter [2, j]; rw [hentry j]
  simp only [Finset.sum_add_distrib]
  simp [offDiagonalSum]

lemma row_sums_positive {n : ℕ} (hn : 2 ≤ n) (E : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, E i j = E j i) (hne : ∀ i j, E i j ≠ 0)
    (hcut : ∀ S : Finset (Fin n), 0 ≤ cutScore E S) :
    0 < ∑ i, offDiagonalSum E i := by
  classical
  have hrow (i : Fin n) : 0 ≤ offDiagonalSum E i := by
    rw [← cutScore_singleton]
    exact hcut {i}
  have hnonneg : 0 ≤ ∑ i, offDiagonalSum E i := Finset.sum_nonneg (fun i _ => hrow i)
  by_contra h
  have hsum : ∑ i, offDiagonalSum E i = 0 := le_antisymm (le_of_not_gt h) hnonneg
  have hz (i : Fin n) : offDiagonalSum E i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)).mp hsum i (Finset.mem_univ i)
  have hcoeff (i j : Fin n) (hij : i ≠ j) : E i j ≤ 0 := by
    have hp := hcut {i, j}
    rw [cutScore_pair E hsym i j hij, hz i, hz j] at hp
    linarith
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hterms (k : Fin n) : (if k = i then 0 else E i k) ≤ 0 := by
    split_ifs with hki
    · exact le_rfl
    · exact hcoeff i k (Ne.symm hki)
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)), (if k = i then 0 else E i k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hterms k)).mp (hz i)
  have heij := hzero j (Finset.mem_univ j)
  simp only [Ne.symm hij, ↓reduceIte] at heij
  exact hne i j heij

lemma rayleighCoefficient_trace {n : ℕ} (x y : Fin n → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    (∑ i, rayleighCoefficient x y i i) = 0 := by
  simp only [rayleighCoefficient, Finset.sum_sub_distrib]
  change x ⬝ᵥ x - y ⬝ᵥ y = 0
  rw [hx, hy, sub_self]

lemma rayleighCoefficient_total {n : ℕ} (x y : Fin n → ℝ) :
    linearScore (rayleighCoefficient x y) (fun _ _ => 1) = (∑ i, x i) ^ 2 - (∑ i, y i) ^ 2 := by
  have hsq (v : Fin n → ℝ) : (∑ i, v i) ^ 2 = ∑ i, ∑ j, v i * v j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hsq x, hsq y]
  simp [linearScore, rayleighCoefficient, Finset.sum_sub_distrib]

lemma maximizer_sum_gap_positive {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) : (∑ i, p.y i) ^ 2 < (∑ i, p.x i) ^ 2 := by
  have hpos := row_sums_positive hn (rayleighCoefficient p.x p.y)
    (rayleighCoefficient_symm p.x p.y) (maximizer_has_no_ties a ha.2 A hA hbox hmax p)
    (maximizer_cut_nonneg a ha.1 A hA hbox hmax p)
  have hid : linearScore (rayleighCoefficient p.x p.y) (fun _ _ => 1) =
      (∑ i, offDiagonalSum (rayleighCoefficient p.x p.y) i) +
        (∑ i, rayleighCoefficient p.x p.y i i) := by
    unfold linearScore
    simp only [mul_one, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (offDiagonalSum_add_diag _ i).symm
  rw [rayleighCoefficient_trace p.x p.y p.x_unit p.y_unit, add_zero,
    rayleighCoefficient_total] at hid
  linarith

/-- Reorient the top vector while retaining its eigenvalue and orthogonality. -/
def ExtremePair.negTop {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} (p : ExtremePair A hA) : ExtremePair A hA where
  x := -p.x
  y := p.y
  x_unit := by simp [neg_dotProduct, dotProduct_neg, p.x_unit]
  y_unit := p.y_unit
  perpendicular := by simp [neg_dotProduct, p.perpendicular]
  top_eigen := by rw [mulVec_neg, p.top_eigen, smul_neg]
  bottom_eigen := p.bottom_eigen

lemma oriented_extremePair_exists {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    ∃ p : ExtremePair A hA, |∑ i, p.y i| < ∑ i, p.x i := by
  have hpos : 0 < spread A hA := by
    have h := maximizer_spread_gt_order hn a ⟨ha.1.le, ha.2⟩ A hA hmax
    have hn0 : (0 : ℝ) ≤ n := by positivity
    linarith
  obtain ⟨p⟩ := extremePair_exists (by omega : 0 < n) A hA hpos
  have hgap := maximizer_sum_gap_positive hn a ha A hA hbox hmax p
  have habs : |∑ i, p.y i| < |∑ i, p.x i| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simpa only [sq_abs] using hgap
  by_cases hX : 0 ≤ ∑ i, p.x i
  · refine ⟨p, ?_⟩
    simpa only [abs_of_nonneg hX] using habs
  · refine ⟨p.negTop, ?_⟩
    change |∑ i, p.y i| < ∑ i, -p.x i
    rw [Finset.sum_neg_distrib]
    simpa only [abs_of_neg (lt_of_not_ge hX)] using habs

lemma maximizer_singleton_inequality {n : ℕ} (a : ℝ) (ha : -1 < a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (i : Fin n) :
    rayleighCoefficient p.x p.y i i ≤ (∑ j, p.x j) * p.x i - (∑ j, p.y j) * p.y i := by
  have hcut := maximizer_cut_nonneg a ha A hA hbox hmax p {i}
  rw [cutScore_singleton] at hcut
  have hid := offDiagonalSum_add_diag (rayleighCoefficient p.x p.y) i
  have hsum : (∑ j, rayleighCoefficient p.x p.y i j) =
      (∑ j, p.x j) * p.x i - (∑ j, p.y j) * p.y i := by
    simp [rayleighCoefficient, Finset.sum_sub_distrib, Finset.sum_mul, mul_comm]
  rw [hsum] at hid
  linarith

lemma unlooped_coordinate_positive {n : ℕ} (x y : Fin n → ℝ) (i : Fin n)
    (hX : |∑ j, y j| < ∑ j, x j)
    (hsingle : rayleighCoefficient x y i i ≤ (∑ j, x j) * x i - (∑ j, y j) * y i)
    (hdiag : 0 < rayleighCoefficient x y i i) : 0 < x i := by
  by_contra h
  have hxi : x i ≤ 0 := le_of_not_gt h
  have habs : |y i| < |x i| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simp only [sq_abs]
    dsimp [rayleighCoefficient] at hdiag
    nlinarith
  rw [abs_of_nonpos hxi] at habs
  have hscale := mul_le_mul_of_nonneg_left habs.le (abs_nonneg (∑ j, y j))
  have hneg : -(∑ j, y j) * y i ≤ |∑ j, y j| * |y i| := by
    have hb := neg_le_abs ( (∑ j, y j) * y i)
    simpa only [abs_mul, neg_mul] using hb
  have hprod := mul_nonpos_of_nonpos_of_nonneg hxi (sub_nonneg.mpr hX.le)
  nlinarith

lemma unlooped_pair_positive {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n)
    (hxi : 0 < x i) (hxj : 0 < x j)
    (hi : 0 < rayleighCoefficient x y i i) (hj : 0 < rayleighCoefficient x y j j) :
    0 < rayleighCoefficient x y i j := by
  have habs (k : Fin n) (hxk : 0 < x k) (hk : 0 < rayleighCoefficient x y k k) : |y k| < x k := by
    apply (sq_lt_sq₀ (abs_nonneg _) hxk.le).mp
    rw [sq_abs]
    dsimp [rayleighCoefficient] at hk
    nlinarith
  have hi' := habs i hxi hi
  have hj' := habs j hxj hj
  have h1 := mul_le_mul_of_nonneg_left hj'.le (abs_nonneg (y i))
  have h2 := mul_lt_mul_of_pos_right hi' hxj
  have h3 : y i * y j ≤ |y i| * |y j| := by simpa only [abs_mul] using le_abs_self (y i * y j)
  dsimp [rayleighCoefficient]
  nlinarith

lemma looped_pair_signs {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n)
    (hi : rayleighCoefficient x y i i < 0) (hj : rayleighCoefficient x y j j < 0) :
    (0 < y i * y j → rayleighCoefficient x y i j < 0) ∧
      (y i * y j < 0 → 0 < rayleighCoefficient x y i j) := by
  have habs (k : Fin n) (hk : rayleighCoefficient x y k k < 0) : |x k| < |y k| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simp only [sq_abs]
    dsimp [rayleighCoefficient] at hk
    nlinarith
  have hi' := habs i hi
  have hj' := habs j hj
  have hyj : 0 < |y j| := lt_of_le_of_lt (abs_nonneg _) hj'
  have h1 := mul_le_mul_of_nonneg_left hj'.le (abs_nonneg (x i))
  have h2 := mul_lt_mul_of_pos_right hi' hyj
  have hprod : |x i * x j| < |y i * y j| := by rw [abs_mul, abs_mul]; linarith
  constructor
  · intro hsign
    rw [abs_of_pos hsign] at hprod
    have h := le_abs_self (x i * x j)
    dsimp [rayleighCoefficient]
    linarith
  · intro hsign
    rw [abs_of_neg hsign] at hprod
    have h := neg_le_abs (x i * x j)
    dsimp [rayleighCoefficient]
    linarith

lemma asymmetric_maximizer_structure {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    ∃ p : ExtremePair A hA, (|∑ i, p.y i| < ∑ i, p.x i) ∧
      (∀ i, rayleighCoefficient p.x p.y i i ≠ 0) ∧
      (∀ i, 0 < rayleighCoefficient p.x p.y i i → 0 < p.x i) ∧
      (∀ i j, 0 < rayleighCoefficient p.x p.y i i →
        0 < rayleighCoefficient p.x p.y j j → A i j = 1) ∧
      (∀ i j, rayleighCoefficient p.x p.y i i < 0 →
        rayleighCoefficient p.x p.y j j < 0 →
        (0 < p.y i * p.y j → A i j = a) ∧ (p.y i * p.y j < 0 → A i j = 1)) := by
  obtain ⟨p, hX⟩ := oriented_extremePair_exists hn a ha A hA hbox hmax
  have hcoord (i) := unlooped_coordinate_positive p.x p.y i hX
    (maximizer_singleton_inequality a ha.1 A hA hbox hmax p i)
  refine ⟨p, hX, (fun i => maximizer_has_no_ties a ha.2 A hA hbox hmax p i i), hcoord, ?_, ?_⟩
  · intro i j hi hj
    exact (maximizer_endpoint_signs a ha.2 A hA hbox hmax p i j).2
      (unlooped_pair_positive p.x p.y i j (hcoord i hi) (hcoord j hj) hi hj)
  · intro i j hi hj
    obtain ⟨hneg, hpos⟩ := looped_pair_signs p.x p.y i j hi hj
    exact ⟨fun h => (maximizer_endpoint_signs a ha.2 A hA hbox hmax p i j).1 (hneg h),
      fun h => (maximizer_endpoint_signs a ha.2 A hA hbox hmax p i j).2 (hpos h)⟩

lemma nontrivial_cut_has_upper_entry {n : ℕ} (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (S : Finset (Fin n)) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    ∃ i ∈ S, ∃ j ∉ S, A i j = 1 := by
  classical
  by_contra h
  push Not at h
  have hcoeff (i j : Fin n) (hi : i ∈ S) (hj : j ∉ S) : rayleighCoefficient p.x p.y i j < 0 := by
    have hne := maximizer_has_no_ties a ha.2 A hA hbox hmax p i j
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact hneg
    · exact False.elim (h i hi j hj ((maximizer_endpoint_signs a ha.2 A hA hbox hmax p i j).2 hpos))
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ S := by
    by_contra hall
    push Not at hall
    exact hS' (Finset.eq_univ_of_forall hall)
  have hrows (i : Fin n) (hi : i ∈ S) :
      (∑ k : Fin n, if k ∈ S then 0 else rayleighCoefficient p.x p.y i k) < 0 := by
    have hle (k : Fin n) : (if k ∈ S then 0 else rayleighCoefficient p.x p.y i k) ≤ 0 := by
      split_ifs with hk
      · exact le_rfl
      · exact (hcoeff i k hi hk).le
    have hnonpos := Finset.sum_nonpos (s := Finset.univ) (fun k _ => hle k)
    by_contra hneg
    have hz : (∑ k : Fin n, if k ∈ S then 0 else rayleighCoefficient p.x p.y i k) = 0 :=
      le_antisymm hnonpos (le_of_not_gt hneg)
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hle k)).mp hz j (Finset.mem_univ j)
    simp only [hj, ↓reduceIte] at hterm
    linarith [hcoeff i j hi hj]
  have hcut := maximizer_cut_nonneg a ha.1 A hA hbox hmax p S
  rw [cutScore_eq_sum] at hcut
  have hnonpos := Finset.sum_nonpos (s := S) (fun i hi => (hrows i hi).le)
  have hzero := le_antisymm hnonpos hcut
  obtain ⟨i, hi⟩ := hS
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos (fun i hi => (hrows i hi).le)).mp hzero i hi
  linarith [hrows i hi]

end NLA.SP08.Proof

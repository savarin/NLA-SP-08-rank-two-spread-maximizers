/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PerronVector
public import Proof.PositiveStructure

/-! The ordered missing-pair argument for the nonclique Perron cost (§5.1). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma middle_coordinate_cost (p z : ℝ) (hp : 1 < p)
    (hz : 1 / (p + 1) ≤ z ∧ z ≤ p / (p + 1)) : p / (p + 1) ^ 2 ≤ z * (1 - z) := by
  have hp1 : 0 < p + 1 := by linarith
  have hlow := (div_le_iff₀ hp1).mp hz.1
  have hhigh := (le_div_iff₀ hp1).mp hz.2
  apply (div_le_iff₀ (sq_pos_of_pos hp1)).mpr
  nlinarith [mul_nonneg (by linarith : 0 ≤ z * (p + 1) - 1)
    (by linarith : 0 ≤ p - z * (p + 1))]

lemma missing_pair_weight {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (z : Fin n → ℝ) (p : ℝ)
    (hsum : ∑ i, z i = p) (heigen : H *ᵥ z = p • z) :
    (∑ i, ∑ j, if H i j = 0 then z i * z j else 0) =
      p * ∑ i, z i * (1 - z i) := by
  classical
  have he (i j : Fin n) : (if H i j = 0 then z i * z j else 0) =
      z i * z j - z i * (H i j * z j) := by
    rcases hbinary i j with h | h <;> simp [h]
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hsum]
  have hquad : (∑ i, z i * ∑ j, H i j * z j) = p * ∑ i, z i ^ 2 := by
    change z ⬝ᵥ (H *ᵥ z) = _
    rw [heigen, dotProduct_smul]
    simp only [smul_eq_mul, dotProduct, pow_two, Finset.mul_sum]
  simp only [pow_two] at hquad
  rw [hquad]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]

lemma small_defect_forces_clique_component {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (z : Fin n → ℝ) (p : ℝ) (hp : 1 < p)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hsum : ∑ i, z i = p)
    (heigen : H *ᵥ z = p • z)
    (hcost : (∑ i, z i * (1 - z i)) < p / (p + 1) ^ 2) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i ∈ S, 0 < z i) ∧
      ∀ i ∈ S, ∀ j, H i j = if j ∈ S then 1 else 0 := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hn (i : Fin n) : 0 ≤ z i * (1 - z i) := mul_nonneg (hz i).1 (by linarith [(hz i).2])
  have hsplit (i : Fin n) : z i < 1 / (p + 1) ∨ p / (p + 1) < z i := by
    by_contra h
    push Not at h
    have hterm := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    have hm := middle_coordinate_cost p (z i) hp ⟨h.1, h.2⟩
    linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun i => p / (p + 1) < z i)
  have hmem (i : Fin n) : i ∈ S ↔ p / (p + 1) < z i := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSne : S.Nonempty := by
    by_contra h
    have hzsmall (i : Fin n) : z i ≤ 1 / 2 := by
      have hi : ¬p / (p + 1) < z i := by
        intro hi
        exact h ⟨i, (hmem i).mpr hi⟩
      have hlow := (hsplit i).resolve_right hi
      have hhalf : 1 / (p + 1) ≤ (1 / 2 : ℝ) := by
        apply (div_le_iff₀ hp1).mpr
        linarith
      exact hlow.le.trans hhalf
    have hlower : p / 2 ≤ ∑ i, z i * (1 - z i) := by
      calc
        p / 2 = ∑ i, z i / 2 := by rw [← Finset.sum_div, hsum]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => by
          nlinarith [mul_nonneg (hz i).1 (by linarith [hzsmall i] : 0 ≤ 1 / 2 - z i)])
    have hthreshold : p / (p + 1) ^ 2 < p / 2 := by
      apply (div_lt_iff₀ (sq_pos_of_pos hp1)).mpr
      nlinarith [mul_pos hp0 (by nlinarith : 0 < (p + 1) ^ 2 - 2)]
    linarith
  have hHnonneg (i j : Fin n) : 0 ≤ H i j := by
    rcases hbinary i j with h | h <;> rw [h]; norm_num
  have hmissing (a b : Fin n) : 0 ≤ if H a b = 0 then z a * z b else 0 := by
    split
    · exact mul_nonneg (hz a).1 (hz b).1
    · exact le_rfl
  have hM := missing_pair_weight H hbinary z p hsum heigen
  have hpair (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) : H i j = 1 := by
    rcases hbinary i j with hzero | hone
    · have hterm : z i * z j ≤ ∑ a, ∑ b, if H a b = 0 then z a * z b else 0 := by
        have hinner : (if H i j = 0 then z i * z j else 0) ≤
            ∑ b, if H i b = 0 then z i * z b else 0 :=
          Finset.single_le_sum (fun b _ => hmissing i b) (Finset.mem_univ j)
        have houter : (∑ b, if H i b = 0 then z i * z b else 0) ≤
            ∑ a, ∑ b, if H a b = 0 then z a * z b else 0 :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hmissing a b))
            (Finset.mem_univ i)
        rw [hzero, ite_eq_left rfl] at hinner
        exact hinner.trans houter
      rw [hM] at hterm
      have hi' := (hmem i).mp hi
      have hj' := (hmem j).mp hj
      have hbound := mul_lt_mul hi' hj'.le (div_pos hp0 hp1) (hz i).1
      have hcost' := mul_lt_mul_of_pos_left hcost hp0
      have hid : p * (p / (p + 1) ^ 2) = (p / (p + 1)) * (p / (p + 1)) := by
        field_simp
      rw [hid] at hcost'
      linarith
    · exact hone
  have hcross (i j : Fin n) (hi : i ∉ S) (hj : j ∈ S) : H i j = 0 := by
    rcases hbinary i j with hzero | hone
    · exact hzero
    · have hismall := (hsplit i).resolve_right (by simpa only [← hmem i] using hi)
      have hjlarge := (hmem j).mp hj
      have hentry := Finset.single_le_sum
        (fun k _ => mul_nonneg (hHnonneg i k) (hz k).1) (Finset.mem_univ j)
      change H i j * z j ≤ (H *ᵥ z) i at hentry
      rw [hone, one_mul, heigen] at hentry
      change z j ≤ p * z i at hentry
      have hsmall := mul_lt_mul_of_pos_left hismall hp0
      have hid : p * (1 / (p + 1)) = p / (p + 1) := by ring
      rw [hid] at hsmall
      linarith
  refine ⟨S, hSne, fun i hi => lt_trans (div_pos hp0 hp1) ((hmem i).mp hi), ?_⟩
  intro i hi j
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
    exact hpair i j hi hj
  · rw [ite_eq_right hj]
    have hsym : H i j = H j i := by
      have h := congrFun (congrFun hH.eq j) i
      simpa only [Matrix.conjTranspose_apply, star_trivial] using h
    rw [hsym]
    exact hcross j i hj hi

lemma perron_scaled_coordinates {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hentries : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1) (w : Fin n → ℝ) (p : ℝ)
    (hp : 0 < p) (hw : ∀ i, 0 ≤ w i) (hunit : w ⬝ᵥ w = 1)
    (heigen : H *ᵥ w = p • w) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∑ i, z i = p) ∧
      H *ᵥ z = p • z ∧
      (∑ i, z i * (1 - z i)) = p - p ^ 2 / (∑ i, w i) ^ 2 ∧
      (∀ i, 0 < z i ↔ 0 < w i) := by
  let s := ∑ i, w i
  have hs : 0 < s := nonnegative_unit_sum_pos w hw hunit
  let z := (p / s) • w
  have hps : 0 < p / s := div_pos hp hs
  have hsum : ∑ i, z i = p := by
    simp only [z, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change p / s * s = p
    exact div_mul_cancel₀ _ hs.ne'
  have hnorm : ∑ i, z i ^ 2 = p ^ 2 / s ^ 2 := by
    calc
      _ = (p / s) ^ 2 * (w ⬝ᵥ w) := by
        simp only [z, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hunit, mul_one, div_pow]
  have hbounds (i : Fin n) : 0 ≤ z i ∧ z i ≤ 1 := by
    have he : p * w i ≤ s := by
      calc
        p * w i = (H *ᵥ w) i := by rw [heigen]; rfl
        _ ≤ ∑ j, w j := by
          change (∑ j, H i j * w j) ≤ ∑ j, w j
          apply Finset.sum_le_sum
          intro j _
          have h := mul_le_mul_of_nonneg_right (hentries i j).2 (hw j)
          simpa only [one_mul] using h
    constructor
    · exact mul_nonneg hps.le (hw i)
    · change p / s * w i ≤ 1
      rw [div_mul_eq_mul_div]
      exact (div_le_one hs).mpr he
  refine ⟨z, hbounds, hsum, ?_, ?_, ?_⟩
  · change H *ᵥ ((p / s) • w) = p • ((p / s) • w)
    rw [Matrix.mulVec_smul, heigen, smul_smul, smul_smul]
    congr 1
    ring
  · simp only [mul_sub, mul_one, ← pow_two, Finset.sum_sub_distrib, hsum, hnorm]
    rfl
  · intro i
    exact mul_pos_iff_of_pos_left hps

lemma small_gap_coordinate_cost (p v : ℝ) (hp : 1 < p) (hv : 0 < v)
    (hgap : p * (v - p) < p / (p + 2)) : p - p ^ 2 / v < p / (p + 1) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 2 := by linarith
  have hgap' := (lt_div_iff₀ hp2).mp hgap
  have hraw : 0 < p * ((p + 1) ^ 2 - v * (p + 2)) := by nlinarith
  have hinner : 0 < (p + 1) ^ 2 - v * (p + 2) := by nlinarith
  have hid : p / (p + 1) ^ 2 - (p - p ^ 2 / v) =
      p ^ 2 * ((p + 1) ^ 2 - v * (p + 2)) / (v * (p + 1) ^ 2) := by
    field_simp
    ring
  have hpos := div_pos (mul_pos (sq_pos_of_pos hp0) hinner) (mul_pos hv (sq_pos_of_pos hp1))
  rw [← hid] at hpos
  linarith

lemma small_perron_gap_forces_clique_component {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (w : Fin n → ℝ) (p : ℝ) (hp : 1 < p) (hw : ∀ i, 0 ≤ w i)
    (hunit : w ⬝ᵥ w = 1) (heigen : H *ᵥ w = p • w)
    (hgap : p * ((∑ i, w i) ^ 2 - p) < p / (p + 2)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i ∈ S, 0 < w i) ∧
      ∀ i ∈ S, ∀ j, H i j = if j ∈ S then 1 else 0 := by
  have hentries : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    rcases hbinary i j with h | h <;> rw [h] <;> norm_num
  obtain ⟨z, hz, hsum, heig, hcost, hsupport⟩ :=
    perron_scaled_coordinates H hentries w p (by linarith) hw hunit heigen
  have hs := nonnegative_unit_sum_pos w hw hunit
  have hsmall := small_gap_coordinate_cost p ((∑ i, w i) ^ 2) hp (sq_pos_of_pos hs) hgap
  obtain ⟨S, hSne, hSpos, hSrows⟩ := small_defect_forces_clique_component H hH hbinary z p hp
    hz hsum heig (by rw [hcost]; exact hsmall)
  exact ⟨S, hSne, fun i hi => (hsupport i).mp (hSpos i hi), hSrows⟩

lemma nonclique_perron_cost {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (w : Fin n → ℝ) (p : ℝ) (hp : 1 < p) (hw : ∀ i, 0 ≤ w i)
    (hunit : w ⬝ᵥ w = 1) (heigen : H *ᵥ w = p • w)
    (hno : ¬∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i ∈ S, 0 < w i) ∧
      ∀ i ∈ S, ∀ j, H i j = if j ∈ S then 1 else 0) :
    p / (p + 2) ≤ p * ((∑ i, w i) ^ 2 - p) := by
  by_contra h
  exact hno (small_perron_gap_forces_clique_component H hH hbinary w p hp hw hunit heigen
    (lt_of_not_ge h))

lemma nonclique_cost_rational_margin (p : ℝ) (hp : 8 / 5 < p) : (4 / 9 : ℝ) < p / (p + 2) := by
  apply (lt_div_iff₀ (by linarith : 0 < p + 2)).mpr
  linarith

end NLA.SP08.Proof

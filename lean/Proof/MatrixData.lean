/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MatrixMaster

/-! Bounds for every variable supplied by the padded matrix construction (§3.3). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma ordered_nonnegative_abs_le_top {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hH : H.IsHermitian) (hnonneg : ∀ i j, 0 ≤ H i j) (i : Fin (k + 1)) :
    |orderedValue hH i| ≤ orderedValue hH 0 := by
  have h := nonnegative_spectral_abs_le_top H hH hnonneg (orderedIndex (k + 1) i)
  rw [(ordered_extrema H hH).1] at h
  exact h

lemma paddedTail_lower {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hnonneg : ∀ i j, 0 ≤ H i j) (hp : 0 ≤ orderedValue hH 0) :
    ∀ x ∈ paddedTail hH, -orderedValue hH 0 ≤ x := by
  intro x hx
  rcases (insertDescending_mem 0 x (tailEigenvalues hH)).mp hx with rfl | hx
  · linarith
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (abs_le.mp (ordered_nonnegative_abs_le_top H hH hnonneg _)).1

lemma complement_padded_data {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1)
    (beta : ℝ) (hb : 0 < beta) (hp : 0 < orderedValue hH 0)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) :
    let p := orderedValue hH 0
    let rho := frobeniusSq H - p ^ 2 - D.hi ^ 2 - D.lo ^ 2
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum
    (-p ≤ D.lo ∧ D.lo ≤ 0) ∧ (0 ≤ D.hi ∧ D.hi ≤ p) ∧
      (D.lo ≤ D.delta ∧ D.delta ≤ D.hi) ∧
      (D.lo ≤ D.survivor ∧ D.survivor ≤ D.hi) ∧ 0 ≤ rho ∧ D.survivor ^ 2 + rho ≤ tau := by
  dsimp only
  have he : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    rcases hbinary i j with h | h <;> rw [h] <;> norm_num
  have hzero := D.bounds 0 (paddedTail_zero_mem H hH)
  have hhi := paddedTail_upper H hH hp.le D.hi D.hi_mem
  have hlo := paddedTail_lower H hH (fun i j => (he i j).1) hp.le D.lo D.lo_mem
  have hlist := rank_one_padded_lists H (rankOneComplement H beta) hH
    (rankOneComplement_isHermitian H hH beta) 1 (1 / beta)
    (div_nonneg (by norm_num) hb.le) rfl
  have hcomp := D.comparison hlist _ hhi
  have hrho := padded_rho_moment H hH _ D
  have hsq : 0 ≤ (D.middle.map (fun x => x ^ 2)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg r
  rw [hrho] at hsq
  rw [hrho] at hcomp
  exact ⟨⟨hlo, hzero.1⟩, ⟨hzero.2, hhi⟩, hcomp.1, hcomp.2.1, hsq, hcomp.2.2.1⟩

lemma complement_padded_endpoints {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (beta : ℝ) (hb : 0 < beta) :
    Nonempty (AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) := by
  exact rank_one_padded_endpoints H (rankOneComplement H beta) hH
    (rankOneComplement_isHermitian H hH beta) 1 (1 / beta)
    (div_nonneg (by norm_num) hb.le) rfl

end NLA.SP08.Proof

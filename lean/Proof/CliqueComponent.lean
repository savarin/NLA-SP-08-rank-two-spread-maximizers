/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeAssembly
public import Proof.NegativeSplit

/-! The clique Perron component (§4.7, step 6): the raw strong loss before minimization, and the
matrix contradiction once `rho=0` and `b_plus-b_minus=d+delta ≥ 1` hold. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The strong interlacing loss before its minimization over `rho`. -/
lemma padded_strong_raw {xs ys : List ℝ} (D : AlternatingEndpoints xs ys)
    (hd : 0 ≤ D.survivor) (hex : ∃ s ∈ ys, s ≤ -1 / 2) :
    let rho := (D.middle.map (fun x => x ^ 2)).sum
    let tau := (ys.map (fun x => x ^ 2)).sum
    D.survivor ^ 2 + 2 * rho + 2 * (1 / 2 + D.survivor) * max (1 / 2 - Real.sqrt rho) 0 ≤
      tau + rho := by
  dsimp only
  have hneg := D.interior.reverse_neg
  obtain ⟨s, hs, hsbound⟩ := hex
  cases heq : reverseNeg ys with
  | nil => rw [heq] at hneg; cases hneg
  | cons x tail =>
      rw [heq] at hneg
      have hsmem : -s ∈ x :: tail := by rw [← heq]; exact (reverseNeg_mem ys s).mpr hs
      have hhead := hneg.head_bounds.1 (-s) hsmem
      have hx : 1 / 2 ≤ x := by linarith
      have hd' : 0 ≤ (reverseNeg D.middle).sum - (x :: tail).sum := by
        rw [← heq, reverseNeg_sum, reverseNeg_sum]
        dsimp only [AlternatingEndpoints.survivor] at hd
        linarith
      have hstrong := strong_interlacing_loss x tail (reverseNeg D.middle) hneg hx hd'
      dsimp only at hstrong
      rw [← heq, reverseNeg_sum, reverseNeg_sum, reverseNeg_sq, reverseNeg_sq] at hstrong
      have hdsum : -D.middle.sum - -ys.sum = D.survivor := by
        dsimp only [AlternatingEndpoints.survivor]
        ring
      rw [hdsum] at hstrong
      exact hstrong

/-- The raw strong loss for the actual shifted differing-row compression. -/
lemma differing_rows_raw_loss {n : ℕ}
    (H : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (hH : H.IsHermitian)
    (f : Fin 3 ↪ Fin (n + 3)) (beta : ℝ) (hb : 0 < beta ∧ beta ≤ 2)
    (hsub : (-rankOneComplement H beta).submatrix f f = shiftedDiffering beta)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH beta))) (hd : 0 ≤ D.survivor) :
    let rho := frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2
    let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
      (fun x => x ^ 2)).sum
    D.survivor ^ 2 + 2 * rho + 2 * (1 / 2 + D.survivor) * max (1 / 2 - Real.sqrt rho) 0 ≤
      tau + rho := by
  have h := padded_strong_raw D hd (differing_interior_witness H hH f beta hb hsub)
  dsimp only at h
  rw [padded_rho_moment H hH _ D] at h
  exact h

set_option maxHeartbeats 800000 in
-- This assembly combines the trace identities, matrix master inequality, and strict margins.
/-- Step 6 at matrix level: with `rho=0` and an integer clique size `b_plus-b_minus ≥ 1`, the
differing-row case is impossible. The raw loss gives `tau ≥ d^2+d+1/2`. -/
lemma matrix_differing_clique_impossible {k : ℕ}
    (H : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hH : H.IsHermitian)
    (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (g : ℝ) (hg : 0 < g ∧ g ≤ 1)
    (e : Fin 3 ↪ Fin (k + 3))
    (hsub : (-rankOneComplement H (2 - g)).submatrix e e = shiftedDiffering (2 - g))
    (f2 : Fin 2 ↪ Fin (k + 3)) (hloop : H.submatrix f2 f2 = loopNeighbor)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH (2 - g))))
    (hrho0 : frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2 = 0)
    (hsize : 1 ≤ D.hi + D.lo)
    (hcap : (4 * (k + 3 : ℕ) ^ 2 / (2 + g) -
      spread (binaryComplement (g - 1) H) (binaryComplement_isHermitian _ H hH) ^ 2) /
        (2 - g) ≤ (2 + g) / 4) : False := by
  let beta := 2 - g
  let p := orderedValue hH 0
  let delta := D.delta
  let d := D.survivor
  let rho := frobeniusSq H - p ^ 2 - D.hi ^ 2 - D.lo ^ 2
  let tau := ((paddedInterior (rankOneComplement_isHermitian H hH beta)).map
    (fun x => x ^ 2)).sum
  let W := (((orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 3) → ℝ)) ^ 2 - p) *
    (p - D.hi) * (p - D.lo)) / p
  let h := p + delta - (k + 3 : ℕ) / (2 + g)
  let t := frobeniusSq H - (p + delta) ^ 2
  let Delta := (4 * (k + 3 : ℕ) ^ 2 / (2 + g) -
    spread (binaryComplement (g - 1) H) (binaryComplement_isHermitian _ H hH) ^ 2) / beta
  have hb : 0 < beta ∧ beta < 2 := by dsimp [beta]; constructor <;> linarith
  obtain ⟨hp85, hlast, hR, hprod⟩ := loop_neighbor_spectral_bounds H hH f2 hloop
  change 8 / 5 < p at hp85
  have hppos : 0 < p := by linarith
  have hentries : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1 := by
    intro i j
    rcases hbinary i j with he | he <;> rw [he] <;> norm_num
  obtain ⟨hlo, hhi, hdel, hd, hrhononneg, htaubound⟩ :=
    complement_padded_data H hH hbinary beta hb.1 hppos D
  have hWnonneg : 0 ≤ W := perron_padded_slack_nonneg H hH hentries _ D hppos
  have hgamma : 2 - beta = g := by dsimp [beta]; ring
  have hc : 4 - beta = 2 + g := by dsimp [beta]; ring
  have ha : 1 - beta = g - 1 := by dsimp [beta]; ring
  have hmaster := matrix_master_inequality H hH hbinary beta hb hppos D
  dsimp only at hmaster
  rw [hgamma, hc, ha] at hmaster
  change (2 + g) * (h - masterAlpha g (d / p) * delta) ^ 2 +
    4 / masterM g (d / p) * (masterB g p d delta rho tau + g * W) ≤ Delta at hmaster
  have hBcap := master_B_cap g p d delta rho tau W h Delta hg.1.le hppos
    (hd.2.trans hhi.2) hmaster hcap
  have hdef := matrix_deficit_identity H hH hbinary beta hb.1 (by dsimp [beta]; linarith) D
  dsimp only at hdef
  rw [hgamma, hc, ha] at hdef
  change Delta = (2 + g) * h ^ 2 + 2 * g * t + 2 * beta * tau at hdef
  change Delta ≤ (2 + g) / 4 at hcap
  have htau : 1 / 4 ≤ tau := differing_rows_tau_quarter H hH e beta ⟨hb.1, hb.2.le⟩ hsub
  have he := paddedTail_endpoints H hH _ D
  have hloeq : D.lo = orderedValue hH (Fin.last (k + 2)) := by
    rw [he.2, min_eq_left hlast.le]
  have hproduct : 1 ≤ p * (-D.lo) := by rw [hloeq]; exact hprod
  have hsq : 0 ≤ (2 + g) * h ^ 2 := mul_nonneg (by linarith) (sq_nonneg h)
  have hlower : 2 * g * t + 2 * (2 - g) * tau ≤ Delta := by
    rw [hdef]
    change 2 * g * t + 2 * (2 - g) * tau ≤ (2 + g) * h ^ 2 + 2 * g * t + 2 * (2 - g) * tau
    linarith
  have hdelta : 0 < delta := nonpositive_delta_differing_impossible g p delta
    (frobeniusSq H - p ^ 2) tau t Delta hg hppos.le (by linarith [hdel.1, hlo.1]) hR htau
    (by dsimp [t]; ring) hlower hcap
  have hdeq : d = D.hi - (-D.lo) - delta := by
    have hh := D.survivor_eq
    change d = D.hi + D.lo - delta at hh
    linarith
  have hx : d / p < 1 / 2 := negative_large_ratio_impossible g p d delta rho tau W
    D.hi (-D.lo) hg hppos (hd.2.trans hhi.2) hdelta.le hrhononneg htaubound hhi.2
    hdeq hproduct hWnonneg hBcap
  have hnecessary := negative_necessary_inequality g p d delta rho tau W ⟨hg.1.le, hg.2⟩
    hppos ⟨hdelta.le, hdel.2.trans hhi.2⟩ hx hBcap
  have hstrong : 0 ≤ d →
      (d ≤ 1 / 2 → 3 / 8 + d / 2 + d ^ 2 / 2 ≤ tau + rho) ∧
        (1 / 2 ≤ d → d ^ 2 + 1 / 2 ≤ tau + rho) := fun hd0 =>
    differing_rows_strong_loss H hH e beta ⟨hb.1, hb.2.le⟩ hsub D hd0
  have hsurv : d = D.hi + D.lo - delta := D.survivor_eq
  have hrz : rho = 0 := hrho0
  by_cases hd0 : d < 0
  · have hdl := negative_survivor_delta_lt g p d delta rho tau W hg hp85 hd0 hrhononneg htau
      hWnonneg hnecessary
    linarith
  · have hd0' : 0 ≤ d := le_of_not_gt hd0
    have hdlt := differing_survivor_lt_half g p d delta rho tau W hg hppos htau hWnonneg
      (hstrong hd0').2 hnecessary
    have hraw := differing_rows_raw_loss H hH e beta ⟨hb.1, hb.2.le⟩ hsub D hd0'
    change d ^ 2 + 2 * rho + 2 * (1 / 2 + d) * max (1 / 2 - Real.sqrt rho) 0 ≤ tau + rho at hraw
    rw [hrz, Real.sqrt_zero, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hraw
    have hloss : d ^ 2 + d + 1 / 2 ≤ tau := by linarith
    rw [hrz, max_eq_left hd0', max_eq_right (by linarith : -d ≤ 0)] at hnecessary
    have hnec : (2 - g) * tau + g * ((delta - d) ^ 2 + 2 * W) ≤
        (2 + g) * masterM g (d / p) / 8 := by
      have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [hz] at hnecessary
      linarith
    exact clique_component_scalar_impossible g p d delta tau W hg hppos ⟨hd0', hdlt.le⟩
      (by linarith) htau hloss hWnonneg hnec

/-- Spectral bookkeeping for the clique case: rank at most three, a negative bottom and a tail
trace at least one force `rho=0` and `b_plus-b_minus ≥ 1`. -/
lemma rank_three_tail {k : ℕ} (H : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hH : H.IsHermitian)
    (hrank : H.rank ≤ 3) (hp : 0 < orderedValue hH 0)
    (hlast : orderedValue hH (Fin.last (k + 2)) < 0)
    (htr : 1 ≤ H.trace - orderedValue hH 0) (ys : List ℝ)
    (D : AlternatingEndpoints (paddedTail hH) ys) :
    frobeniusSq H - orderedValue hH 0 ^ 2 - D.hi ^ 2 - D.lo ^ 2 = 0 ∧ 1 ≤ D.hi + D.lo := by
  classical
  have hcard : (Finset.univ.filter (fun i => orderedValue hH i ≠ 0)).card ≤ 3 := by
    have h := hH.rank_eq_card_non_zero_eigs
    have hc : Fintype.card {i // orderedValue hH i ≠ 0} =
        Fintype.card {j // hH.eigenvalues j ≠ 0} :=
      Fintype.card_congr (Equiv.subtypeEquiv (orderedIndex (k + 3)) (fun i => Iff.rfl))
    rw [← Fintype.card_subtype, hc, ← h]
    exact hrank
  let i1 : Fin (k + 3) := 1
  let il : Fin (k + 3) := Fin.last (k + 2)
  have hv1 : (i1 : ℕ) = 1 := Fin.val_one (k + 1)
  have h01 : (0 : Fin (k + 3)) ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    rw [hv1] at this
    simp at this
  have h0l : (0 : Fin (k + 3)) ≠ il := by
    intro h
    have := congrArg Fin.val h
    simp [il] at this
  have h1l : i1 ≠ il := by
    intro h
    have := congrArg Fin.val h
    rw [hv1] at this
    simp only [il, Fin.val_last] at this
    omega
  have htrace := ordered_trace H hH
  have htail : 1 ≤ ∑ i : Fin (k + 2), orderedValue hH i.succ := by
    rw [htrace, Fin.sum_univ_succ] at htr
    linarith
  have hpos1 : 0 < orderedValue hH i1 := by
    by_contra h
    have hle : ∀ i : Fin (k + 2), orderedValue hH i.succ ≤ 0 := by
      intro i
      have := orderedValue_antitone hH (show i1 ≤ i.succ by
        rw [Fin.le_iff_val_le_val, hv1, Fin.val_succ]
        omega)
      linarith
    have := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hle i)
    linarith
  have hzero : ∀ i, i ∉ ({0, i1, il} : Finset (Fin (k + 3))) → orderedValue hH i = 0 := by
    intro i hi
    by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hsub : ({0, i1, il, i} : Finset (Fin (k + 3))) ⊆
        Finset.univ.filter (fun i => orderedValue hH i ≠ 0) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl | rfl | rfl
      · exact hp.ne'
      · exact hpos1.ne'
      · exact hlast.ne
      · exact hne
    have h4 : ({0, i1, il, i} : Finset (Fin (k + 3))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hi.2.2 h.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1l, fun h => hi.2.1 h.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h01, h0l, fun h => hi.1 h.symm⟩
    have := Finset.card_le_card hsub
    omega
  have hred (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ i, f (orderedValue hH i) = f (orderedValue hH 0) + f (orderedValue hH i1) +
        f (orderedValue hH il) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, i1, il} : Finset (Fin (k + 3))))
      (fun i _ hi => by rw [hzero i hi, hf])]
    rw [Finset.sum_insert (by simp [h01, h0l]), Finset.sum_pair h1l]
    ring
  have he := paddedTail_endpoints H hH ys D
  have hhi : D.hi = orderedValue hH i1 := by rw [he.1, max_eq_left hpos1.le]
  have hlo : D.lo = orderedValue hH il := by rw [he.2, min_eq_left hlast.le]
  have hsum := hred id rfl
  have hsq := hred (fun x => x ^ 2) (by norm_num)
  simp only [id] at hsum
  rw [ordered_frobenius H hH, hsq, hhi, hlo]
  constructor
  · ring
  · rw [htrace, hsum] at htr
    linarith

/-- The deficit graph in the clique case factors through three coordinates: the clique `S`,
the other looped class `C`, and the unlooped neighbours of `C`. Hence its rank is at most three. -/
lemma clique_case_rank_le_three {N : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (s : Fin N → ℝ) (hS : SignClasses a A s)
    (S : Finset (Fin N)) (i0 l : Fin N) (hi0 : i0 ∈ S) (hl : A l l = a) (hlS : l ∉ S)
    (hSrows : ∀ i ∈ S, ∀ j, endpointDeficit a A i j = if j ∈ S then 1 else 0)
    (huni : ∀ f c, A f f = 1 → A c c = a → s i0 * s c < 0 → A f c = A f l) :
    (endpointDeficit a A).rank ≤ 3 := by
  classical
  have hne : a ≠ 1 := ha.ne
  have hsym := hermitian_entry_symm hA
  have hHsym : ∀ i j, endpointDeficit a A j i = endpointDeficit a A i j :=
    hermitian_entry_symm (endpointDeficit_isHermitian a A hA)
  have lo {i j : Fin N} (h : A i j = a) : endpointDeficit a A i j = 1 := endpointDeficit_of_low ha h
  have hi {i j : Fin N} (h : A i j = 1) : endpointDeficit a A i j = 0 := endpointDeficit_of_high h
  have hSdiag : ∀ i ∈ S, A i i = a := by
    intro i hiS
    have h := hSrows i hiS i
    simp only [hiS, ↓reduceIte] at h
    rcases hS.ends i i with h' | h'
    · exact h'
    · rw [hi h'] at h; norm_num at h
  have hs0 := hS.looped_ne i0 (hSdiag i0 hi0)
  -- membership in `S` is the sign class of `i0`
  have hSclass : ∀ j, A j j = a → 0 < s i0 * s j → j ∈ S := by
    intro j hj hpos
    have h := hSrows i0 hi0 j
    rw [lo (hS.same i0 j (hSdiag i0 hi0) hj hpos)] at h
    by_contra hjS
    simp only [hjS, ↓reduceIte] at h
    norm_num at h
  have hSpos : ∀ j ∈ S, 0 < s i0 * s j := by
    intro j hjS
    rcases sign_prod_trichotomy s i0 j hs0 (hS.looped_ne j (hSdiag j hjS)) with h | h
    · exact h
    · have h1 := hSrows i0 hi0 j
      simp only [hjS, ↓reduceIte] at h1
      rw [hi (hS.opposite i0 j (hSdiag i0 hi0) (hSdiag j hjS) h)] at h1
      norm_num at h1
  have hlC : s i0 * s l < 0 := by
    rcases sign_prod_trichotomy s i0 l hs0 (hS.looped_ne l hl) with h | h
    · exact absurd (hSclass l hl h) hlS
    · exact h
  let iS : Fin N → ℝ := fun i => if i ∈ S then 1 else 0
  let iC : Fin N → ℝ := fun i => if A i i = a ∧ s i0 * s i < 0 then 1 else 0
  let iF : Fin N → ℝ := fun i => if A i i = 1 ∧ A i l = a then 1 else 0
  let X : Matrix (Fin N) (Fin 3) ℝ := fun i t => ![iS i, iC i, iF i] t
  let Y : Matrix (Fin 3) (Fin N) ℝ := fun t j => ![iS j, iC j + iF j, iC j] t
  -- the four kinds of vertices
  have kinds (i : Fin N) :
      (i ∈ S ∧ iS i = 1 ∧ iC i = 0 ∧ iF i = 0) ∨
      (i ∉ S ∧ A i i = a ∧ s i0 * s i < 0 ∧ iS i = 0 ∧ iC i = 1 ∧ iF i = 0) ∨
      (A i i = 1 ∧ A i l = a ∧ iS i = 0 ∧ iC i = 0 ∧ iF i = 1) ∨
      (A i i = 1 ∧ A i l = 1 ∧ iS i = 0 ∧ iC i = 0 ∧ iF i = 0) := by
    by_cases hiS : i ∈ S
    · have hd := hSdiag i hiS
      refine Or.inl ⟨hiS, by simp [iS, hiS], ?_, by simp [iF, hd, hne]⟩
      simp [iC, not_lt.mpr (hSpos i hiS).le]
    · rcases hS.ends i i with hd | hd
      · rcases sign_prod_trichotomy s i0 i hs0 (hS.looped_ne i hd) with h | h
        · exact absurd (hSclass i hd h) hiS
        · exact Or.inr (Or.inl ⟨hiS, hd, h, by simp [iS, hiS], by simp [iC, hd, h],
            by simp [iF, hd, hne]⟩)
      · have hC0 : iC i = 0 := by simp [iC, hd, hne.symm]
        rcases hS.ends i l with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨hd, h, by simp [iS, hiS], hC0, by simp [iF, hd, h]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hd, h, by simp [iS, hiS], hC0,
            by simp [iF, hd, h, hne.symm]⟩))
  have hrowS (i j : Fin N) (hiS : i ∈ S) : endpointDeficit a A i j = iS j := by
    rw [hSrows i hiS j]
  have hcolS (i j : Fin N) (hjS : j ∈ S) : endpointDeficit a A i j = iS i := by
    rw [← hHsym, hSrows j hjS i]
  have hentry (i j : Fin N) :
      endpointDeficit a A i j = iS i * iS j + iC i * (iC j + iF j) + iF i * iC j := by
    rcases kinds i with ⟨hiS, i1, i2, i3⟩ | ⟨hiS, hid, his, i1, i2, i3⟩ |
        ⟨hid, hil, i1, i2, i3⟩ | ⟨hid, hil, i1, i2, i3⟩ <;>
      rcases kinds j with ⟨hjS, j1, j2, j3⟩ | ⟨hjS, hjd, hjs, j1, j2, j3⟩ |
        ⟨hjd, hjl, j1, j2, j3⟩ | ⟨hjd, hjl, j1, j2, j3⟩
    · rw [hrowS i j hiS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hrowS i j hiS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hrowS i j hiS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hrowS i j hiS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hcolS i j hjS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [lo (hS.same i j hid hjd (sign_prod_pos_of_opposite s i0 i j hs0 his hjs))]
      norm_num [i1, i2, i3, j1, j2, j3]
    · rw [← hHsym i j, lo ((huni j i hjd hid his).trans hjl)]
      norm_num [i1, i2, i3, j1, j2, j3]
    · rw [← hHsym i j, hi ((huni j i hjd hid his).trans hjl)]
      norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hcolS i j hjS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [lo ((huni i j hid hjd hjs).trans hil)]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hi (hS.unlooped i j hid hjd)]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hi (hS.unlooped i j hid hjd)]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hcolS i j hjS]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hi ((huni i j hid hjd hjs).trans hil)]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hi (hS.unlooped i j hid hjd)]; norm_num [i1, i2, i3, j1, j2, j3]
    · rw [hi (hS.unlooped i j hid hjd)]; norm_num [i1, i2, i3, j1, j2, j3]
  have hfac : endpointDeficit a A = X * Y := by
    ext i j
    rw [hentry i j, Matrix.mul_apply, Fin.sum_univ_three]
    simp [X, Y]
  rw [hfac]
  exact (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_width X)

end NLA.SP08.Proof

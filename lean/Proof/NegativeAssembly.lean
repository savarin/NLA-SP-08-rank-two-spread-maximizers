/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NegativeClasses
public import Proof.NoncliqueSlack
public import Proof.NonpositiveScalarClosure
public import Proof.NoncliqueCost
public import Proof.PerronOverlap
public import Proof.ComponentConstraints

/-! The differing-row case with a nonclique Perron cost (§§4.4–5.4, steps 8–9 of the map).
The slack enters only through `omega*F ≤ W`, which holds trivially at a repeated top root. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Step 8: the `W` estimate from the weighted inequality `omega*F ≤ W`, with
`F=(p-b_plus)(p+b_minus)/p^2` and `omega=4/9`; no Perron overlap is assumed. -/
lemma nonclique_W_lower_weighted (g p d delta rho tau t W bp bm : ℝ)
    (hg : 0 ≤ g ∧ g ≤ 1) (hp : 0 < p)
    (hdeq : d = bp - bm - delta) (hrho : 0 ≤ rho) (htau : 1 / 4 ≤ tau)
    (hweighted : (4 / 9 : ℝ) * ((p - bp) * (p + bm) / p ^ 2) ≤ W)
    (hmoment : 2 * bp * bm = 2 * p * delta + t - rho - d ^ 2 - 2 * d * delta)
    (hcap : g * t ≤ (2 + g) / 8 - (2 - g) * tau) :
    g * noncliqueA (1 / p) d delta + (4 / 9 : ℝ) * (1 / p) ^ 2 *
      ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W := by
  have hgnonneg := hg.1
  let u := 1 / p
  let F := (p - bp) * (p + bm) / p ^ 2
  have hscaled := mul_le_mul_of_nonneg_left hweighted (by positivity : 0 ≤ 2 * g)
  have hF : F = 1 - (d + delta) * u - bp * bm * u ^ 2 := by
    rw [hdeq]
    dsimp [F, u]
    field_simp
    ring
  have hu : p * u = 1 := by dsimp [u]; field_simp
  have hid : 2 * g * (4 / 9 : ℝ) * F =
      g * noncliqueA u d delta - g * (4 / 9 : ℝ) * u ^ 2 * t +
        g * (4 / 9 : ℝ) * u ^ 2 * rho := by
    rw [hF]
    dsimp only [noncliqueA]
    linear_combination -g * (4 / 9 : ℝ) * u ^ 2 * hmoment - (8 / 9 : ℝ) * g * delta * u * hu
  have hcap' := mul_le_mul_of_nonneg_left hcap
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 9) (sq_nonneg u))
  have htau' := mul_le_mul_of_nonneg_left htau
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (by linarith) :
      0 ≤ (4 / 9 : ℝ) * u ^ 2 * (2 - g))
  have hrho' := mul_nonneg (mul_nonneg (mul_nonneg hg.1
    (by norm_num : (0 : ℝ) ≤ 4 / 9)) (sq_nonneg u)) hrho
  change g * noncliqueA u d delta + (4 / 9 : ℝ) * u ^ 2 *
    ((2 - g) / 4 - (2 + g) / 8) ≤ 2 * g * W
  have hscaled' : 2 * g * (4 / 9 : ℝ) * F ≤ 2 * g * W := by
    simpa only [mul_assoc] using hscaled
  nlinarith [hscaled', hid]

set_option maxHeartbeats 800000 in
-- This assembly combines the trace identities, matrix master inequality, and strict margins.
/-- Step 9: the differing-row case is impossible once the weighted Perron slack holds. -/
lemma matrix_differing_weighted_impossible {k : ℕ}
    (H : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) (hH : H.IsHermitian)
    (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (g : ℝ) (hg : 0 < g ∧ g ≤ 1)
    (e : Fin 3 ↪ Fin (k + 3))
    (hsub : (-rankOneComplement H (2 - g)).submatrix e e = shiftedDiffering (2 - g))
    (f2 : Fin 2 ↪ Fin (k + 3)) (hloop : H.submatrix f2 f2 = loopNeighbor)
    (D : AlternatingEndpoints (paddedTail hH)
      (paddedInterior (rankOneComplement_isHermitian H hH (2 - g))))
    (hweighted : (4 / 9 : ℝ) * ((orderedValue hH 0 - D.hi) * (orderedValue hH 0 - D.lo) /
        orderedValue hH 0 ^ 2) ≤
      (((orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 3) → ℝ)) ^ 2 - orderedValue hH 0) *
        (orderedValue hH 0 - D.hi) * (orderedValue hH 0 - D.lo)) / orderedValue hH 0)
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
  have hmoment : 2 * D.hi * (-D.lo) = 2 * p * delta + t - rho - d ^ 2 - 2 * d * delta := by
    have hh := D.survivor_eq
    change d = D.hi + D.lo - delta at hh
    dsimp only [t, rho]
    rw [hh]
    ring
  have hcapt : g * t ≤ (2 + g) / 8 - (2 - g) * tau := by
    change 2 * g * t + 2 * beta * tau ≤ Delta at hlower
    dsimp [beta] at hlower
    linarith
  have hslack := nonclique_W_lower_weighted g p d delta rho tau t W D.hi (-D.lo)
    ⟨hg.1.le, hg.2⟩ hppos hdeq hrhononneg htau
    (by rw [show p + -D.lo = p - D.lo by ring]; exact hweighted)
    hmoment hcapt
  exact nonpositive_scalar_exclusion g p d delta rho tau W hg hp85 hdelta hrhononneg htau
    hWnonneg hstrong hslack hnecessary

/-- The Perron side of step 8: a nonnegative unit top eigenvector whose positive support holds no
isolated looped clique gives `omega*F ≤ W` for the actual `W` of the master inequality. At a
repeated top root both sides vanish; otherwise the top eigenvector is `±w`. -/
lemma perron_weighted_slack {k : ℕ} (H : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hH : H.IsHermitian) (hbinary : ∀ i j, H i j = 0 ∨ H i j = 1) (ys : List ℝ)
    (D : AlternatingEndpoints (paddedTail hH) ys) (hp : 8 / 5 < orderedValue hH 0)
    (w : Fin (k + 2) → ℝ) (hw : ∀ i, 0 ≤ w i) (hunit : w ⬝ᵥ w = 1)
    (heigen : H *ᵥ w = orderedValue hH 0 • w)
    (hno : ¬∃ S : Finset (Fin (k + 2)), S.Nonempty ∧ (∀ i ∈ S, 0 < w i) ∧
      ∀ i ∈ S, ∀ j, H i j = if j ∈ S then 1 else 0) :
    (4 / 9 : ℝ) * ((orderedValue hH 0 - D.hi) * (orderedValue hH 0 - D.lo) /
        orderedValue hH 0 ^ 2) ≤
      (((orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ)) ^ 2 - orderedValue hH 0) *
        (orderedValue hH 0 - D.hi) * (orderedValue hH 0 - D.lo)) / orderedValue hH 0 := by
  set p := orderedValue hH 0 with hpdef
  have hppos : 0 < p := by linarith
  have he := paddedTail_endpoints H hH ys D
  have hhi : D.hi ≤ p := paddedTail_upper H hH hppos.le D.hi D.hi_mem
  have hlo0 : D.lo ≤ 0 := by rw [he.2]; exact min_le_right _ _
  by_cases heq : D.hi = p
  · rw [heq, sub_self]
    simp
  · have hlt : D.hi < p := lt_of_le_of_ne hhi heq
    have hgap : orderedValue hH 1 < orderedValue hH 0 := by
      have h1 : orderedValue hH 1 ≤ D.hi := by rw [he.1]; exact le_max_left _ _
      linarith
    let c := orderedVector hH 0 ⬝ᵥ w
    have hrepr : w = c • orderedVector hH 0 := simple_top_eigenvector H hH hgap w heigen
    have hc : c ^ 2 = 1 := by
      have h := hunit
      rw [hrepr, smul_dotProduct, dotProduct_smul, orderedVector_dot] at h
      simp only [ite_true, smul_eq_mul, mul_one] at h
      nlinarith
    have hsum : (orderedVector hH 0 ⬝ᵥ (1 : Fin (k + 2) → ℝ)) ^ 2 = (∑ i, w i) ^ 2 := by
      rw [hrepr]
      simp only [dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        mul_pow, hc, one_mul]
    have hcost := nonclique_perron_cost H hH hbinary w p (by linarith) hw hunit heigen hno
    have hmargin := nonclique_cost_rational_margin p hp
    rw [hsum]
    have hF : 0 ≤ (p - D.hi) * (p - D.lo) / p ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg p)
    have hid : ((∑ i, w i) ^ 2 - p) * (p - D.hi) * (p - D.lo) / p =
        p * ((∑ i, w i) ^ 2 - p) * ((p - D.hi) * (p - D.lo) / p ^ 2) := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right (by linarith) hF

def two_embedding {n : ℕ} (u v : Fin n) (huv : u ≠ v) : Fin 2 ↪ Fin n where
  toFun := ![u, v]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- A looped vertex with an unlooped neighbour gives the loop-neighbour array in `H`. -/
lemma endpoint_loop_neighbor {N : ℕ} (a : ℝ) (ha : a < 1) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (l f : Fin N) (hll : A l l = a) (hff : A f f = 1) (hfl : A f l = a) :
    ∃ e : Fin 2 ↪ Fin N, (endpointDeficit a A).submatrix e e = loopNeighbor := by
  have hne : a ≠ 1 := ha.ne
  have hsym := hermitian_entry_symm hA
  have d1 : l ≠ f := by rintro rfl; exact hne (hll.symm.trans hff)
  refine ⟨two_embedding l f d1, ?_⟩
  have lo {i j : Fin N} (h : A i j = a) : endpointDeficit a A i j = 1 := endpointDeficit_of_low ha h
  have hi {i j : Fin N} (h : A i j = 1) : endpointDeficit a A i j = 0 := endpointDeficit_of_high h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [two_embedding, loopNeighbor, lo hll, hi hff, lo hfl, lo ((hsym f l).trans hfl)]

lemma orderedValue_zero_eq_sSup {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hA : A.IsHermitian) : sSup (Set.range hA.eigenvalues) = orderedValue hA 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨orderedIndex (k + 2) 0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have heq : hA.eigenvalues i = orderedValue hA ((orderedIndex (k + 2)).symm i) := by
    simp [orderedValue]
  rw [heq]
  exact orderedValue_antitone hA (by change 0 ≤ ((orderedIndex (k + 2)).symm i).val; omega)

/-- The rounding cap of an endpoint maximizer, written for its deficit graph with `g=1+a`. -/
lemma endpoint_cap_deficit {N : ℕ} (a : ℝ) (ha : a < 1) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian)
    (hcap : (4 * (N : ℝ) ^ 2 / (3 + a) - spread A hA ^ 2) / (1 - a) ≤ (3 + a) / 4) :
    (4 * (N : ℝ) ^ 2 / (2 + (1 + a)) -
      spread (binaryComplement (1 + a - 1) (endpointDeficit a A))
        (binaryComplement_isHermitian _ _ (endpointDeficit_isHermitian a A hA)) ^ 2) /
      (2 - (1 + a)) ≤ (2 + (1 + a)) / 4 := by
  have hBA : binaryComplement (1 + a - 1) (endpointDeficit a A) = A := by
    rw [show (1 : ℝ) + a - 1 = a by ring]
    exact binaryComplement_endpointDeficit a ha A
  rw [spread_congr hBA _ hA, show (2 : ℝ) + (1 + a) = 3 + a by ring,
    show (2 : ℝ) - (1 + a) = 1 - a by ring]
  exact hcap

/-- Steps 4, 7–9 for an actual maximizer: differing unlooped rows with a nonclique Perron
support are impossible. -/
lemma maximizer_differing_nonclique_impossible {m : ℕ} (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (s : Fin (m + 3) → ℝ) (hS : SignClasses a A s) (f g l : Fin (m + 3))
    (hf : A f f = 1) (hg : A g g = 1) (hl : A l l = a) (hdiff : A f l ≠ A g l)
    (w : Fin (m + 3) → ℝ) (hw : ∀ i, 0 ≤ w i) (hunit : w ⬝ᵥ w = 1)
    (heigen : endpointDeficit a A *ᵥ w =
      orderedValue (endpointDeficit_isHermitian a A hA) 0 • w)
    (hno : ¬∃ S : Finset (Fin (m + 3)), S.Nonempty ∧ (∀ i ∈ S, 0 < w i) ∧
      ∀ i ∈ S, ∀ j, endpointDeficit a A i j = if j ∈ S then 1 else 0) : False := by
  have ha1 : a < 1 := by linarith
  set H := endpointDeficit a A with hHdef
  have hH : H.IsHermitian := endpointDeficit_isHermitian a A hA
  have hbinary := endpointDeficit_binary a ha1 A hS.ends
  obtain ⟨e, hsub⟩ := maximizer_differing_compression a ha1 A hA s hS f g l hf hg hl hdiff
  rw [show (1 : ℝ) - a = 2 - (1 + a) by ring] at hsub
  obtain ⟨f', hf', hf'l⟩ : ∃ f', A f' f' = 1 ∧ A f' l = a := by
    rcases hS.ends f l with h | h
    · exact ⟨f, hf, h⟩
    · rcases hS.ends g l with h' | h'
      · exact ⟨g, hg, h'⟩
      · exact (hdiff (h.trans h'.symm)).elim
  obtain ⟨e2, hloop⟩ := endpoint_loop_neighbor a ha1 A hA l f' hl hf' hf'l
  have hp85 := (loop_neighbor_spectral_bounds H hH e2 hloop).1
  obtain ⟨D⟩ := complement_padded_endpoints H hH (2 - (1 + a)) (by linarith)
  have hweighted := perron_weighted_slack H hH hbinary _ D hp85 w hw hunit heigen hno
  have hcap := endpoint_cap_deficit a ha1 A hA (maximizer_cap (by omega) a ⟨ha.1.le, ha1⟩ A hA hmax)
  exact matrix_differing_weighted_impossible H hH hbinary (1 + a) ⟨by linarith, by linarith⟩ e
    hsub e2 hloop D hweighted hcap

end NLA.SP08.Proof

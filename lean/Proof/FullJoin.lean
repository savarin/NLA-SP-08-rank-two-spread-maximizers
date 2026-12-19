/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CliqueJoinIdentity
public import Proof.CliqueJoinSpectrum
public import Proof.JoinExtension
public import Proof.ReplacementDeficit
public import Proof.MaximizerWord

/-! The full join replacement of §8.8: a clique of mass `p`, an independent cell of mass `B` and a
universal cell of mass `v`, and its deficit. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- **The full join's deficit** (§8.8, (D8.6)). Let `beta = 1 - a`, `gamma = 1 + a`,
`c = 3 + a`, `N = B + p + v` with `B ≥ 2/3`, `p > 1`, the pressure equation
`p^2/(p-1) = N + beta + G` and the join equation `G(B, v) = G`. If the compression's top
eigenvalue `lambda = t + beta - beta m` (`t = B + a(p+v)`, middle eigenvalue `beta m ≥ 0`)
satisfies `lambda m = gamma B p v` and `lambda ≥ B`, then `D(Ĥ) > c v^2/4`. -/
lemma full_join_deficit_lower (a B p v G m : ℝ) (ha : 0 < a) (ha1 : a < 1) (hB : 2 / 3 ≤ B)
    (hp : 1 < p) (hv : 0 < v) (hden : 0 < 1 - v * (1 + B))
    (hpress : p ^ 2 / (p - 1) = (B + p + v) + (1 - a) + G) (hjoin : joinRunF 1 B v = G)
    (hm : 0 ≤ m)
    (hdet : (B + a * (p + v) + (1 - a) - (1 - a) * m) * m = (1 + a) * B * p * v)
    (hlam : B ≤ B + a * (p + v) + (1 - a) - (1 - a) * m) :
    (3 + a) * v ^ 2 / 4 < joinDeficit a B p v m := by
  obtain ⟨lam, hlamdef⟩ : ∃ l, l = B + a * (p + v) + (1 - a) - (1 - a) * m := ⟨_, rfl⟩
  rw [← hlamdef] at hdet hlam
  obtain ⟨t, htdef⟩ : ∃ t, t = B + a * (p + v) := ⟨_, rfl⟩
  have hb : 0 < 1 - a := by linarith
  have hs : 0 < p - 1 := by linarith
  have hB0 : 0 < B := by linarith
  have hlam0 : 0 < lam := by linarith
  -- (D8.6)
  have hJD : joinDeficit a B p v m = (3 + a) * (p - a * v - (B + p + v) / (3 + a)) ^ 2 +
      (1 + a) * ((1 - a) - (3 + a) * a) * v ^ 2 + 2 * t * ((1 + a) * v - m) +
      3 * (1 - a) * m ^ 2 := by
    have hc : 3 + a ≠ 0 := by linarith
    have hb' : 1 - a ≠ 0 := by linarith
    unfold joinDeficit joinSpreadPolynomial joinSecondCoefficient joinTrace
    rw [htdef]
    field_simp
    ring
  -- the pressure and join equations: `1 + a s - B s = v (1+B)(1 + gamma s)`, `s = p - 1`
  have hGd : G * (1 - v * (1 + B)) = v * (v + 2 * B + B * (v + B)) := by
    rw [← hjoin]
    unfold joinRunF
    have hd : 1 - v - v * B ≠ 0 := by
      have e : 1 - v - v * B = 1 - v * (1 + B) := by ring
      rw [e]
      exact hden.ne'
    simp only [one_mul, one_pow]
    field_simp
    ring
  have hA : 1 / (p - 1) + a = B + v + G := by
    have hs' : p - 1 ≠ 0 := hs.ne'
    have e : p ^ 2 / (p - 1) = p + 1 + 1 / (p - 1) := by field_simp; ring
    linarith
  have hkey : 1 + a * (p - 1) - B * (p - 1) = v * (1 + B) * (1 + (1 + a) * (p - 1)) := by
    have hs' : p - 1 ≠ 0 := hs.ne'
    have h1 : (1 / (p - 1) + a) * (1 - v * (1 + B)) = B + v * (1 + B) := by
      rw [hA]
      linear_combination hGd
    have h2 : (1 + a * (p - 1)) * (1 - v * (1 + B)) = (p - 1) * (B + v * (1 + B)) := by
      rw [← h1]
      field_simp
    linear_combination h2
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = (1 + B) * (1 + (1 + a) * (p - 1)) + a := ⟨_, rfl⟩
  have hlamZ : lam - B * p = v * Z - (1 - a) * m := by
    rw [hlamdef, hZdef]
    linear_combination hkey
  -- `x = m/v`
  obtain ⟨x, hxdef⟩ : ∃ x, x = m / v := ⟨_, rfl⟩
  have hmx : m = x * v := by rw [hxdef]; field_simp
  have hx0 : 0 ≤ x := by rw [hxdef]; exact div_nonneg hm hv.le
  subst hmx
  have hlx : lam * x = (1 + a) * B * p := by
    have : (lam * x - (1 + a) * B * p) * v = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hxp : x ≤ (1 + a) * p := by
    have h1 : x * B ≤ x * lam := mul_le_mul_of_nonneg_left hlam hx0
    have h2 : x * B ≤ (1 + a) * p * B := by
      calc x * B ≤ x * lam := h1
        _ = (1 + a) * p * B := by linear_combination hlx
    exact le_of_mul_le_mul_right h2 hB0
  have hZp : Z - (1 + a) * p = B * (1 + (1 + a) * (p - 1)) := by rw [hZdef]; ring
  have hZx : 0 ≤ Z - (1 - a) * x := by
    have h1 : 0 < B * (1 + (1 + a) * (p - 1)) := by positivity
    have h2 : (1 - a) * x ≤ x := by
      have := mul_nonneg ha.le hx0
      linear_combination this
    linear_combination -hZp + h1.le + hxp + h2
  -- `lambda (gamma - x) = gamma v (Z - beta x)`
  have hgx : lam * ((1 + a) - x) = (1 + a) * v * (Z - (1 - a) * x) := by
    linear_combination (1 + a) * hlamZ - hlx
  -- `t ≥ u0 lambda`, `u0 = (2 + 3a)/5`
  have ht : 2 / 3 + a ≤ t := by
    have := mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ p + v - 1)
    rw [htdef]
    linear_combination hB + this
  have htl : (2 + 3 * a) / 5 * lam ≤ t := by
    have hl : lam ≤ t + (1 - a) := by
      have := mul_nonneg hb.le hm
      rw [hlamdef, htdef]
      linear_combination this
    have h3 : 0 ≤ (1 - a) * (t - 2 / 3 - a) := mul_nonneg hb.le (by linarith)
    linear_combination (2 + 3 * a) / 5 * hl + 3 / 5 * h3
  obtain ⟨W, hWdef⟩ : ∃ W, W = Z - (1 - a) * x := ⟨_, rfl⟩
  rw [← hWdef] at hZx hgx
  have hmid : 2 * (1 + a) * ((2 + 3 * a) / 5) * v ^ 2 * W ≤
      2 * t * ((1 + a) * v - x * v) := by
    have e : 2 * t * ((1 + a) * v - x * v) * lam = 2 * t * (1 + a) * v ^ 2 * W := by
      linear_combination 2 * t * v * hgx
    have h2 : 0 ≤ 2 * (1 + a) * v ^ 2 * W := by positivity
    have h3 := mul_le_mul_of_nonneg_left htl h2
    have h4 : 2 * (1 + a) * ((2 + 3 * a) / 5) * v ^ 2 * W * lam ≤
        2 * t * ((1 + a) * v - x * v) * lam := by
      rw [e]
      linear_combination h3
    exact le_of_mul_le_mul_right h4 hlam0
  have hZ : 2 / 3 + (1 + a) ≤ Z := by
    have : 0 ≤ (1 + B) * ((1 + a) * (p - 1)) := by positivity
    rw [hZdef]
    linear_combination hB + this
  have hmargin := full_join_margin a ha ha1
  have hu0 : ((2 + 3 * a) / 5) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith)
  have hbr : (1 + a) * ((1 - a) - (3 + a) * a) +
      2 * (1 + a) * ((2 + 3 * a) / 5) * (2 / 3 + (1 + a)) - (1 - a) * (1 + a) ^ 2 / 3 ≤
      (1 + a) * ((1 - a) - (3 + a) * a) + 2 * (1 + a) * ((2 + 3 * a) / 5) * W +
        3 * (1 - a) * x ^ 2 := by
    have hsq : 0 ≤ 3 * (1 - a) * (x - (1 + a) * ((2 + 3 * a) / 5) / 3) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hu0 (by positivity : (0 : ℝ) ≤ (1 - a) * (1 + a) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hZ
      (by positivity : (0 : ℝ) ≤ 2 * (1 + a) * ((2 + 3 * a) / 5))
    rw [hWdef]
    linear_combination h2 + hsq + 1 / 3 * h1
  have hv2 : 0 < v ^ 2 := by positivity
  rw [hJD]
  have hsq2 : 0 ≤ (3 + a) * (p - a * v - (B + p + v) / (3 + a)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hfin := mul_lt_mul_of_pos_right (lt_of_lt_of_le hmargin hbr) hv2
  linear_combination hfin + hmid + hsq2

open Matrix

/-- The cell kernel of the full join replacement on cells `(B, P, v)`: `B` is independent,
`P` a clique, and `v` universal to `B` and to itself. -/
noncomputable def fullJoinKernel (B P v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, Real.sqrt B * Real.sqrt v; 0, P, 0; Real.sqrt B * Real.sqrt v, 0, v]

lemma fullJoinKernel_isHermitian (B P v : ℝ) : (fullJoinKernel B P v).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  change fullJoinKernel B P v j i = fullJoinKernel B P v i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The clique-join compression with masses `B, P, v` is `beta` times the normalized full join
replacement `J/beta - H` with update `sqrt(mass)`, `beta = 1 - a`. -/
lemma cliqueJoinCompression_eq_smul (a B P v : ℝ) (ha : a < 1) (hP : 0 ≤ P) (hv : 0 ≤ v) :
    cliqueJoinCompression a B P v = (1 - a) •
      -weightedComplement (fullJoinKernel B P v) (1 - a) (fun i => Real.sqrt (![B, P, v] i)) := by
  have hb : 1 - a ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliqueJoinCompression, weightedArray_apply, weights3, cliqueJoinArray,
      weightedComplement, vecMulVec_apply, fullJoinKernel] <;> field_simp <;> ring_nf <;>
    simp [Real.sq_sqrt hP, Real.sq_sqrt hv] <;> ring

lemma eigenvalues_range_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Set.range hA.eigenvalues = Set.range hB.eigenvalues := by
  subst h
  rfl

/-- **The Rayleigh gain of the full join replacement** (§§6.7, 8.9). On cells `(B, P, v)` of
total mass `N` with `B < L`, the resolvent at `-eta`, `eta = 1/L`, is explicit, the replacement
cost is `K̂ = K_P + K(B, v)`, and with `kappa = K_H - K̂ ≥ 0`, `K_H = L(N - beta L)`, the top
eigenvalue `L̂` of the replacement satisfies `2(1+1/L) kappa ≤ beta((L̂+1)^2 - (L+1)^2)`. -/
lemma full_join_replacement_gain (a B P v L N : ℝ) (ha : a < 1) (hB : 0 < B) (hP : 0 < P)
    (hv : 0 < v) (hL : 0 < L) (hBL : B < L) (hN : B + P + v = N)
    (hk : cliqueCost (1 / L) P + joinRunF (-(1 / L)) B v ≤ L * (N - (1 - a) * L)) :
    2 * (1 + 1 / L) * (L * (N - (1 - a) * L) -
        (cliqueCost (1 / L) P + joinRunF (-(1 / L)) B v)) ≤
      (1 - a) * ((sSup (Set.range (weightedComplement_isHermitian (fullJoinKernel B P v)
        (fullJoinKernel_isHermitian B P v) (1 - a)
          (fun i => Real.sqrt (![B, P, v] i))).neg.eigenvalues) + 1) ^ 2 - (L + 1) ^ 2) := by
  have hb : 0 < 1 - a := by linarith
  have hL0 : L ≠ 0 := hL.ne'
  have hLB : 0 < L - B := by linarith
  have hQ : 0 < L ^ 2 + L * v - B * v := by nlinarith [mul_pos hv hLB]
  have hQ' : L * v + L ^ 2 - B * v ≠ 0 := by
    have e : L * v + L ^ 2 - B * v = L ^ 2 + L * v - B * v := by ring
    rw [e]; exact hQ.ne'
  have hQ0 : L ^ 2 + L * v - B * v ≠ 0 := hQ.ne'
  have hLP : 0 < L + P := by linarith
  have hLP0 : L + P ≠ 0 := hLP.ne'
  have hPL0 : P + L ≠ 0 := by linarith
  set Q := L ^ 2 + L * v - B * v with hQdef
  set g : Fin 3 → ℝ := ![L ^ 2 / Q, L / (L + P), L * (L - B) / Q] with hgdef
  set w : Fin 3 → ℝ := ![B, P, v] with hwdef
  have hw : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> simp [w] <;> linarith
  have hg : ∀ i, 0 < g i ∧ g i ≤ 1 := by
    intro i
    fin_cases i
    · simp only [g, Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hQ, hQdef]
      nlinarith [mul_pos hv hLB]
    · simp only [g, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨div_pos hL hLP, by rw [div_le_one hLP]; linarith⟩
    · simp only [g, Fin.reduceFinMk, Matrix.cons_val]
      refine ⟨div_pos (mul_pos hL hLB) hQ, ?_⟩
      rw [div_le_one hQ, hQdef]
      nlinarith [mul_pos hv hLB, mul_pos hL hB]
  set Gs := ∑ i, w i * g i with hGsdef
  have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt x * Real.sqrt x = x := fun x hx => Real.mul_self_sqrt hx
  have huv : (fun i => Real.sqrt (w i)) ⬝ᵥ (fun i => Real.sqrt (w i) * g i) = Gs := by
    simp only [dotProduct, hGsdef]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  -- the resolvent equation of the cell kernel at `-1/L`
  have hkey : ∀ i, (fullJoinKernel B P v *ᵥ (fun i => Real.sqrt (w i) * g i)) i =
      L * Real.sqrt (w i) * (1 - g i) := by
    intro i
    fin_cases i
    · simp only [fullJoinKernel, mulVec, dotProduct, Fin.sum_univ_three, w, g, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.tail_cons]
      have e : Real.sqrt B * Real.sqrt v * (Real.sqrt v * (L * (L - B) / Q)) =
          Real.sqrt B * ((Real.sqrt v * Real.sqrt v) * (L * (L - B) / Q)) := by ring
      rw [e, hsq v hv.le]
      field_simp
      rw [hQdef]
      ring
    · simp only [fullJoinKernel, mulVec, dotProduct, Fin.sum_univ_three, w, g, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp
      ring
    · simp only [fullJoinKernel, mulVec, dotProduct, Fin.sum_univ_three, w, g,
        Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
      have e : Real.sqrt B * Real.sqrt v * (Real.sqrt B * (L ^ 2 / Q)) +
          0 * (Real.sqrt P * (L / (L + P))) + v * (Real.sqrt v * (L * (L - B) / Q)) =
          Real.sqrt v * ((Real.sqrt B * Real.sqrt B) * (L ^ 2 / Q) + v * (L * (L - B) / Q)) := by
        ring
      rw [e, hsq B hB.le]
      field_simp
      rw [hQdef]
      ring
  have heq : -weightedComplement (fullJoinKernel B P v) (1 - a) (fun i => Real.sqrt (w i)) *ᵥ
      (fun i => Real.sqrt (w i) * g i) =
      L • (fun i => Real.sqrt (w i) * g i) + (Gs / (1 - a) - L) • (fun i => Real.sqrt (w i)) := by
    funext i
    have hmul : (-weightedComplement (fullJoinKernel B P v) (1 - a) (fun i => Real.sqrt (w i)) *ᵥ
        (fun i => Real.sqrt (w i) * g i)) i =
        (1 / (1 - a)) * Gs * Real.sqrt (w i) -
          (fullJoinKernel B P v *ᵥ (fun i => Real.sqrt (w i) * g i)) i := by
      rw [← huv, Matrix.neg_mulVec, weightedComplement, Matrix.sub_mulVec, Matrix.smul_mulVec,
        vecMulVec_mulVec]
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
      ring
    rw [hmul, hkey i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the replacement cost
  have hden : 1 - -(1 / L) * v - (-(1 / L)) ^ 2 * v * B = Q / L ^ 2 := by
    rw [hQdef]
    field_simp
    ring
  have hK2 : joinRunF (-(1 / L)) B v = L * v * (L * v + 2 * L * B - B * v - B ^ 2) / Q := by
    unfold joinRunF
    rw [hden]
    field_simp
    ring
  have hK1 : cliqueCost (1 / L) P = L * P ^ 2 / (L + P) := by
    unfold cliqueCost
    field_simp
  have hGs : Gs = N - 1 / L * (cliqueCost (1 / L) P + joinRunF (-(1 / L)) B v) := by
    rw [hGsdef, ← hN, hK1, hK2]
    simp only [Fin.sum_univ_three, w, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    rw [hQdef]
    ring
  set kappa := L * (N - (1 - a) * L) - (cliqueCost (1 / L) P + joinRunF (-(1 / L)) B v)
    with hkdef
  have hk0 : 0 ≤ kappa := by rw [hkdef]; linarith
  have hGeq : Gs / (1 - a) = L + kappa / ((1 - a) * L) := by
    rw [hGs, hkdef]
    field_simp
    ring
  have hc : 0 ≤ Gs / (1 - a) - L := by
    rw [hGeq]
    have := div_nonneg hk0 (mul_pos hb hL).le
    linarith
  have hgain := weighted_resolvent_rayleigh_gain _
    ((weightedComplement_isHermitian (fullJoinKernel B P v) (fullJoinKernel_isHermitian B P v)
      (1 - a) (fun i => Real.sqrt (w i))).neg) w g hw hg ⟨0, hB⟩ L (Gs / (1 - a) - L) hc heq
  have hgain' : L + kappa / ((1 - a) * L) ≤
      sSup (Set.range (weightedComplement_isHermitian (fullJoinKernel B P v)
        (fullJoinKernel_isHermitian B P v) (1 - a)
          (fun i => Real.sqrt (![B, P, v] i))).neg.eigenvalues) := by
    rw [← hGeq]
    linarith
  exact replacement_spread_gain (1 - a) L _ kappa hb hL hk0 hgain'

/-- **The bottom condition** (§8.8): if `p` solves the pressure equation on `N = B + p + v` and
the join `(B, v)` has the same `G`, then `-beta` is a root of the characteristic polynomial of
the clique-join compression: `beta^3 + beta^2 t + beta e_2 + det = 0`. -/
lemma full_join_bottom_condition (a B p v G : ℝ) (hp : 1 < p) (hden : 0 < 1 - v * (1 + B))
    (hpress : p ^ 2 / (p - 1) = (B + p + v) + (1 - a) + G) (hjoin : joinRunF 1 B v = G) :
    (1 - a) ^ 3 + (1 - a) ^ 2 * joinTrace a B p v + (1 - a) * joinSecondCoefficient a B p v -
      (1 + a) * (1 - a) ^ 2 * B * p * v = 0 := by
  have hs : 0 < p - 1 := by linarith
  have hs' : p - 1 ≠ 0 := hs.ne'
  have hGd : G * (1 - v * (1 + B)) = v * (v + 2 * B + B * (v + B)) := by
    rw [← hjoin]
    have hd : 1 - 1 * v - 1 ^ 2 * v * B ≠ 0 := by
      have e : 1 - 1 * v - 1 ^ 2 * v * B = 1 - v * (1 + B) := by ring
      rw [e]; exact hden.ne'
    have := joinRunF_mul_den 1 B v hd
    linear_combination this
  have hA : 1 / (p - 1) + a = B + v + G := by
    have e : p ^ 2 / (p - 1) = p + 1 + 1 / (p - 1) := by field_simp; ring
    linarith
  have h1 : (1 / (p - 1) + a) * (1 - v * (1 + B)) = B + v * (1 + B) := by
    rw [hA]
    linear_combination hGd
  have h2 : (1 + a * (p - 1)) * (1 - v * (1 + B)) = (p - 1) * (B + v * (1 + B)) := by
    rw [← h1]
    field_simp
  unfold joinTrace joinSecondCoefficient
  linear_combination (1 - a) ^ 2 * h2

/-- **The spectrum of the full join** (§8.8). Under the bottom condition, the clique-join
compression with masses `B, P, v > 0` has bottom eigenvalue `-beta`, top eigenvalue
`lambda = t + beta - beta m` with middle eigenvalue `beta m`, `lambda m = gamma B P v`, and
`lambda ≥ B` (Rayleigh test on the first cell). -/
lemma full_join_spectrum (a B P v : ℝ) (ha : -1 < a ∧ a < 1) (hB : 0 < B) (hP : 0 < P)
    (hv : 0 < v)
    (hbot : (1 - a) ^ 3 + (1 - a) ^ 2 * joinTrace a B P v +
      (1 - a) * joinSecondCoefficient a B P v - (1 + a) * (1 - a) ^ 2 * B * P * v = 0) :
    sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 2 = -(1 - a) ∧
      sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 0 =
        B + a * (P + v) + (1 - a) - (1 - a) * cliqueJoinMiddle a B P v ∧
      (B + a * (P + v) + (1 - a) - (1 - a) * cliqueJoinMiddle a B P v) *
        cliqueJoinMiddle a B P v = (1 + a) * B * P * v ∧
      B ≤ sortedValue3 (cliqueJoinCompression_isHermitian a B P v) 0 := by
  set hC := cliqueJoinCompression_isHermitian a B P v with hCdef
  set C := cliqueJoinCompression a B P v with hCdef'
  have hb : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨hs1, hs2⟩ := cliqueJoinCompression_signs a B P v ha hB hP hv
  have h01 := sortedValue3_antitone hC (by decide : (0 : Fin 3) ≤ 1)
  have htr := three_trace C hC
  rw [cliqueJoinCompression_trace a B P v hB.le hP.le hv.le] at htr
  have he2 := three_second_coefficient C hC
  rw [cliqueJoinCompression_coeff a B P v hB.le hP.le hv.le] at he2
  have hdet := three_det C hC
  rw [cliqueJoinCompression_det a B P v hB.le hP.le hv.le] at hdet
  have hm := cliqueJoinMiddle_eigenvalue a B P v ha.2
  set s0 := sortedValue3 hC 0 with hs0
  set s1 := sortedValue3 hC 1 with hs1def
  set s2 := sortedValue3 hC 2 with hs2def
  set m := cliqueJoinMiddle a B P v with hmdef
  have hprod : ((1 - a) + s0) * ((1 - a) + s1) * ((1 - a) + s2) = 0 := by
    have e : ((1 - a) + s0) * ((1 - a) + s1) * ((1 - a) + s2) =
        (1 - a) ^ 3 + (1 - a) ^ 2 * (s0 + s1 + s2) + (1 - a) * (s0 * s1 + s0 * s2 + s1 * s2) +
          s0 * s1 * s2 := by ring
    rw [e, ← htr, ← he2, ← hdet]
    linear_combination hbot
  have hbot2 : s2 = -(1 - a) := by
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · linarith
    · linarith
  have htop : s0 = B + a * (P + v) + (1 - a) - (1 - a) * m := by
    unfold joinTrace at htr
    linarith [htr, hbot2, hm]
  refine ⟨hbot2, htop, ?_, ?_⟩
  · rw [← htop]
    have h := hdet
    rw [hbot2, hm] at h
    have hb2 : (1 - a) ^ 2 ≠ 0 := by positivity
    have : (1 - a) ^ 2 * (s0 * m - (1 + a) * B * P * v) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hb2
    · linarith
  · have hquad : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (C *ᵥ ![1, 0, 0]) = B := by
      rw [hCdef', cliqueJoinCompression_quadratic a B P v hB.le hP.le hv.le]
      norm_num
    have hext := (three_extrema C hC).1
    have hle : ∀ i, hC.eigenvalues i ≤ s0 := by
      intro i
      rw [hs0, ← hext]
      exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
    have h := quadratic_le_of_eigenvalues_le C hC s0 hle ![1, 0, 0]
    rw [hquad] at h
    have hn : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hn, mul_one] at h
    exact h

/-- **(D6.1) for the full join replacement** (§§8.8–8.9). Replace the graph by a clique of mass
`p` (the pressure root on `N`) and the join `(B, v)` with the same `G`, `N = B + p + v`,
`B ≥ 2/3`, `B < L`. If `K̂ = K_p + K(B, v) ≤ K_H = L(N - beta L)`, then with
`kappa = K_H - K̂` the original deficit `D(H) = (4N^2/c - beta^2(L+1)^2)/beta` satisfies
`D(H) > c v^2/4 + 2(1 + 1/L) kappa`. -/
lemma full_join_D61 (a B p v L N G : ℝ) (ha : 0 < a) (ha1 : a < 1) (hB : 2 / 3 ≤ B) (hp : 1 < p)
    (hv : 0 < v) (hden : 0 < 1 - v * (1 + B)) (hN : B + p + v = N)
    (hpress : p ^ 2 / (p - 1) = N + (1 - a) + G) (hjoin : joinRunF 1 B v = G) (hL : 0 < L)
    (hBL : B < L) (hk : cliqueCost (1 / L) p + joinRunF (-(1 / L)) B v ≤ L * (N - (1 - a) * L)) :
    (3 + a) * v ^ 2 / 4 + 2 * (1 + 1 / L) * (L * (N - (1 - a) * L) -
        (cliqueCost (1 / L) p + joinRunF (-(1 / L)) B v)) <
      (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) := by
  have hb : 0 < 1 - a := by linarith
  have hB0 : 0 < B := by linarith
  have hp0 : 0 < p := by linarith
  have hpress' : p ^ 2 / (p - 1) = (B + p + v) + (1 - a) + G := by rw [hN]; exact hpress
  have hbot := full_join_bottom_condition a B p v G hp hden hpress' hjoin
  obtain ⟨hs2, hs0, hdetm, hlamB⟩ :=
    full_join_spectrum a B p v ⟨by linarith, ha1⟩ hB0 hp0 hv hbot
  have hm0 : 0 ≤ cliqueJoinMiddle a B p v :=
    (cliqueJoinMiddle_pos a B p v ⟨by linarith, ha1⟩ hB0 hp0 hv).le
  have hdef := full_join_deficit_lower a B p v G (cliqueJoinMiddle a B p v) ha ha1 hB hp hv hden
    hpress' hjoin hm0 hdetm (by rw [← hs0]; exact hlamB)
  -- the deficit in spread form
  have hsq := cliqueJoinCompression_spread_polynomial a B p v ha1 hB0.le hp0.le hv.le
  have hJD : joinDeficit a B p v (cliqueJoinMiddle a B p v) =
      (4 * N ^ 2 / (3 + a) - spread (cliqueJoinCompression a B p v)
        (cliqueJoinCompression_isHermitian a B p v) ^ 2) / (1 - a) := by
    rw [hsq, joinDeficit, hN]
  -- the spread is `beta (L̂ + 1)`
  set hT := (weightedComplement_isHermitian (fullJoinKernel B p v)
    (fullJoinKernel_isHermitian B p v) (1 - a) (fun i => Real.sqrt (![B, p, v] i))).neg
    with hTdef
  have hmat := cliqueJoinCompression_eq_smul a B p v ha1 hp0.le hv.le
  have hS : ((1 - a) • -weightedComplement (fullJoinKernel B p v) (1 - a)
      (fun i => Real.sqrt (![B, p, v] i))).IsHermitian :=
    hmat ▸ cliqueJoinCompression_isHermitian a B p v
  have hext := three_extrema _ (cliqueJoinCompression_isHermitian a B p v)
  have hspread : spread (cliqueJoinCompression a B p v)
      (cliqueJoinCompression_isHermitian a B p v) =
      sortedValue3 (cliqueJoinCompression_isHermitian a B p v) 0 + (1 - a) := by
    unfold spread
    rw [hext.1, hext.2, hs2]
    ring
  have htopT : sortedValue3 (cliqueJoinCompression_isHermitian a B p v) 0 =
      (1 - a) * sSup (Set.range hT.eigenvalues) := by
    rw [← hext.1, eigenvalues_range_congr hmat _ hS, (ordered_extrema _ hS).1,
      orderedValue_smul_pos _ hT _ hb hS, (ordered_extrema _ hT).1]
  have hgain := full_join_replacement_gain a B p v L N ha1 hB0 hp0 hv hL hBL hN hk
  rw [hJD, hspread, htopT] at hdef
  set Lh := sSup (Set.range hT.eigenvalues) with hLh
  have e : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) =
      (4 * N ^ 2 / (3 + a) - ((1 - a) * Lh + (1 - a)) ^ 2) / (1 - a) +
        (1 - a) * ((Lh + 1) ^ 2 - (L + 1) ^ 2) := by
    field_simp
    ring
  rw [e]
  linarith

/-- **The large join is excluded at the maximizer** (§§8.5–8.9): the join `I(B)U(v)` of
`maximizer_join_active` cannot have `B ≥ 2/3`. Extend it to mass `N - p` (`extended_join`),
compare costs by (D8.5) (`join_extension_compensation`), replace by the full join
(`full_join_D61`), and close with the allowance (`join_branch_closure`), using only `v ≥ h`. -/
theorem large_join_excluded_at_maximizer {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (p : ExtremePair A hA) (hx : ∀ i, 0 < p.x i)
    (hbottom : sInf (Set.range hA.eigenvalues) < 0) (hY : 0 < ∑ i, p.y i) :
    let r := -sInf (Set.range hA.eigenvalues) / (1 - a)
    let eta := -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues)
    let z : Fin n → ℝ := fun i => (1 - a) * r / (∑ j, p.y j) * p.y i
    let TQ := ∑ _i ∈ Finset.univ.filter (fun i => z i < 0), 1 / r
    let U := ∑ i, 1 / r * (if z i < 0 then -z i else 0)
    let H := endpointDeficit a A
    let gH : Fin n → ℝ := fun i => sSup (Set.range hA.eigenvalues) / (∑ j, p.x j) * p.x i
    let KQ := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r)
      (negativeMask z H) (fun j => if z j < 0 then gH j else 1))
    ∀ b B v : ℝ, 0 < b → b < 1 → b ^ 2 / (1 - b) = U - TQ → KQ < cliqueCost eta b →
      0 < eta → eta < 1 → 0 < B → 0 < v → B + v ≤ TQ → eta * (B + v) < 1 →
      0 < 1 - v * (1 + B) → joinRunF 1 B v = b ^ 2 / (1 - b) → joinRunF (-eta) B v ≤ KQ →
      1 / r ≤ v → 2 / 3 ≤ B → False := by
  intro r eta z TQ U H gH KQ b B v hb hb1 hbU hKb heta0 heta1 hB hv hBv hetaBv hden hG hKle hvh
    hB23
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hb' : 0 < 1 - a := by linarith [ha.2]
  have hr : 0 < r := div_pos (neg_pos.mpr hbottom) hb'
  have h1r : 0 < 1 / r := by positivity
  -- the initial bounds of the join
  have hetaB : eta * B < 1 := by nlinarith
  have hKlt : joinRunF (-eta) B v < cliqueCost eta b := lt_of_le_of_lt hKle hKb
  obtain ⟨hthr, hvD, -, -, -, -⟩ :=
    join_initial_bounds eta b B v heta0 heta1 hb hb1 hB hv hetaB hden hG hKlt
  -- normalization: `L`, `N`, `eta = 1/L`
  set L := sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues) with hLdef
  set N := (n : ℝ) * (1 / r) with hNdef
  obtain ⟨r', L', N', hr', -, -, hL', hSi, hSt, -⟩ :=
    positive_maximizer_normalization hn2 a ha A hA hbox hmax p
  have htop : 0 < sSup (Set.range hA.eigenvalues) := by
    rw [← hSt]
    exact mul_pos (mul_pos hb' hr') hL'
  have hL : 0 < L := div_pos htop (neg_pos.mpr hbottom)
  have hetaL : eta * L = 1 := by
    rw [hLdef]
    change -sInf (Set.range hA.eigenvalues) / sSup (Set.range hA.eigenvalues) *
      (sSup (Set.range hA.eigenvalues) / -sInf (Set.range hA.eigenvalues)) = 1
    have h1 : sInf (Set.range hA.eigenvalues) ≠ 0 := hbottom.ne
    field_simp
  have heta_eq : eta = 1 / L := by
    field_simp
    linarith
  -- the allowance (D6.1) right side
  have hD : (4 * N ^ 2 / (3 + a) - (1 - a) ^ 2 * (L + 1) ^ 2) / (1 - a) ≤
      (3 + a) * (1 / r) ^ 2 / 4 := by
    obtain ⟨hD1, hD2⟩ := maximizer_deficit_bound hn2 a ⟨by linarith [ha.1], ha.2⟩ A hA hmax hbottom
    exact hD1.trans hD2
  -- the pressure root `p` and the mass `N - p`
  obtain ⟨hsumT, -, q, -, hq1, -, hqTP, hqP, hqpress, -⟩ :=
    positive_maximizer_replacement hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hsumT' : ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ = n * (1 / r) :=
    hsumT
  have hqTP' : q ≤ ∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r := hqTP
  have hqpress' : q ^ 2 / (q - 1) =
      (∑ _i ∈ Finset.univ.filter (fun i => 0 < z i), 1 / r + TQ) + (1 - a) + (U - TQ) := hqpress
  have hpress : q ^ 2 / (q - 1) = N + (1 - a) + b ^ 2 / (1 - b) := by
    rw [hqpress', hsumT', hbU]
  have hBvM : B + v ≤ N - q := by linarith
  obtain ⟨-, hsmall⟩ := positive_maximizer_eta_small hn2 a ha A hA hbox hmax p
  have hsmall' : eta * (N - 1) < 1 := hsmall
  have hetaM : eta * (N - q) < 1 := by
    have h1 := mul_pos heta0 (by linarith : (0 : ℝ) < q - 1)
    have e : eta * (N - q) = eta * (N - 1) - eta * (q - 1) := by ring
    linarith
  -- the extended join and the compensation (D8.5)
  obtain ⟨y, w, hBy, hw, hwv, hyw, hdy, hjy, hey, hDy⟩ :=
    extended_join eta b B v (N - q) heta0 heta1 hb hb1 hB hv hBvM hetaM hG hthr
  have hcomp := join_extension_compensation eta B v y w heta0 heta1 hB23 hBy hw hwv hey hden hdy
    (hG.trans hjy.symm) hvD hDy
  have hKyw : joinRunF (-eta) y w ≤ joinRunF (-eta) B v := by
    have h1 : 0 ≤ v ^ 2 - w ^ 2 := by
      have := mul_nonneg (sub_nonneg.mpr hwv) (by linarith : (0 : ℝ) ≤ v + w)
      linear_combination this
    have h2 := le_trans h1 hcomp
    have h3 : (0 : ℝ) ≤ joinRunF (-eta) B v - joinRunF (-eta) y w :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact h2) (by linarith : (0 : ℝ) < 2 * (1 + eta))
    linarith
  -- the cost split `K_H = K_P + K_Q`, `K_P ≥ K_p`
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hX : 0 < ∑ j, p.x j := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hKH : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) H gH) =
      L * (N - (1 - a) * L) := top_vector_cost a ha.2 A hA p hbottom htop hX
  obtain ⟨hz0, hcut, -⟩ :=
    maximizer_negative_equation hn0 a ha.2 A hA hbox hmax p hx hbottom hY
  have hz0' : ∀ i, z i ≠ 0 := hz0
  have hcut' : ∀ i j, z i * z j < 0 → H i j = 0 := hcut
  set KP := weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) (positiveMask z H)
    (fun j => if 0 < z j then gH j else 1)) with hKPdef
  have hsplit : weightedPair (fun _ => 1 / r) 1 (kernelAction (fun _ => 1 / r) H gH) =
      KP + KQ := mask_cost_split (fun _ => 1 / r) z H gH hz0' hcut'
  have hKP : cliqueCost eta q ≤ KP :=
    (positive_maximizer_positive_side_cost hn2 a ha A hA hbox hmax p hx hbottom hY).2.2 q
      (by linarith) hqP
  -- (D6.1) for the full join on `(y, q, w)`
  have hk : cliqueCost (1 / L) q + joinRunF (-(1 / L)) y w ≤ L * (N - (1 - a) * L) := by
    rw [← heta_eq]
    linarith
  have hyL : y < L := by
    have h1 : eta * y < eta * L := by rw [hetaL]; exact hey
    exact lt_of_mul_lt_mul_left h1 heta0.le
  have hD61 := full_join_D61 a y q w L N (b ^ 2 / (1 - b)) ha.1 ha.2 (le_trans hB23 hBy) hq1 hw
    hdy (by linarith) hpress hjy hL hyL hk
  rw [← heta_eq] at hD61
  -- the closure
  have hkappa : joinRunF (-eta) B v - joinRunF (-eta) y w ≤
      L * (N - (1 - a) * L) - (cliqueCost eta q + joinRunF (-eta) y w) := by linarith
  have h2 := mul_le_mul_of_nonneg_left hkappa (by linarith : (0 : ℝ) ≤ 2 * (1 + eta))
  exact join_branch_closure (3 + a) v w (1 / r) _ (by linarith [ha.1]) (by linarith [ha.2]) hw.le
    hwv h1r hvh (by linarith) hD

/-- **The positive branch** (§§6–8): for `0 < a < 1` and `n ≥ 3` every maximizer's spread is at
most the conjectured value. -/
theorem positive_branch_bound : PositiveBranchBound := by
  apply positive_branch_of_active_join
  intro n hn a ha A hA hbox hmax p hx hbot hY r eta z TQ U H gH KQ b B v h1 h2 h3 h4 h5 h6 h7 h8
    h9 h10 h11 h12 h13 h14
  exfalso
  rcases le_or_gt B (2 / 3) with hB | hB
  · exact small_join_excluded_at_maximizer hn a ha A hA hbox hmax p hx hbot hY b B v h1 h2 h3 h4
      h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hB
  · exact large_join_excluded_at_maximizer hn a ha A hA hbox hmax p hx hbot hY b B v h1 h2 h3 h4
      h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hB.le

end NLA.SP08.Proof

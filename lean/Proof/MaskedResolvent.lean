/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ResolventBounds

/-! The small-mass resolvent for a kernel supported on a set (§§6.3, 6.7): only the mass of the
support enters the smallness condition. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- If the kernel columns vanish off `S` and `eta * Σ_S w < 1`, the resolvent equation
`g + eta K g = 1` has a solution with `0 ≤ g ≤ 1`. Off `S` the weights do not enter `K`, so they
are replaced by a small positive constant and `small_mass_resolvent_exists` applies. -/
lemma masked_small_mass_resolvent_exists {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (S : Finset (Fin n))
    (hS : ∀ i j, j ∉ S → D i j = 0) (eta : ℝ) (heta : 0 ≤ eta)
    (hsmall : eta * (∑ i ∈ S, w i) < 1) :
    ∃ g : Fin n → ℝ, (∀ i, g i + eta * kernelAction w D g i = 1) ∧ ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by
  set m := ∑ i ∈ S, w i
  have hgap : 0 < 1 - eta * m := by linarith
  set δ := (1 - eta * m) / (2 * (eta * n + 1))
  have hden : 0 < 2 * (eta * n + 1) := by positivity
  have hδ : 0 < δ := div_pos hgap hden
  set w' : Fin n → ℝ := fun i => if i ∈ S then w i else δ
  have hw' : ∀ i, 0 < w' i := fun i => by simp only [w']; split_ifs <;> [exact hw i; exact hδ]
  have hsum : ∑ i, w' i ≤ m + n * δ := by
    have hsplit : ∑ i, w' i = ∑ i ∈ S, w i + ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), δ := by
      simp only [w']
      rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (fun i => i ∉ S)).card : ℝ) ≤ n := by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => i ∉ S)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    nlinarith
  have hsmall' : eta * (∑ i, w' i) < 1 := by
    have h1 : eta * (∑ i, w' i) ≤ eta * m + eta * n * δ := by nlinarith
    have h2 : eta * n * δ < 1 - eta * m := by
      have h3 : eta * n * δ * (2 * (eta * n + 1)) = eta * n * (1 - eta * m) := by
        simp only [δ]
        field_simp
      have h4 : 0 ≤ eta * (n : ℝ) := by positivity
      nlinarith
    linarith
  have hker : ∀ g i, kernelAction w' D g i = kernelAction w D g i := by
    intro g i
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · simp only [w', hj, ite_true]
    · simp only [w', hj, ite_false, hS i j hj, zero_mul, mul_zero]
  obtain ⟨g, hg, hbounds⟩ := small_mass_resolvent_exists hn w' hw' D hD hentries eta heta hsmall'
  refine ⟨g, fun i => by rw [← hker]; exact hg i, fun i => ⟨?_, (hbounds i).2⟩⟩
  linarith [(hbounds i).1]

end NLA.SP08.Proof

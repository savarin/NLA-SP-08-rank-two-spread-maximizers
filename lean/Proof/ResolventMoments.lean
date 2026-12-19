/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SecondComponentLocation
public import Proof.SpectralCoordinates
public import Proof.RayleighBounds

/-! The resolvent moment bound (D10.9) of §10.7, by spectral coordinates. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- Spectral coordinates of a symmetric matrix: `⟨u_i, D x⟩ = λ_i ⟨u_i, x⟩`. -/
lemma orderedVector_dot_mulVec {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.IsHermitian)
    (x : Fin m → ℝ) (i : Fin m) :
    orderedVector hD i ⬝ᵥ (D *ᵥ x) = orderedValue hD i * (orderedVector hD i ⬝ᵥ x) := by
  have hT : Dᵀ = D := by
    have h := hD.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.dotProduct_mulVec]
  have hv : ∀ v : Fin m → ℝ, v ᵥ* D = D *ᵥ v := by
    intro v
    rw [← Matrix.vecMul_transpose, hT]
  rw [hv, orderedVector_eigen, smul_dotProduct, smul_eq_mul]

/-- Parseval in the ordered eigenbasis: `⟨a, b⟩ = ∑ ⟨u_i, a⟩⟨u_i, b⟩`. -/
lemma ordered_dot {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.IsHermitian)
    (a b : Fin m → ℝ) :
    a ⬝ᵥ b = ∑ i, (orderedVector hD i ⬝ᵥ a) * (orderedVector hD i ⬝ᵥ b) := by
  have h := family_combination_dot (orderedVector hD) (orderedVector_dot hD)
    (fun i => orderedVector hD i ⬝ᵥ a) (fun i => orderedVector hD i ⬝ᵥ b)
  rw [orderedVector_expansion, orderedVector_expansion] at h
  exact h

/-- (D10.9) (§10.7): for a symmetric `D` whose eigenvalues satisfy `λ^2 ≤ q^2` and `λ < 1`, and
`y` with `y - D y = 1`, `(1 - q^2) ⟨D1, D y⟩ ≤ ⟨D1, D1⟩ + ⟨D1, D(D1)⟩`, that is
`(1 - q^2)(G - M) ≤ T_2 + T_3`. -/
lemma resolvent_moment_bound {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (hD : D.IsHermitian)
    (q : ℝ) (hspec : ∀ i, orderedValue hD i ^ 2 ≤ q ^ 2) (hlt : ∀ i, orderedValue hD i < 1)
    (y : Fin m → ℝ) (hy : y - D *ᵥ y = 1) :
    (1 - q ^ 2) * ((D *ᵥ 1) ⬝ᵥ (D *ᵥ y)) ≤
      (D *ᵥ 1) ⬝ᵥ (D *ᵥ 1) + (D *ᵥ 1) ⬝ᵥ (D *ᵥ (D *ᵥ 1)) := by
  set l := orderedValue hD with hl
  set c : Fin m → ℝ := fun i => orderedVector hD i ⬝ᵥ (1 : Fin m → ℝ) with hc
  have hcoef := orderedVector_dot_mulVec hD
  -- coordinates of y
  have hcy : ∀ i, orderedVector hD i ⬝ᵥ y = c i / (1 - l i) := by
    intro i
    have h1 : orderedVector hD i ⬝ᵥ (y - D *ᵥ y) = c i := by rw [hy]
    rw [dotProduct_sub, hcoef] at h1
    have hne : 1 - l i ≠ 0 := by linarith [hlt i]
    rw [eq_div_iff hne]
    linarith
  have hG : (D *ᵥ 1) ⬝ᵥ (D *ᵥ y) = ∑ i, l i ^ 2 * c i ^ 2 / (1 - l i) := by
    rw [ordered_dot hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoef, hcoef, hcy]
    ring
  have hT2 : (D *ᵥ 1) ⬝ᵥ (D *ᵥ 1) = ∑ i, l i ^ 2 * c i ^ 2 := by
    rw [ordered_dot hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoef]
    ring
  have hT3 : (D *ᵥ 1) ⬝ᵥ (D *ᵥ (D *ᵥ 1)) = ∑ i, l i ^ 3 * c i ^ 2 := by
    rw [ordered_dot hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoef, hcoef, hcoef]
    ring
  rw [hG, hT2, hT3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 < 1 - l i := by linarith [hlt i]
  have hcl : 0 ≤ l i ^ 2 * c i ^ 2 := by positivity
  rw [mul_div_assoc', div_le_iff₀ h1]
  have : (1 - q ^ 2) ≤ (1 + l i) * (1 - l i) := by nlinarith [hspec i]
  nlinarith [mul_le_mul_of_nonneg_left this hcl]

/-- The exterior bound of §9.2: for a symmetric `K` with eigenvalues `λ ≤ 1` and `1 + eta λ > 0`,
the solution of `g + eta K g = 1` satisfies `⟨1, g⟩ ≥ ⟨1, 1⟩/(1 + eta)`. -/
lemma resolvent_sum_lower {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.IsHermitian)
    (eta : ℝ) (heta : 0 ≤ eta) (hspec : ∀ i, orderedValue hK i ≤ 1)
    (hpos : ∀ i, 0 < 1 + eta * orderedValue hK i) (g : Fin m → ℝ)
    (hg : g + eta • (K *ᵥ g) = 1) :
    ((1 : Fin m → ℝ) ⬝ᵥ (1 : Fin m → ℝ)) / (1 + eta) ≤ (1 : Fin m → ℝ) ⬝ᵥ g := by
  set l := orderedValue hK with hl
  set c : Fin m → ℝ := fun i => orderedVector hK i ⬝ᵥ (1 : Fin m → ℝ) with hc
  have hcoef := orderedVector_dot_mulVec hK
  have hcg : ∀ i, orderedVector hK i ⬝ᵥ g = c i / (1 + eta * l i) := by
    intro i
    have h1 : orderedVector hK i ⬝ᵥ (g + eta • (K *ᵥ g)) = c i := by rw [hg]
    rw [dotProduct_add, dotProduct_smul, hcoef, smul_eq_mul] at h1
    rw [eq_div_iff (hpos i).ne']
    linarith
  have h1 : 0 < 1 + eta := by linarith
  rw [ordered_dot hK, ordered_dot hK 1 g, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hcg]
  change c i * c i / (1 + eta) ≤ c i * (c i / (1 + eta * l i))
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_left (mul_self_nonneg _) (hpos i)
  nlinarith [hspec i]

/-- §10.12: a looped universal vertex `i0` in a symmetric nonnegative matrix on `m` vertices gives
top eigenvalue at least `mu`, where `mu^2 = mu + (m - 1)` and `mu > 0`, by the test vector
`(mu, 1, ..., 1)`, an eigenvector of the looped star below `D`. -/
lemma universal_vertex_root_lower {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (hD : D.IsHermitian)
    (hnn : ∀ i j, 0 ≤ D i j) (hsymm : ∀ i j, D i j = D j i) (i0 : Fin m)
    (huniv : ∀ j, D i0 j = 1) (mu : ℝ) (hmu : 0 < mu) (hmueq : mu ^ 2 = mu + ((m : ℝ) - 1)) :
    mu ≤ sSup (Set.range hD.eigenvalues) := by
  set v : Fin m → ℝ := fun j => if j = i0 then mu else 1 with hv
  have hv0 : ∀ j, 0 ≤ v j := by
    intro j
    simp only [hv]
    split_ifs <;> linarith
  set C : Matrix (Fin m) (Fin m) ℝ := fun i j => if i = i0 ∨ j = i0 then 1 else 0 with hC
  have hCD : ∀ i j, C i j ≤ D i j := by
    intro i j
    simp only [hC]
    split_ifs with h
    · rcases h with h | h
      · rw [h, huniv]
      · rw [h, hsymm, huniv]
    · exact hnn i j
  have hsumv : ∑ j, v j = mu + ((m : ℝ) - 1) := by
    have : ∀ j, v j = 1 + (if j = i0 then mu - 1 else 0) := by
      intro j
      simp only [hv]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
    ring
  have hCv : C *ᵥ v = mu • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = i0
    · have : ∀ j, C i j * v j = v j := by
        intro j
        simp [hC, hi]
      rw [Finset.sum_congr rfl fun j _ => this j, hsumv, hi]
      simp only [hv, ite_true]
      linarith
    · have : ∀ j, C i j * v j = if j = i0 then mu else 0 := by
        intro j
        simp only [hC, hv]
        by_cases hj : j = i0 <;> simp [hi, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite_eq']
      simp [hv, hi]
  have hquadC : v ⬝ᵥ (C *ᵥ v) = mu * (v ⬝ᵥ v) := by
    rw [hCv, dotProduct_smul, smul_eq_mul]
  have hCDq : v ⬝ᵥ (C *ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv0 i)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCD i j) (hv0 j)
  have hup := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
  have hvv : 0 < v ⬝ᵥ v := by
    have h1 : v i0 * v i0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i0)
    have h2 : v i0 = mu := by simp [hv]
    rw [h2] at h1
    nlinarith
  have : mu * (v ⬝ᵥ v) ≤ sSup (Set.range hD.eigenvalues) * (v ⬝ᵥ v) := by linarith
  exact le_of_mul_le_mul_right this hvv

/-- §10.2: a looped vertex `i0` with a neighbour `j0 ≠ i0` in a symmetric nonnegative matrix gives
top eigenvalue at least `mu` with `mu^2 = mu + 1`, `mu > 0` (the golden ratio), by the test vector
supported on `i0` (value `mu`) and `j0` (value `1`). -/
lemma loop_edge_root_lower {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (hD : D.IsHermitian)
    (hnn : ∀ i j, 0 ≤ D i j) (hsymm : ∀ i j, D i j = D j i) (i0 j0 : Fin m) (hij : i0 ≠ j0)
    (hloop : D i0 i0 = 1) (hedge : D i0 j0 = 1) (mu : ℝ) (hmu : 0 < mu) (hmueq : mu ^ 2 = mu + 1) :
    mu ≤ sSup (Set.range hD.eigenvalues) := by
  set v : Fin m → ℝ := fun j => if j = i0 then mu else if j = j0 then 1 else 0 with hv
  have hv0 : ∀ j, 0 ≤ v j := by
    intro j
    simp only [hv]
    split_ifs <;> linarith
  have hvi0 : v i0 = mu := by simp [hv]
  have hvj0 : v j0 = 1 := by simp [hv, hij.symm]
  have hvo : ∀ j, j ≠ i0 → j ≠ j0 → v j = 0 := by
    intro j h1 h2
    simp [hv, h1, h2]
  -- sums over the support {i0, j0}
  have hsum2 : ∀ f : Fin m → ℝ, (∀ j, j ≠ i0 → j ≠ j0 → f j = 0) →
      ∑ j, f j = f i0 + f j0 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {i0, j0})
      (fun j _ hj => hf j (fun h => hj (by simp [h])) (fun h => hj (by simp [h])))]
    rw [Finset.sum_pair hij]
  have hvv : v ⬝ᵥ v = mu ^ 2 + 1 := by
    simp only [dotProduct]
    rw [hsum2 (fun j => v j * v j) (fun j h1 h2 => by simp [hvo j h1 h2]), hvi0, hvj0]
    ring
  have hq : mu ^ 2 + 2 * mu ≤ v ⬝ᵥ (D *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [hsum2 (fun i => v i * ∑ j, D i j * v j) (fun i h1 h2 => by simp [hvo i h1 h2])]
    rw [hsum2 (fun j => D i0 j * v j) (fun j h1 h2 => by simp [hvo j h1 h2]),
      hsum2 (fun j => D j0 j * v j) (fun j h1 h2 => by simp [hvo j h1 h2])]
    rw [hvi0, hvj0, hloop, hedge, hsymm j0 i0, hedge]
    nlinarith [hnn j0 j0]
  have hup := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) v
  rw [hvv] at hup
  have hkey : mu * (mu ^ 2 + 1) = mu ^ 2 + 2 * mu := by nlinarith [hmueq]
  have h2 : mu * (mu ^ 2 + 1) ≤ sSup (Set.range hD.eigenvalues) * (mu ^ 2 + 1) := by linarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end NLA.SP08.Proof

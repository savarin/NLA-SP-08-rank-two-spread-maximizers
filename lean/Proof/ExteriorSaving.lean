/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstComponent

/-! Tools for (D9.2)–(D9.3) at the maximizer (§§9.2–9.3): the resolvent bound on a vertex set
carrying the kernel, the scaling of the top eigenvalue under equal cell masses, the cost
saving with the exact remainder `R min g`, and the kernel mass of a `0/1` kernel. -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

/-- The resolvent quadratic bound for any right side: if `g + eta K g = v`, every eigenvalue of
`K` is at most one and `1 + eta λ > 0`, then `v·v/(1+eta) ≤ v·g`. -/
lemma resolvent_quadratic_lower {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.IsHermitian)
    (eta : ℝ) (heta : 0 ≤ eta) (hspec : ∀ i, orderedValue hK i ≤ 1)
    (hpos : ∀ i, 0 < 1 + eta * orderedValue hK i) (v g : Fin m → ℝ)
    (hg : g + eta • (K *ᵥ g) = v) : (v ⬝ᵥ v) / (1 + eta) ≤ v ⬝ᵥ g := by
  set l := orderedValue hK with hl
  set c : Fin m → ℝ := fun i => orderedVector hK i ⬝ᵥ v with hc
  have hcoef := orderedVector_dot_mulVec hK
  have hcg : ∀ i, orderedVector hK i ⬝ᵥ g = c i / (1 + eta * l i) := by
    intro i
    have h1 : orderedVector hK i ⬝ᵥ (g + eta • (K *ᵥ g)) = c i := by rw [hg]
    rw [dotProduct_add, dotProduct_smul, hcoef, smul_eq_mul] at h1
    rw [eq_div_iff (hpos i).ne']
    linarith
  have h1 : 0 < 1 + eta := by linarith
  rw [ordered_dot hK, ordered_dot hK v g, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hcg]
  change c i * c i / (1 + eta) ≤ c i * (c i / (1 + eta * l i))
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_left (mul_self_nonneg _) (hpos i)
  nlinarith [hspec i]

/-- (D9.2), exterior bound: if the kernel `K` lives on `O × O`, `g + eta K g = 1`, every
eigenvalue of `K` is at most one and `1 + eta λ > 0`, then `|O|/(1+eta) ≤ ∑_{i∈O} g_i`. -/
lemma masked_resolvent_sum_lower {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (hK : K.IsHermitian)
    (eta : ℝ) (heta : 0 ≤ eta) (hspec : ∀ i, orderedValue hK i ≤ 1)
    (hpos : ∀ i, 0 < 1 + eta * orderedValue hK i) (O : Finset (Fin m))
    (hsupp : ∀ i j, K i j ≠ 0 → i ∈ O ∧ j ∈ O) (g : Fin m → ℝ)
    (hg : g + eta • (K *ᵥ g) = 1) : (O.card : ℝ) / (1 + eta) ≤ ∑ i ∈ O, g i := by
  classical
  set v : Fin m → ℝ := fun i => if i ∈ O then 1 else 0 with hv
  set g1 : Fin m → ℝ := fun i => g i - (if i ∈ O then 0 else 1) with hg1
  have hKout : ∀ i, (K *ᵥ fun j => if j ∈ O then (0 : ℝ) else 1) i = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ O
    · simp [hj]
    · have : K i j = 0 := by
        by_contra h
        exact hj (hsupp i j h).2
      simp [this]
  have hg1eq : g1 + eta • (K *ᵥ g1) = v := by
    have hsplit : g1 = g - fun j => if j ∈ O then (0 : ℝ) else 1 := by
      funext i
      simp [hg1]
    rw [hsplit, Matrix.mulVec_sub]
    funext i
    have h1 := congrFun hg i
    have h2 := hKout i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h1 ⊢
    rw [h2]
    simp only [hv]
    split_ifs with h <;> linarith
  have h := resolvent_quadratic_lower K hK eta heta hspec hpos v g1 hg1eq
  have hvv : v ⬝ᵥ v = O.card := by
    simp only [hv, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ O)]
    have h1 : ∑ x ∈ Finset.univ.filter (· ∈ O), (if x ∈ O then (1 : ℝ) else 0) *
        (if x ∈ O then 1 else 0) = O.card := by
      rw [Finset.sum_congr rfl fun x hx => by
        rw [ite_eq_left (Finset.mem_filter.mp hx).2]]
      simp
    have h2 : ∑ x ∈ Finset.univ.filter (· ∉ O), (if x ∈ O then (1 : ℝ) else 0) *
        (if x ∈ O then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [ite_eq_right (Finset.mem_filter.mp hx).2]; norm_num
    rw [h1, h2, add_zero]
  have hvg : v ⬝ᵥ g1 = ∑ i ∈ O, g i := by
    simp only [hv, hg1, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ O) fun x _ hx => by simp [hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  rw [hvv, hvg] at h
  exact h

/-- Equal cell masses scale the kernel: `weightedArray (fun _ => w) D = w • D` for `w ≥ 0`. -/
lemma weightedArray_const {n : ℕ} (w : ℝ) (hw : 0 ≤ w)
    (D : Matrix (Fin n) (Fin n) ℝ) : weightedArray (fun _ => w) D = w • D := by
  funext i j
  rw [weightedArray_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc √w * D i j * √w = (√w * √w) * D i j := by ring
    _ = w * D i j := by rw [Real.mul_self_sqrt hw]

/-- Equal cell masses `w > 0` scale the top eigenvalue of a nonnegative kernel by `w`. -/
lemma weighted_top_const {n : ℕ} (hn : 0 < n) (w : ℝ) (hw : 0 < w)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian) (hnn : ∀ i j, 0 ≤ D i j) :
    sSup (Set.range (weightedArray_isHermitian (fun _ => w) D hD).eigenvalues) =
      w * sSup (Set.range hD.eigenvalues) := by
  set hW := weightedArray_isHermitian (fun _ => w) D hD
  have hWeq := weightedArray_const w hw.le D
  have hWnn : ∀ i j, 0 ≤ weightedArray (fun _ => w) D i j := by
    intro i j
    rw [hWeq]
    exact mul_nonneg hw.le (hnn i j)
  have hquadW : ∀ x : Fin n → ℝ,
      x ⬝ᵥ (weightedArray (fun _ => w) D *ᵥ x) = w * (x ⬝ᵥ (D *ᵥ x)) := by
    intro x
    rw [hWeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨u, -, hu, hueig⟩ := nonnegative_top_eigenvector hn _ hW hWnn
  obtain ⟨y, -, hy, hyeig⟩ := nonnegative_top_eigenvector hn D hD hnn
  have hupD := quadratic_le_of_eigenvalues_le D hD (sSup (Set.range hD.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) u
  have hupW := quadratic_le_of_eigenvalues_le _ hW (sSup (Set.range hW.eigenvalues))
    (fun i => le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) y
  have h1 : u ⬝ᵥ (weightedArray (fun _ => w) D *ᵥ u) = sSup (Set.range hW.eigenvalues) := by
    rw [hueig, dotProduct_smul, hu, smul_eq_mul, mul_one]
  have h2 : y ⬝ᵥ (D *ᵥ y) = sSup (Set.range hD.eigenvalues) := by
    rw [hyeig, dotProduct_smul, hy, smul_eq_mul, mul_one]
  rw [hquadW] at h1 hupW
  rw [hu] at hupD
  rw [hy, h2] at hupW
  apply le_antisymm
  · rw [← h1]
    exact mul_le_mul_of_nonneg_left (by linarith) hw.le
  · linarith

/-- The cost saving with the exact remainder (§6.4 at `z = -eta`): for a kernel `D` with entries in
`[0,1]`, root `q` of `weightedArray w D`, `g + eta D g = 1` and `lo ≤ g`,
`K_q + (⟨1, D 1⟩ - q^2) lo ≤ ⟨1, D g⟩`. -/
lemma replacement_cost_remainder {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian)
    (hentries : ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1) (eta lo : ℝ) (heta : 0 ≤ eta)
    (g : Fin n → ℝ) (hlo : ∀ i, lo ≤ g i) (heq : ∀ i, g i + eta * kernelAction w D g i = 1) :
    cliqueCost eta (sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues)) +
        (weightedPair w 1 (kernelAction w D 1) -
          sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) ^ 2) * lo ≤
      weightedPair w 1 (kernelAction w D g) := by
  set q := sSup (Set.range (weightedArray_isHermitian w D hD).eigenvalues) with hqdef
  have hq : 0 ≤ q := by
    obtain ⟨f, hf, -, hfmean⟩ := weighted_perron_normalization hn w hw D hD hentries
    rw [← hqdef] at hfmean
    rw [← hfmean]
    exact Finset.sum_nonneg fun i _ => by
      have := (hf i).1
      have := hw i
      simp only [Pi.one_apply, mul_one]
      positivity
  obtain ⟨f, hf, hfeigen, hfmean⟩ := weighted_perron_normalization hn w hw D hD hentries
  have hz : 1 - -eta * q ≠ 0 := by
    have hpos : 0 < 1 + eta * q := by positivity
    nlinarith
  have heq' : ∀ i, g i - -eta * kernelAction w D g i = 1 := by
    intro i
    nlinarith [heq i]
  have hhi : ∀ i, lo ≤ g i ∧ g i ≤ ∑ j, |g j| := fun i =>
    ⟨hlo i, le_trans (le_abs_self _) (Finset.single_le_sum (f := fun j => |g j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨hlow, -⟩ := perron_resolvent_remainder_bounds w (fun i => (hw i).le) D hD
    (fun i j => (hentries i j).1) q (-eta) lo (∑ j, |g j|) hz f g hfeigen hfmean
    (fun i => (hf i).2) hhi heq'
  have hid : 1 - -eta * q = 1 + eta * q := by ring
  rw [hid] at hlow
  simp only [cliqueCost]
  linarith

/-- The kernel mass of a `0/1` kernel with equal cell masses `h`: `⟨1, D 1⟩ = h^2 ∑ D_ij^2`. -/
lemma kernel_mass_binary {n : ℕ} (h : ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hbin : ∀ i j, D i j = 0 ∨ D i j = 1) :
    weightedPair (fun _ => h) 1 (kernelAction (fun _ => h) D 1) = h ^ 2 * ∑ i, ∑ j, D i j ^ 2 := by
  simp only [weightedPair, kernelAction, Pi.one_apply, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases hbin i j with hij | hij <;> rw [hij] <;> ring

end NLA.SP08.Proof

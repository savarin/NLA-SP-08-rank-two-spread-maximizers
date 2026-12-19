/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CutStructure
public import Proof.MixedIncidence
public import Proof.ComparisonAllowance
public import Proof.DifferingRows

/-! Sign classes of an asymmetric maximizer and exclusion of mixed incidence (§§1.5, 3.1, 4.2). -/

@[expose] public section

namespace NLA.SP08.Proof

open Matrix

lemma spread_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : spread A hA = spread B hB := by
  subst h
  rfl

lemma hermitian_entry_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i j : Fin n) : A j i = A i j := by
  have h := congrFun (congrFun hA.eq i) j
  simpa only [Matrix.conjTranspose_apply, star_trivial] using h

lemma endpointDeficit_of_low {n : ℕ} {a : ℝ} (ha : a < 1) {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (h : A i j = a) : endpointDeficit a A i j = 1 := by
  simp only [endpointDeficit, h, div_self (by linarith : 1 - a ≠ 0)]

lemma endpointDeficit_of_high {n : ℕ} {a : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (h : A i j = 1) : endpointDeficit a A i j = 0 := by
  simp only [endpointDeficit, h, sub_self, zero_div]

/-- The cut structure of an asymmetric maximizer, stated through one real sign vector `s`.
Looped vertices are those with diagonal entry `a`; unlooped vertices form an independent set. -/
structure SignClasses {n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Prop where
  ends : ∀ i j, A i j = a ∨ A i j = 1
  looped_ne : ∀ i, A i i = a → s i ≠ 0
  same : ∀ i j, A i i = a → A j j = a → 0 < s i * s j → A i j = a
  opposite : ∀ i j, A i i = a → A j j = a → s i * s j < 0 → A i j = 1
  unlooped : ∀ i j, A i i = 1 → A j j = 1 → A i j = 1

/-- Step 1: the cut witness of an asymmetric maximizer gives its two looped sign classes. -/
lemma maximizer_sign_classes {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hbox : EntriesInInterval a A)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    ∃ p : ExtremePair A hA, SignClasses a A p.y ∧
      (∀ i, A i i = a ↔ rayleighCoefficient p.x p.y i i < 0) := by
  obtain ⟨p, _, hne, _, hunl, hloop⟩ := asymmetric_maximizer_structure hn a ha A hA hbox hmax
  have hsigns := maximizer_endpoint_signs a ha.2 A hA hbox hmax p
  have hiff (i : Fin n) : A i i = a ↔ rayleighCoefficient p.x p.y i i < 0 := by
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (hne i) with h | h
      · exact h
      · have h1 := (hsigns i i).2 h
        linarith [ha.2]
    · exact (hsigns i i).1
  have hdiag1 (i : Fin n) (hi : A i i = 1) : 0 < rayleighCoefficient p.x p.y i i := by
    rcases lt_or_gt_of_ne (hne i) with h | h
    · have h1 := (hsigns i i).1 h
      linarith [ha.2]
    · exact h
  refine ⟨p, ⟨maximizer_entries_endpoints hn a ⟨ha.1.le, ha.2⟩ A hA hbox hmax, ?_, ?_, ?_, ?_⟩,
    hiff⟩
  · intro i hi hy
    have h := (hiff i).mp hi
    simp only [rayleighCoefficient, hy, mul_zero, sub_zero] at h
    nlinarith [mul_self_nonneg (p.x i)]
  · intro i j hi hj hs
    exact ((hloop i j ((hiff i).mp hi) ((hiff j).mp hj)).1 hs)
  · intro i j hi hj hs
    exact ((hloop i j ((hiff i).mp hi) ((hiff j).mp hj)).2 hs)
  · intro i j hi hj
    exact hunl i j (hdiag1 i hi) (hdiag1 j hj)

def four_embedding {n : ℕ} (u v w f : Fin n) (huv : u ≠ v) (huw : u ≠ w) (huf : u ≠ f)
    (hvw : v ≠ w) (hvf : v ≠ f) (hwf : w ≠ f) : Fin 4 ↪ Fin n where
  toFun := ![u, v, w, f]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

def three_embedding {n : ℕ} (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Fin 3 ↪ Fin n where
  toFun := ![u, v, w]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- Step 2 for an endpoint matrix: the four-vertex mixed array is excluded by the rounding cap.
Here `u,v` lie in one looped clique, `w` in the other, and `f` is unlooped and meets `u` only. -/
lemma endpoint_mixed_incidence_impossible {N : ℕ} (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (hends : ∀ i j, A i j = a ∨ A i j = 1)
    (hcap : (4 * (N : ℝ) ^ 2 / (3 + a) - spread A hA ^ 2) / (1 - a) ≤ (3 + a) / 4)
    (u v w f : Fin N) (huu : A u u = a) (hvv : A v v = a) (huv : A u v = a)
    (hww : A w w = a) (huw : A u w = 1) (hvw : A v w = 1) (hff : A f f = 1)
    (hfu : A f u = a) (hfv : A f v = 1) : False := by
  have ha1 : a < 1 := by linarith
  have hne : a ≠ 1 := ha1.ne
  have hsym := hermitian_entry_symm hA
  have d1 : u ≠ v := by rintro rfl; exact hne (hfu.symm.trans hfv)
  have d2 : u ≠ w := by rintro rfl; exact hne (huu.symm.trans huw)
  have d3 : u ≠ f := by rintro rfl; exact hne (huu.symm.trans hff)
  have d4 : v ≠ w := by rintro rfl; exact hne (hvv.symm.trans hvw)
  have d5 : v ≠ f := by rintro rfl; exact hne (hvv.symm.trans hff)
  have d6 : w ≠ f := by rintro rfl; exact hne (hww.symm.trans hff)
  let e := four_embedding u v w f d1 d2 d3 d4 d5 d6
  have hN : 4 ≤ N := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
  set H := endpointDeficit a A with hHdef
  have hH : H.IsHermitian := endpointDeficit_isHermitian a A hA
  have hbinary := endpointDeficit_binary a ha1 A hends
  have lo {i j : Fin (m + 4)} (h : A i j = a) : H i j = 1 := endpointDeficit_of_low ha1 h
  have hi {i j : Fin (m + 4)} (h : A i j = 1) : H i j = 0 := endpointDeficit_of_high h
  obtain ⟨z, hz, hzfw⟩ : ∃ z : ℝ, (z = 0 ∨ z = 1) ∧ H f w = z ∧ H w f = z := by
    rcases hends f w with h | h
    · exact ⟨1, Or.inr rfl, lo h, lo ((hsym f w).trans h)⟩
    · exact ⟨0, Or.inl rfl, hi h, hi ((hsym f w).trans h)⟩
  have hsub : H.submatrix e e = mixedArray z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, four_embedding, mixedArray, lo huu, lo hvv, lo huv, lo ((hsym u v).trans huv),
        lo hww, hi huw, hi ((hsym u w).trans huw), hi hvw, hi ((hsym v w).trans hvw), hi hff,
        lo hfu, lo ((hsym f u).trans hfu), hi hfv, hi ((hsym f v).trans hfv), hzfw.1, hzfw.2]
  have hBA : binaryComplement (1 + a - 1) H = A := by
    rw [show (1 : ℝ) + a - 1 = a by ring]
    exact binaryComplement_endpointDeficit a ha1 A
  apply mixed_incidence_impossible H hH hbinary e z hz hsub (1 + a) ⟨by linarith, by linarith⟩
  rw [spread_congr hBA _ hA, show (2 : ℝ) + (1 + a) = 3 + a by ring,
    show (2 : ℝ) - (1 + a) = 1 - a by ring]
  exact hcap

/-- The rounding cap of a maximizer in the form used by the negative exclusions. -/
lemma maximizer_cap {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 ≤ a ∧ a < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA) :
    (4 * (n : ℝ) ^ 2 / (3 + a) - spread A hA ^ 2) / (1 - a) ≤ (3 + a) / 4 := by
  have h := maximizer_rounding_allowance hn a ha A hA hmax
  exact h.1.trans h.2

/-- Step 2 for a maximizer: with both looped classes present, every unlooped vertex has the
same incidence to all members of one looped class. -/
lemma maximizer_uniform_incidence {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : -1 < a ∧ a ≤ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hmax : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      EntriesInInterval a B → spread B hB ≤ spread A hA)
    (s : Fin n → ℝ) (hS : SignClasses a A s)
    (u v w f : Fin n) (hu : A u u = a) (hv : A v v = a) (huv : 0 < s u * s v)
    (hw : A w w = a) (huw : s u * s w < 0) (hf : A f f = 1) : A f u = A f v := by
  have hcap := maximizer_cap hn a ⟨ha.1.le, by linarith⟩ A hA hmax
  have hvw : s v * s w < 0 := by
    have hprod : 0 < s u * s u := mul_self_pos.mpr (hS.looped_ne u hu)
    by_contra h
    have h' : 0 ≤ s v * s w := le_of_not_gt h
    have := mul_nonneg huv.le h'
    nlinarith
  have hvu : 0 < s v * s u := by linarith [mul_comm (s u) (s v)]
  have e1 := hS.same u v hu hv huv
  have e1' := hS.same v u hv hu hvu
  have e2 := hS.opposite u w hu hw huw
  have e3 := hS.opposite v w hv hw hvw
  rcases hS.ends f u with hfu | hfu <;> rcases hS.ends f v with hfv | hfv
  · rw [hfu, hfv]
  · exact (endpoint_mixed_incidence_impossible a ha A hA hS.ends hcap u v w f hu hv e1 hw e2 e3
      hf hfu hfv).elim
  · exact (endpoint_mixed_incidence_impossible a ha A hA hS.ends hcap v u w f hv hu e1' hw e3 e2
      hf hfv hfu).elim
  · rw [hfu, hfv]

/-- Step 4 for an endpoint matrix: two unlooped vertices distinguished by a looped vertex give
the actual shifted differing-row compression of `J/beta-H`, with `beta=1-a`. -/
lemma endpoint_differing_compression {m : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (hA : A.IsHermitian)
    (f g l : Fin (m + 3)) (hff : A f f = 1) (hgg : A g g = 1) (hfg : A f g = 1)
    (hll : A l l = a) (hfl : A f l = 1) (hgl : A g l = a) :
    ∃ e : Fin 3 ↪ Fin (m + 3),
      (-rankOneComplement (endpointDeficit a A) (1 - a)).submatrix e e =
        shiftedDiffering (1 - a) := by
  have hne : a ≠ 1 := ha.ne
  have hsym := hermitian_entry_symm hA
  have d1 : f ≠ g := by rintro rfl; exact hne (hgl.symm.trans hfl)
  have d2 : f ≠ l := by rintro rfl; exact hne (hll.symm.trans hff)
  have d3 : g ≠ l := by rintro rfl; exact hne (hll.symm.trans hgg)
  refine ⟨three_embedding f g l d1 d2 d3, ?_⟩
  have hb : (1 - a) ≠ 0 := by intro h; apply hne; linarith
  have lo {i j : Fin (m + 3)} (h : A i j = a) : endpointDeficit a A i j = 1 :=
    endpointDeficit_of_low ha h
  have hi {i j : Fin (m + 3)} (h : A i j = 1) : endpointDeficit a A i j = 0 :=
    endpointDeficit_of_high h
  have hS3 : ∀ i j : Fin 3, differingRows i j =
      1 - 2 * endpointDeficit a A (three_embedding f g l d1 d2 d3 i)
        (three_embedding f g l d1 d2 d3 j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [three_embedding, differingRows, hi hff, hi hgg, hi hfg, hi ((hsym f g).trans hfg),
        lo hll, hi hfl, hi ((hsym f l).trans hfl), lo hgl, lo ((hsym g l).trans hgl)]
  ext i j
  simp only [rankOneComplement, shiftedDiffering, Matrix.submatrix_apply, Matrix.neg_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [hS3 i j]
  field_simp
  ring

/-- Step 4 for a maximizer: differing unlooped rows give the shifted differing-row compression. -/
lemma maximizer_differing_compression {m : ℕ} (a : ℝ) (ha : a < 1)
    (A : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ) (hA : A.IsHermitian) (s : Fin (m + 3) → ℝ)
    (hS : SignClasses a A s) (f g l : Fin (m + 3)) (hf : A f f = 1) (hg : A g g = 1)
    (hl : A l l = a) (hdiff : A f l ≠ A g l) :
    ∃ e : Fin 3 ↪ Fin (m + 3),
      (-rankOneComplement (endpointDeficit a A) (1 - a)).submatrix e e =
        shiftedDiffering (1 - a) := by
  rcases hS.ends f l with hfl | hfl <;> rcases hS.ends g l with hgl | hgl
  · exact (hdiff (hfl.trans hgl.symm)).elim
  · exact endpoint_differing_compression a ha A hA g f l hg hf (hS.unlooped g f hg hf) hl hgl hfl
  · exact endpoint_differing_compression a ha A hA f g l hf hg (hS.unlooped f g hf hg) hl hfl hgl
  · exact (hdiff (hfl.trans hgl.symm)).elim

end NLA.SP08.Proof

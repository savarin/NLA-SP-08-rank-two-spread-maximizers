/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RunResolvents
public import Proof.WordReduction
public import Proof.ThresholdWords

/-! The kernel of a word (§7.1): runs collapsed to single vertices, the head being the last run
added. A feasible word's resolvent has a solution whose value is the word's `wordValue`. -/

@[expose] public section

namespace NLA.SP08.Proof

/-- The kernel of a run list, head last added: a universal run is a looped vertex joined to all
earlier runs, an isolated run a vertex with no edges to earlier runs. -/
noncomputable def runKernel : (L : List (RunKind × ℝ)) → Matrix (Fin L.length) (Fin L.length) ℝ
  | [] => 0
  | (k, _) :: rest => extendKernel (runKernel rest) (if k = .universal then 1 else 0)

/-- The run masses, head last added. -/
noncomputable def runMass : (L : List (RunKind × ℝ)) → Fin L.length → ℝ
  | [] => fun _ => 0
  | (_, t) :: rest => extendMass (runMass rest) t

/-- **The resolvent of a word** (§7.1): if the word (in order of addition) is feasible at `z`,
its kernel's resolvent equation `g - z K g = 1` has a solution with
`1 + z ⟨m, g⟩ = wordValue`. -/
theorem run_resolvent_value (z : ℝ) :
    ∀ L : List (RunKind × ℝ), WordFeasible L.reverse z 1 →
      ∃ g : Fin L.length → ℝ, (∀ i, g i - z * kernelAction (runMass L) (runKernel L) g i = 1) ∧
        1 + z * weightedPair (runMass L) 1 g = wordValue L.reverse z 1 := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨fun _ => 0, fun i => i.elim0, ?_⟩
      simp [weightedPair, wordValue]
  | cons r rest ih =>
      rcases r with ⟨k, t⟩
      intro hf
      rw [List.reverse_cons, wordFeasible_append] at hf
      obtain ⟨g, heq, hval⟩ := ih hf.1
      rw [List.reverse_cons, wordValue_append, ← hval]
      cases k with
      | isolate =>
          obtain ⟨heq', hval'⟩ := isolated_run_resolvent (runMass rest) (runKernel rest) t z g heq
          refine ⟨Fin.cons (1 : ℝ) g, ?_, ?_⟩
          · intro i
            have := heq' i
            simpa [runKernel, runMass] using this
          · simpa [runKernel, runMass, wordValue] using hval'
      | universal =>
          have hfeas := hf.2.1
          rw [← hval] at hfeas
          have hden : 1 - z * t * (1 + z * weightedPair (runMass rest) 1 g) ≠ 0 :=
            (hfeas.resolve_left (by decide)).ne'
          obtain ⟨heq', hval'⟩ :=
            universal_run_resolvent (runMass rest) (runKernel rest) t z g heq hden
          refine ⟨Fin.cons (runValue .universal t z (1 + z * weightedPair (runMass rest) 1 g))
            ((1 + z * t * runValue .universal t z (1 + z * weightedPair (runMass rest) 1 g)) • g),
            ?_, ?_⟩
          · intro i
            have := heq' i
            simpa [runKernel, runMass] using this
          · simpa [runKernel, runMass, wordValue] using hval'

lemma kernelAction_sub_smul {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (f g : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    kernelAction w D (fun j => f j - c * g j) i =
      kernelAction w D f i - c * kernelAction w D g i := by
  simp only [kernelAction, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma weightedPair_smul {n : ℕ} (w g : Fin n → ℝ) (c : ℝ) :
    weightedPair w 1 (fun j => c * g j) = c * weightedPair w 1 g := by
  simp only [weightedPair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Uniqueness** (§7.1): on a feasible word's kernel, `d - z K d = 0` forces `d = 0`. -/
theorem run_resolvent_unique (z : ℝ) :
    ∀ L : List (RunKind × ℝ), WordFeasible L.reverse z 1 → ∀ d : Fin L.length → ℝ,
      (∀ i, d i - z * kernelAction (runMass L) (runKernel L) d i = 0) → d = 0 := by
  intro L
  induction L with
  | nil => intro _ d _; funext i; exact i.elim0
  | cons r rest ih =>
      rcases r with ⟨k, t⟩
      intro hf d hd
      rw [List.reverse_cons, wordFeasible_append] at hf
      have h0 := hd 0
      have hs : ∀ i : Fin rest.length, d i.succ - z * kernelAction (runMass ((k, t) :: rest))
          (runKernel ((k, t) :: rest)) d i.succ = 0 := fun i => hd i.succ
      change d 0 - z * kernelAction (extendMass (runMass rest) t)
        (extendKernel (runKernel rest) (if k = .universal then 1 else 0)) d 0 = 0 at h0
      change ∀ i : Fin rest.length, d i.succ - z * kernelAction (extendMass (runMass rest) t)
        (extendKernel (runKernel rest) (if k = .universal then 1 else 0)) d i.succ = 0 at hs
      simp only [kernelAction_extend_zero] at h0
      simp only [kernelAction_extend_succ] at hs
      suffices hzero : d 0 = 0 ∧ (fun j : Fin rest.length => d j.succ) = 0 by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hzero.1
        · exact congrFun hzero.2 j
      cases k with
      | isolate =>
          simp only [reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, sub_zero, zero_add] at h0 hs
          exact ⟨h0, ih hf.1 _ hs⟩
      | universal =>
          simp only [↓reduceIte, one_mul] at h0 hs
          obtain ⟨g, heq, hval⟩ := run_resolvent_value z rest hf.1
          have he : (fun j : Fin rest.length => d j.succ - z * t * d 0 * g j) = 0 := by
            apply ih hf.1
            intro i
            rw [kernelAction_sub_smul]
            linear_combination hs i - z * t * d 0 * heq i
          have hd' : ∀ j : Fin rest.length, d j.succ = z * t * d 0 * g j := fun j => by
            have := congrFun he j
            simp only [Pi.zero_apply] at this
            linarith
          have hpair : weightedPair (runMass rest) 1 (fun j => d j.succ) =
              z * t * d 0 * weightedPair (runMass rest) 1 g := by
            rw [← weightedPair_smul]
            congr 1
            funext j
            exact hd' j
          have hfeas := hf.2.1
          rw [← hval] at hfeas
          have hden : 0 < 1 - z * t * (1 + z * weightedPair (runMass rest) 1 g) :=
            hfeas.resolve_left (by decide)
          rw [hpair] at h0
          have hd0 : d 0 * (1 - z * t * (1 + z * weightedPair (runMass rest) 1 g)) = 0 := by
            linear_combination h0
          have hd00 : d 0 = 0 := (mul_eq_zero.mp hd0).resolve_right hden.ne'
          refine ⟨hd00, ?_⟩
          funext j
          rw [hd' j, hd00]
          simp

lemma runMass_nonneg : ∀ (L : List (RunKind × ℝ)), (∀ r ∈ L, 0 ≤ r.2) → ∀ i, 0 ≤ runMass L i
  | [], _, i => i.elim0
  | (k, t) :: rest, h, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [runMass, extendMass] using h (k, t) (by simp)
      · simpa [runMass, extendMass] using runMass_nonneg rest (fun r hr => h r (by simp [hr])) j

lemma kernelAction_sub_fun {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (f g : Fin n → ℝ) (i : Fin n) :
    kernelAction w D (fun j => f j - g j) i = kernelAction w D f i - kernelAction w D g i := by
  simp only [kernelAction, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma kernelAction_div {n : ℕ} (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    kernelAction w D (fun j => f j / s) i = kernelAction w D f i / s := by
  simp only [kernelAction, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Feasibility from a positive solution** (§7.1): if, at `z > 0`, a word's kernel has a
positive solution of `g - z K g = 1`, the word is feasible at `z`. -/
theorem run_feasible_of_pos_solution (z : ℝ) (hz : 0 < z) :
    ∀ L : List (RunKind × ℝ), (∀ r ∈ L, 0 ≤ r.2) → ∀ g : Fin L.length → ℝ, (∀ i, 0 < g i) →
      (∀ i, g i - z * kernelAction (runMass L) (runKernel L) g i = 1) →
        WordFeasible L.reverse z 1 := by
  intro L
  induction L with
  | nil => intro _ _ _ _; trivial
  | cons r rest ih =>
      rcases r with ⟨k, t⟩
      intro hnn g hg heq
      have hnn' : ∀ r ∈ rest, 0 ≤ r.2 := fun r hr => hnn r (by simp [hr])
      have ht : 0 ≤ t := hnn (k, t) (by simp)
      have h0 := heq 0
      have hs : ∀ i : Fin rest.length, g i.succ - z * kernelAction (runMass ((k, t) :: rest))
          (runKernel ((k, t) :: rest)) g i.succ = 1 := fun i => heq i.succ
      change g 0 - z * kernelAction (extendMass (runMass rest) t)
        (extendKernel (runKernel rest) (if k = .universal then 1 else 0)) g 0 = 1 at h0
      change ∀ i : Fin rest.length, g i.succ - z * kernelAction (extendMass (runMass rest) t)
        (extendKernel (runKernel rest) (if k = .universal then 1 else 0)) g i.succ = 1 at hs
      simp only [kernelAction_extend_zero] at h0
      simp only [kernelAction_extend_succ] at hs
      rw [List.reverse_cons, wordFeasible_append]
      cases k with
      | isolate =>
          simp only [reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, sub_zero, zero_add] at h0 hs
          exact ⟨ih hnn' _ (fun i => hg i.succ) hs, Or.inl rfl, trivial⟩
      | universal =>
          simp only [↓reduceIte, one_mul] at h0 hs
          have hspos : 0 < 1 + z * t * g 0 := by have := hg 0; positivity
          set s := 1 + z * t * g 0 with hs_def
          have hs0 : s ≠ 0 := hspos.ne'
          have hg' : ∀ i : Fin rest.length, g i.succ / s -
              z * kernelAction (runMass rest) (runKernel rest) (fun j => g j.succ / s) i = 1 := by
            intro i
            rw [kernelAction_div]
            field_simp
            linarith [hs i]
          have hfr := ih hnn' _ (fun i => div_pos (hg i.succ) hspos) hg'
          obtain ⟨h, hheq, hval⟩ := run_resolvent_value z rest hfr
          have hd := run_resolvent_unique z rest hfr (fun j => g j.succ / s - h j) (by
            intro i
            rw [kernelAction_sub_fun]
            linear_combination hg' i - hheq i)
          have hgh : ∀ j, g j.succ / s = h j := fun j => by
            have := congrFun hd j
            simp only [Pi.zero_apply] at this
            linarith
          have hpair : weightedPair (runMass rest) 1 (fun j => g j.succ) =
              s * weightedPair (runMass rest) 1 h := by
            rw [← weightedPair_smul]
            congr 1
            funext j
            rw [← hgh j]
            field_simp
          have hP : 0 ≤ weightedPair (runMass rest) 1 h := by
            apply Finset.sum_nonneg
            intro j _
            have := runMass_nonneg rest hnn' j
            have : 0 < h j := by rw [← hgh j]; exact div_pos (hg j.succ) hspos
            simp only [Pi.one_apply, mul_one]
            positivity
          refine ⟨hfr, Or.inr ?_, trivial⟩
          rw [← hval]
          rw [hpair] at h0
          have hkey : g 0 * (1 - z * t * (1 + z * weightedPair (runMass rest) 1 h)) =
              1 + z * weightedPair (runMass rest) 1 h := by
            rw [hs_def] at h0
            linear_combination h0
          have hzP := mul_nonneg hz.le hP
          by_contra hc
          push Not at hc
          nlinarith [mul_le_mul_of_nonneg_left hc (hg 0).le]

/-- The run list of a vertex word (head last added): one run of mass `m` per vertex. -/
def wordRuns {n : ℕ} (m : ℝ) : List (Fin n × RunKind) → List (RunKind × ℝ)
  | [] => []
  | (_, k) :: rest => (k, m) :: wordRuns m rest

/-- The vertex behind each run of `wordRuns`. -/
def wordVertex {n : ℕ} (m : ℝ) : (word : List (Fin n × RunKind)) →
    Fin (wordRuns m word).length → Fin n
  | [] => fun i => i.elim0
  | (v, _) :: rest => Fin.cons v (wordVertex m rest)

@[simp] lemma wordVertex_cons_zero {n : ℕ} (m : ℝ) (v : Fin n) (k : RunKind)
    (rest : List (Fin n × RunKind)) :
    wordVertex m ((v, k) :: rest) (0 : Fin ((wordRuns m rest).length + 1)) = v := rfl

@[simp] lemma wordVertex_cons_succ {n : ℕ} (m : ℝ) (v : Fin n) (k : RunKind)
    (rest : List (Fin n × RunKind)) (j : Fin (wordRuns m rest).length) :
    wordVertex m ((v, k) :: rest) j.succ = wordVertex m rest j := rfl

lemma wordVertex_mem {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind))
    (a : Fin (wordRuns m word).length), wordVertex m word a ∈ word.map Prod.fst
  | [], a => a.elim0
  | (v, k) :: rest, a => by
      refine Fin.cases ?_ (fun j => ?_) a
      · rw [wordVertex_cons_zero]
        simp
      · rw [wordVertex_cons_succ]
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr (wordVertex_mem m rest j)

open Classical in
/-- **Reindexing** (§7.1): the run kernel of a vertex word is its edge indicator. -/
theorem wordRuns_kernel {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind)),
    (word.map Prod.fst).Nodup → ∀ a b, runKernel (wordRuns m word) a b =
      if wordEdge word (wordVertex m word a) (wordVertex m word b) then 1 else 0
  | [], _, a, _ => a.elim0
  | (v, k) :: rest, hnd, a, b => by
      have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hv : v ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hne : ∀ j, wordVertex m rest j ≠ v := fun j h => hv (h ▸ wordVertex_mem m rest j)
      have ih := wordRuns_kernel m rest hnd'
      change extendKernel (runKernel (wordRuns m rest)) (if k = .universal then 1 else 0) a b = _
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
        cases k <;> simp [extendKernel, wordEdge, hne, ih]

lemma runMass_wordRuns {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind))
    (a : Fin (wordRuns m word).length), runMass (wordRuns m word) a = m
  | [], a => a.elim0
  | (v, k) :: rest, a => by
      refine Fin.cases ?_ (fun j => ?_) a
      · rfl
      · exact runMass_wordRuns m rest j

lemma wordVertex_injective {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind)),
    (word.map Prod.fst).Nodup → ∀ a b, wordVertex m word a = wordVertex m word b → a = b
  | [], _, a, _ => a.elim0
  | (v, k) :: rest, hnd, a, b => by
      have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hv : v ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hne : ∀ j, wordVertex m rest j ≠ v := fun j h => hv (h ▸ wordVertex_mem m rest j)
      refine Fin.cases ?_ (fun i => ?_) a
      · refine Fin.cases ?_ (fun j => ?_) b
        · intro _; rfl
        · intro hab
          rw [wordVertex_cons_zero, wordVertex_cons_succ] at hab
          exact absurd hab.symm (hne j)
      · refine Fin.cases ?_ (fun j => ?_) b
        · intro hab
          rw [wordVertex_cons_zero, wordVertex_cons_succ] at hab
          exact absurd hab (hne i)
        · intro hab
          rw [wordVertex_cons_succ, wordVertex_cons_succ] at hab
          rw [wordVertex_injective m rest hnd' i j hab]

lemma wordVertex_surj {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind)) (i : Fin n),
    i ∈ word.map Prod.fst → ∃ a, wordVertex m word a = i
  | [], i, h => by simp at h
  | (v, k) :: rest, i, h => by
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨(0 : Fin ((wordRuns m rest).length + 1)),
          by rw [wordVertex_cons_zero]; exact h.symm⟩
      · obtain ⟨j, hj⟩ := wordVertex_surj m rest i h
        exact ⟨j.succ, by rw [wordVertex_cons_succ]; exact hj⟩

lemma wordVertex_image {n : ℕ} (m : ℝ) (word : List (Fin n × RunKind)) (S : Finset (Fin n))
    (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S) :
    Finset.univ.image (wordVertex m word) = S := by
  classical
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact (hS _).mp (wordVertex_mem m word b)
  · intro hi
    exact wordVertex_surj m word i ((hS i).mpr hi)

/-- **The sum transfer** (§7.1): a kernel vanishing off a word's vertex set `S` and equal to the
word's edge indicator on `S` acts on `f` as the word's run kernel acts on `f ∘ wordVertex`. -/
theorem kernelAction_wordRuns {n : ℕ} (m : ℝ) (word : List (Fin n × RunKind))
    (S : Finset (Fin n)) (hnd : (word.map Prod.fst).Nodup)
    (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S)
    (D : Matrix (Fin n) (Fin n) ℝ) (hoff : ∀ i j, j ∉ S → D i j = 0)
    (hon : ∀ i ∈ S, ∀ j ∈ S, (D i j = 1 ↔ wordEdge word i j) ∧ (D i j = 0 ∨ D i j = 1))
    (f : Fin n → ℝ) (a : Fin (wordRuns m word).length) :
    kernelAction (fun _ => m) D f (wordVertex m word a) =
      kernelAction (runMass (wordRuns m word)) (runKernel (wordRuns m word))
        (fun b => f (wordVertex m word b)) a := by
  classical
  have hinj := wordVertex_injective m word hnd
  unfold kernelAction
  have hsub : ∑ j ∈ S, m * (D (wordVertex m word a) j * f j) =
      ∑ j, m * (D (wordVertex m word a) j * f j) :=
    Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hoff _ j hj]; ring)
  rw [← hsub, ← wordVertex_image m word S hS,
    Finset.sum_image (by intro x _ y _ h; exact hinj x y h)]
  apply Finset.sum_congr rfl
  intro b _
  rw [runMass_wordRuns, wordRuns_kernel m word hnd]
  have hva := (hS _).mp (wordVertex_mem m word a)
  have hvb := (hS _).mp (wordVertex_mem m word b)
  obtain ⟨hiff, h01⟩ := hon _ hva _ hvb
  split_ifs with he
  · rw [hiff.mpr he]
  · rcases h01 with h0 | h1
    · rw [h0]
    · exact absurd (hiff.mp h1) he

/-- The mass pairing over `S` is the run pairing. -/
theorem weightedPair_wordRuns {n : ℕ} (m : ℝ) (word : List (Fin n × RunKind))
    (S : Finset (Fin n)) (hnd : (word.map Prod.fst).Nodup)
    (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S) (f : Fin n → ℝ) :
    ∑ i ∈ S, m * f i =
      weightedPair (runMass (wordRuns m word)) 1 (fun b => f (wordVertex m word b)) := by
  classical
  have hinj := wordVertex_injective m word hnd
  rw [← wordVertex_image m word S hS, Finset.sum_image (by intro x _ y _ h; exact hinj x y h)]
  unfold weightedPair
  apply Finset.sum_congr rfl
  intro b _
  rw [runMass_wordRuns]
  simp

lemma wordRuns_snd {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind)),
    ∀ r ∈ wordRuns m word, r.2 = m
  | [], r, h => by simp [wordRuns] at h
  | (v, k) :: rest, r, h => by
      change r ∈ (k, m) :: wordRuns m rest at h
      rcases List.mem_cons.mp h with h | h
      · rw [h]
      · exact wordRuns_snd m rest r h

lemma wordRuns_mass {n : ℕ} (m : ℝ) : ∀ (word : List (Fin n × RunKind)),
    wordMass (wordRuns m word) = word.length * m
  | [] => by simp [wordRuns, wordMass]
  | (v, k) :: rest => by
      change wordMass ((k, m) :: wordRuns m rest) = _
      rw [wordMass_cons, wordRuns_mass m rest]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

lemma wordMass_reverse (L : List (RunKind × ℝ)) : wordMass L.reverse = wordMass L := by
  simp [wordMass, List.map_reverse, List.sum_reverse]

/-- The runs of a vertex word carry the mass of its vertex set. -/
theorem wordRuns_mass_eq {n : ℕ} (m : ℝ) (word : List (Fin n × RunKind)) (S : Finset (Fin n))
    (hnd : (word.map Prod.fst).Nodup) (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S) :
    wordMass (wordRuns m word).reverse = ∑ _i ∈ S, m := by
  classical
  rw [wordMass_reverse, wordRuns_mass, Finset.sum_const, nsmul_eq_mul]
  have hSeq : S = (word.map Prod.fst).toFinset := by
    ext i
    rw [List.mem_toFinset]
    exact (hS i).symm
  rw [hSeq, List.toFinset_card_of_nodup hnd, List.length_map]

/-- **The value of a vertex word** (§7.1): if a kernel that is the word's edge indicator on `S`
(and zero off it) has, on `S`, a solution of `f - z D f = 1`, and the word is feasible at `z`, then
the word's value at `z` is `1 + z ∑_S m f`. -/
theorem wordRuns_value {n : ℕ} (m z : ℝ) (word : List (Fin n × RunKind)) (S : Finset (Fin n))
    (hnd : (word.map Prod.fst).Nodup) (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S)
    (D : Matrix (Fin n) (Fin n) ℝ) (hoff : ∀ i j, j ∉ S → D i j = 0)
    (hon : ∀ i ∈ S, ∀ j ∈ S, (D i j = 1 ↔ wordEdge word i j) ∧ (D i j = 0 ∨ D i j = 1))
    (f : Fin n → ℝ) (heq : ∀ i ∈ S, f i - z * kernelAction (fun _ => m) D f i = 1)
    (hf : WordFeasible (wordRuns m word).reverse z 1) :
    wordValue (wordRuns m word).reverse z 1 = 1 + z * ∑ i ∈ S, m * f i := by
  have hrun : ∀ b, (fun b => f (wordVertex m word b)) b - z * kernelAction
      (runMass (wordRuns m word)) (runKernel (wordRuns m word))
        (fun b => f (wordVertex m word b)) b = 1 := by
    intro b
    rw [← kernelAction_wordRuns m word S hnd hS D hoff hon]
    exact heq _ ((hS _).mp (wordVertex_mem m word b))
  obtain ⟨h, hheq, hval⟩ := run_resolvent_value z (wordRuns m word) hf
  have hd := run_resolvent_unique z (wordRuns m word) hf
    (fun b => f (wordVertex m word b) - h b) (by
      intro b
      rw [kernelAction_sub_fun]
      linear_combination hrun b - hheq b)
  have hfh : (fun b => f (wordVertex m word b)) = h := by
    funext b
    have := congrFun hd b
    simp only [Pi.zero_apply] at this
    linarith
  rw [← hval, ← hfh, weightedPair_wordRuns m word S hnd hS f]

/-- **Feasibility of a vertex word** (§7.1): a positive solution on `S` at `z > 0` makes the
word feasible at `z`. -/
theorem wordRuns_feasible {n : ℕ} (m z : ℝ) (hz : 0 < z) (hm : 0 ≤ m)
    (word : List (Fin n × RunKind)) (S : Finset (Fin n))
    (hnd : (word.map Prod.fst).Nodup) (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S)
    (D : Matrix (Fin n) (Fin n) ℝ) (hoff : ∀ i j, j ∉ S → D i j = 0)
    (hon : ∀ i ∈ S, ∀ j ∈ S, (D i j = 1 ↔ wordEdge word i j) ∧ (D i j = 0 ∨ D i j = 1))
    (f : Fin n → ℝ) (hpos : ∀ i ∈ S, 0 < f i)
    (heq : ∀ i ∈ S, f i - z * kernelAction (fun _ => m) D f i = 1) :
    WordFeasible (wordRuns m word).reverse z 1 := by
  apply run_feasible_of_pos_solution z hz (wordRuns m word)
    (fun r hr => (wordRuns_snd m word r hr).symm ▸ hm) (fun b => f (wordVertex m word b))
    (fun b => hpos _ ((hS _).mp (wordVertex_mem m word b)))
  intro b
  rw [← kernelAction_wordRuns m word S hnd hS D hoff hon]
  exact heq _ ((hS _).mp (wordVertex_mem m word b))

/-- §8.1: a vertex word splits into its trailing isolates (the head part, added last) and an
active part whose head, if any, is universal. -/
lemma word_split_isolates {n : ℕ} : ∀ word : List (Fin n × RunKind),
    ∃ isos rest : List (Fin n × RunKind),
      word = isos ++ rest ∧ (∀ e ∈ isos, e.2 = .isolate) ∧ ∀ e ∈ rest.head?, e.2 = .universal
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | (v, k) :: tl => by
      cases k with
      | universal => exact ⟨[], (v, .universal) :: tl, rfl, by simp, by simp⟩
      | isolate =>
          obtain ⟨isos, rest, he, hi, hh⟩ := word_split_isolates tl
          refine ⟨(v, .isolate) :: isos, rest, by rw [he]; rfl, ?_, hh⟩
          intro e he'
          rcases List.mem_cons.mp he' with h | h
          · rw [h]
          · exact hi e h

/-- §8.1: trailing isolates carry no edges, and between active vertices the edges are the active
part's. -/
lemma wordEdge_append_isolates {n : ℕ} : ∀ (isos rest : List (Fin n × RunKind)),
    (∀ e ∈ isos, e.2 = .isolate) → ∀ i j, (wordEdge (isos ++ rest) i j ↔
      (i ∉ isos.map Prod.fst ∧ j ∉ isos.map Prod.fst ∧ wordEdge rest i j))
  | [], rest, _, i, j => by simp
  | (v, k) :: tl, rest, h, i, j => by
      have hk : k = .isolate := h (v, k) (by simp)
      subst hk
      have ih := wordEdge_append_isolates tl rest (fun e he => h e (by simp [he])) i j
      simp only [List.cons_append, wordEdge, List.map_cons, List.mem_cons]
      by_cases hiv : i = v <;> by_cases hjv : j = v <;> simp [hiv, hjv, ih]

/-- §8.1: the hypotheses of `kernelAction_wordRuns` pass from a word to its active part, and the
rows of trailing isolates vanish. -/
theorem active_part_restrict {n : ℕ} (isos rest : List (Fin n × RunKind))
    (hiso : ∀ e ∈ isos, e.2 = .isolate) (S : Finset (Fin n))
    (hnd : ((isos ++ rest).map Prod.fst).Nodup)
    (hS : ∀ i, i ∈ (isos ++ rest).map Prod.fst ↔ i ∈ S)
    (D : Matrix (Fin n) (Fin n) ℝ) (hoff : ∀ i j, j ∉ S → D i j = 0)
    (hrow : ∀ i j, i ∉ S → D i j = 0)
    (hon : ∀ i ∈ S, ∀ j ∈ S,
      (D i j = 1 ↔ wordEdge (isos ++ rest) i j) ∧ (D i j = 0 ∨ D i j = 1)) :
    let S' := S.filter (fun i => i ∈ rest.map Prod.fst)
    (rest.map Prod.fst).Nodup ∧ (∀ i, i ∈ rest.map Prod.fst ↔ i ∈ S') ∧
      (∀ i j, j ∉ S' → D i j = 0) ∧
      (∀ i ∈ S', ∀ j ∈ S', (D i j = 1 ↔ wordEdge rest i j) ∧ (D i j = 0 ∨ D i j = 1)) ∧
      ∀ i j, i ∉ S' → D i j = 0 := by
  intro S'
  rw [List.map_append] at hnd hS
  have hnd2 : (rest.map Prod.fst).Nodup := hnd.of_append_right
  have hdisj : ∀ i, i ∈ isos.map Prod.fst → i ∉ rest.map Prod.fst := by
    intro i h1 h2
    exact List.disjoint_left.mp (List.disjoint_of_nodup_append hnd) h1 h2
  have hmemS' : ∀ i, i ∈ S' ↔ i ∈ rest.map Prod.fst := by
    intro i
    simp only [S', Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(hS i).mp (List.mem_append_right _ h), h⟩
  have hsplit : ∀ i ∈ S, i ∉ S' → i ∈ isos.map Prod.fst := by
    intro i hi hi'
    rcases List.mem_append.mp ((hS i).mpr hi) with h | h
    · exact h
    · exact absurd ((hmemS' i).mpr h) hi'
  have hzero : ∀ i j, (i ∈ isos.map Prod.fst ∨ j ∈ isos.map Prod.fst) → D i j = 0 := by
    intro i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · obtain ⟨hiff, h01⟩ := hon i hi j hj
        rcases h01 with h0 | h1
        · exact h0
        · have he := (wordEdge_append_isolates isos rest hiso i j).mp (hiff.mp h1)
          rcases hij with h | h
          · exact absurd h he.1
          · exact absurd h he.2.1
      · exact hoff i j hj
    · exact hrow i j hi
  refine ⟨hnd2, fun i => (hmemS' i).symm, ?_, ?_, ?_⟩
  · intro i j hj
    by_cases hjS : j ∈ S
    · exact hzero i j (Or.inr (hsplit j hjS hj))
    · exact hoff i j hjS
  · intro i hi j hj
    have hiS := (Finset.mem_filter.mp hi).1
    have hjS := (Finset.mem_filter.mp hj).1
    obtain ⟨hiff, h01⟩ := hon i hiS j hjS
    refine ⟨?_, h01⟩
    rw [hiff, wordEdge_append_isolates isos rest hiso i j]
    have hi' := (hmemS' i).mp hi
    have hj' := (hmemS' j).mp hj
    constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨fun hc => hdisj i hc hi', fun hc => hdisj j hc hj', h⟩
  · intro i j hi
    by_cases hiS : i ∈ S
    · exact hzero i j (Or.inl (hsplit i hiS hi))
    · exact hrow i j hiS

/-- At `z = 1`, a feasible word starting from `y ≥ 1` ends at least at `y` plus its mass. -/
lemma word_value_ge_mass : ∀ (runs : List (RunKind × ℝ)), (∀ q ∈ runs, 0 ≤ q.2) →
    ∀ y : ℝ, 1 ≤ y → WordFeasible runs 1 y → y + wordMass runs ≤ wordValue runs 1 y
  | [], _, y, _, _ => by simp [wordMass, wordValue]
  | (k, t) :: rest, hnn, y, hy, hf => by
      have ht : 0 ≤ t := hnn (k, t) (by simp)
      have hnn' : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq => hnn q (by simp [hq])
      have hstep : y + t ≤ runValue k t 1 y := by
        cases k with
        | isolate => simp only [runValue]; linarith
        | universal =>
            have hden : 0 < 1 - 1 * t * y := hf.1.resolve_left (by decide)
            simp only [runValue]
            rw [le_div_iff₀ hden]
            nlinarith [mul_nonneg ht (by nlinarith : (0 : ℝ) ≤ y * y + t * y - 1)]
      have ih := word_value_ge_mass rest hnn' (runValue k t 1 y) (by linarith) hf.2
      rw [wordMass_cons]
      change y + (t + wordMass rest) ≤ wordValue rest 1 (runValue k t 1 y)
      linarith

/-- **The active part of a vertex word** (§8.1): dropping the trailing isolates keeps the
pressure `Σ_S m f - Σ_S m` and the cost `Σ m (D g)`, and the universal head of mass `m` gives
the whole-vertex bound `G(T - m, m) ≤ G`. -/
theorem word_active_part {n : ℕ} (m eta : ℝ) (hm : 0 < m) (heta : 0 ≤ eta)
    (word : List (Fin n × RunKind)) (S : Finset (Fin n))
    (hnd : (word.map Prod.fst).Nodup) (hS : ∀ i, i ∈ word.map Prod.fst ↔ i ∈ S)
    (D : Matrix (Fin n) (Fin n) ℝ) (hoff : ∀ i j, j ∉ S → D i j = 0)
    (hrow : ∀ i j, i ∉ S → D i j = 0)
    (hon : ∀ i ∈ S, ∀ j ∈ S, (D i j = 1 ↔ wordEdge word i j) ∧ (D i j = 0 ∨ D i j = 1))
    (f : Fin n → ℝ) (hpos : ∀ i ∈ S, 0 < f i)
    (heq1 : ∀ i ∈ S, f i - 1 * kernelAction (fun _ => m) D f i = 1)
    (g : Fin n → ℝ) (heq2 : ∀ i ∈ S, g i - (-eta) * kernelAction (fun _ => m) D g i = 1)
    (hbud : eta * ∑ _i ∈ S, m < 1) :
    ∃ runs : List (RunKind × ℝ), (∀ q ∈ runs, 0 ≤ q.2) ∧ WordFeasible runs 1 1 ∧
      wordMass runs ≤ ∑ _i ∈ S, m ∧
      wordValue runs 1 1 - 1 - wordMass runs = ∑ i ∈ S, m * f i - ∑ _i ∈ S, m ∧
      wordValue runs (-eta) 1 =
        1 - eta * wordMass runs + eta ^ 2 * ∑ i, m * kernelAction (fun _ => m) D g i ∧
      (runs = [] ∨ (m ≤ wordMass runs ∧ 0 < 1 - m * (1 + wordMass runs - m) ∧
        joinRunF 1 (wordMass runs - m) m ≤ wordValue runs 1 1 - 1 - wordMass runs)) := by
  classical
  obtain ⟨isos, rest, hw, hiso, hhead⟩ := word_split_isolates word
  subst hw
  obtain ⟨hnd', hS', hoff', hon', hrow'⟩ :=
    active_part_restrict isos rest hiso S hnd hS D hoff hrow hon
  have hsub : S.filter (fun i => i ∈ rest.map Prod.fst) ⊆ S := Finset.filter_subset _ _
  have hin : ∀ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst), i ∈ S := fun i hi => hsub hi
  have hm0 : 0 ≤ m := hm.le
  have hpos' : ∀ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst), 0 < f i :=
    fun i hi => hpos i (hin i hi)
  have heq1' : ∀ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst),
      f i - 1 * kernelAction (fun _ => m) D f i = 1 := fun i hi => heq1 i (hin i hi)
  have heq2' : ∀ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst),
      g i - (-eta) * kernelAction (fun _ => m) D g i = 1 := fun i hi => heq2 i (hin i hi)
  have hnn : ∀ q ∈ (wordRuns m rest).reverse, 0 ≤ q.2 := by
    intro q hq
    rw [wordRuns_snd m rest q (List.mem_reverse.mp hq)]
    exact hm0
  have hfeas1 := wordRuns_feasible m 1 one_pos hm0 rest _ hnd' hS' D hoff' hon' f hpos' heq1'
  have hmass := wordRuns_mass_eq m rest _ hnd' hS'
  have hmassle : ∑ _i ∈ S.filter (fun i => i ∈ rest.map Prod.fst), m ≤ ∑ _i ∈ S, m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hm0)
  have hbud' : eta * wordMass (wordRuns m rest).reverse < 1 := by
    rw [hmass]
    nlinarith [mul_le_mul_of_nonneg_left hmassle heta]
  have hfeas2 := (word_negative_domain _ hnn eta 1 heta le_rfl hbud').1
  have hval1 := wordRuns_value m 1 rest _ hnd' hS' D hoff' hon' f heq1' hfeas1
  have hval2 := wordRuns_value m (-eta) rest _ hnd' hS' D hoff' hon' g heq2' hfeas2
  -- isolates: rows vanish, so `f = 1` there
  have hkz : ∀ (w : Fin n → ℝ) i, i ∉ S.filter (fun i => i ∈ rest.map Prod.fst) →
      kernelAction (fun _ => m) D w i = 0 := by
    intro w i hi
    unfold kernelAction
    exact Finset.sum_eq_zero (fun j _ => by rw [hrow' i j hi]; ring)
  have hf1 : ∀ i ∈ S.filter (fun i => ¬ i ∈ rest.map Prod.fst), m * f i = m := by
    intro i hi
    have hiS := (Finset.mem_filter.mp hi).1
    have hi' : i ∉ S.filter (fun i => i ∈ rest.map Prod.fst) :=
      fun h => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h).2
    have := heq1 i hiS
    rw [hkz f i hi'] at this
    rw [show f i = 1 by linarith, mul_one]
  have hsplitf := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ rest.map Prod.fst)
    (fun i => m * f i)
  have hsplit1 := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ rest.map Prod.fst)
    (fun _ => m)
  rw [Finset.sum_congr rfl hf1] at hsplitf
  have hKsum : ∑ i, m * kernelAction (fun _ => m) D g i =
      ∑ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst), m * kernelAction (fun _ => m) D g i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hkz g i hi, mul_zero]
  have hetaK : eta * ∑ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst),
      m * kernelAction (fun _ => m) D g i =
      ∑ _i ∈ S.filter (fun i => i ∈ rest.map Prod.fst), m -
        ∑ i ∈ S.filter (fun i => i ∈ rest.map Prod.fst), m * g i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    linear_combination m * heq2' i hi
  refine ⟨(wordRuns m rest).reverse, hnn, hfeas1, by rw [hmass]; exact hmassle, ?_, ?_, ?_⟩
  · rw [hval1, hmass]
    linarith
  · rw [hval2, hmass, hKsum]
    linear_combination (-eta) * hetaK
  · rcases rest with _ | ⟨⟨v0, k0⟩, rest0⟩
    · left
      rfl
    · right
      have hk0 : k0 = .universal := hhead (v0, k0) (by simp)
      subst hk0
      have hrev : (wordRuns m ((v0, RunKind.universal) :: rest0)).reverse =
          (wordRuns m rest0).reverse ++ [(RunKind.universal, m)] := by
        change ((RunKind.universal, m) :: wordRuns m rest0).reverse = _
        rw [List.reverse_cons]
      have hnn0 : ∀ q ∈ (wordRuns m rest0).reverse, 0 ≤ q.2 := by
        intro q hq
        rw [wordRuns_snd m rest0 q (List.mem_reverse.mp hq)]
        exact hm0
      rw [hrev] at hfeas1 ⊢
      rw [wordFeasible_append] at hfeas1
      have hY0 := word_value_ge_mass _ hnn0 1 le_rfl hfeas1.1
      have hden : 0 < 1 - 1 * m * wordValue (wordRuns m rest0).reverse 1 1 :=
        hfeas1.2.1.resolve_left (by decide)
      have hM0 := wordMass_nonneg _ hnn0
      rw [wordMass_append]
      have hm1 : wordMass [(RunKind.universal, m)] = m := by simp [wordMass]
      rw [hm1, wordValue_append]
      have e1 : wordMass (wordRuns m rest0).reverse + m - m =
          wordMass (wordRuns m rest0).reverse := by ring
      rw [e1]
      set M0 := wordMass (wordRuns m rest0).reverse with hM0def
      set Y0 := wordValue (wordRuns m rest0).reverse 1 1 with hY0def
      have hdj : 0 < 1 - m * (1 + (M0 + m) - m) := by nlinarith
      refine ⟨by linarith, hdj, ?_⟩
      have hjr := join_run_resolvent 1 M0 m (by nlinarith)
      have hmono := runValue_mono .universal m 1 (1 + M0) Y0 (by linarith)
        (Or.inr (by nlinarith)) (Or.inr hden)
      have e2 : runValue .isolate M0 1 1 = 1 + M0 := by simp only [runValue]; ring
      rw [e2] at hjr
      change joinRunF 1 M0 m ≤ runValue .universal m 1 Y0 - 1 - (M0 + m)
      nlinarith

end NLA.SP08.Proof

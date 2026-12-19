/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs

/-! Elementary sum, square and product comparisons for alternating real lists (§3.2). -/

@[expose] public section

namespace NLA.SP08.Proof

/-- A nonempty longer list alternating above and below the shorter list. -/
inductive InterlacingLists : List ℝ → List ℝ → Prop
  | single (x : ℝ) : InterlacingLists [x] []
  | step {x y z : ℝ} {xs ys : List ℝ} (hxy : y ≤ x) (hyz : z ≤ y)
      (htail : InterlacingLists (z :: xs) ys) :
      InterlacingLists (x :: z :: xs) (y :: ys)

lemma InterlacingLists.raise_head {x w : ℝ} {xs ys : List ℝ}
    (h : InterlacingLists (x :: xs) ys) (hxw : x ≤ w) :
    InterlacingLists (w :: xs) ys := by
  cases h with
  | single => exact .single w
  | step hxy hyz htail => exact .step (le_trans hxy hxw) hyz htail

lemma interlacing_list_comparison (xs ys : List ℝ) (h : InterlacingLists xs ys)
    (lo hi P : ℝ) (hb : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) (hP : hi ≤ P) :
    lo ≤ xs.sum - ys.sum ∧ xs.sum - ys.sum ≤ hi ∧
      (xs.sum - ys.sum) ^ 2 + (ys.map (fun y => y ^ 2)).sum ≤
        (xs.map (fun x => x ^ 2)).sum ∧
      (xs.map (fun x => P - x)).prod ≤
        (P - (xs.sum - ys.sum)) * (ys.map (fun y => P - y)).prod := by
  induction ys generalizing xs with
  | nil =>
      cases h with
      | single x =>
          simpa only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, add_zero, sub_zero, mul_one] using
            (show lo ≤ x ∧ x ≤ hi ∧ x ^ 2 ≤ x ^ 2 ∧ P - x ≤ P - x from
              ⟨(hb x (by simp)).1, (hb x (by simp)).2, le_rfl, le_rfl⟩)
  | cons y ys ih =>
      cases h with
      | @step x _ z tail _ hxy hyz htail =>
          let w := x + z - y
          have hzw : z ≤ w := by dsimp [w]; linarith
          have hwx : w ≤ x := by dsimp [w]; linarith
          have hx := hb x (by simp)
          have hz := hb z (by simp)
          have hb' : ∀ t ∈ w :: tail, lo ≤ t ∧ t ≤ hi := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact ⟨le_trans hz.1 hzw, le_trans hwx hx.2⟩
            · exact hb t (by simp [ht])
          have hc := ih (w :: tail) (htail.raise_head hzw) hb'
          have hr : (w :: tail).sum - ys.sum =
              (x :: z :: tail).sum - (y :: ys).sum := by
            simp only [List.sum_cons]
            dsimp [w]
            ring
          rw [hr] at hc
          refine ⟨hc.1, hc.2.1, ?_, ?_⟩
          · have hlocal : 0 ≤ (x - y) * (y - z) :=
              mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)
            have hs := hc.2.2.1
            simp only [List.map_cons, List.sum_cons] at hs ⊢
            dsimp [w] at hs
            nlinarith
          · have hprod : 0 ≤ (tail.map (fun t => P - t)).prod := by
              apply List.prod_nonneg
              intro t ht
              obtain ⟨z, hz, hval⟩ := List.mem_map.mp ht
              rw [← hval]
              exact sub_nonneg.mpr (le_trans (hb z (by simp [hz])).2 hP)
            have hlocal := mul_nonneg
              (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)) hprod
            have hyP : 0 ≤ P - y := by linarith [hx.2]
            have hs := mul_le_mul_of_nonneg_left hc.2.2.2 hyP
            simp only [List.map_cons, List.prod_cons] at hs ⊢
            have hfirst : (P - x) * ((P - z) * (tail.map (fun t => P - t)).prod) ≤
                (P - y) * ((P - w) * (tail.map (fun t => P - t)).prod) := by
              dsimp [w]
              nlinarith [hlocal]
            calc
              _ ≤ _ := hfirst
              _ ≤ _ := hs
              _ = _ := by ring

noncomputable def insertDescending (z : ℝ) : List ℝ → List ℝ
  | [] => [z]
  | x :: xs => if x ≤ z then z :: x :: xs else x :: insertDescending z xs

lemma InterlacingLists.head_bounds {x : ℝ} {xs ys : List ℝ}
    (h : InterlacingLists (x :: xs) ys) :
    (∀ t ∈ x :: xs, t ≤ x) ∧ (∀ t ∈ ys, t ≤ x) := by
  generalize heq : x :: xs = longer at h
  induction h generalizing x xs with
  | single z =>
      cases heq
      simp
  | @step z y w tail shorter hzy hyw ht ih =>
      cases heq
      have hh := ih rfl
      constructor
      · intro t hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact le_rfl
        · exact le_trans (hh.1 t hmem) (le_trans hyw hzy)
      · intro t hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hzy
        · exact le_trans (hh.2 t hmem) (le_trans hyw hzy)

lemma InterlacingLists.prepend {xs ys : List ℝ} (h : InterlacingLists xs ys) (x y : ℝ)
    (hxy : y ≤ x) (hy : ∀ t ∈ xs, t ≤ y) :
    InterlacingLists (x :: xs) (y :: ys) := by
  cases h with
  | single z => exact .step hxy (hy z (by simp)) (.single z)
  | step h1 h2 ht => exact .step hxy (hy _ (by simp)) (.step h1 h2 ht)

lemma insertDescending_mem (z t : ℝ) (xs : List ℝ) :
    t ∈ insertDescending z xs ↔ t = z ∨ t ∈ xs := by
  induction xs with
  | nil => simp [insertDescending]
  | cons x xs ih =>
      simp only [insertDescending]
      split
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, ih]
        tauto

lemma InterlacingLists.insert_same {xs ys : List ℝ} (h : InterlacingLists xs ys) (t : ℝ) :
    InterlacingLists (insertDescending t xs) (insertDescending t ys) := by
  induction h with
  | single x =>
      dsimp only [insertDescending]
      split
      · rename_i hxt
        exact .step le_rfl hxt (.single x)
      · rename_i htx
        exact .step (le_of_not_ge htx) le_rfl (.single t)
  | @step x y z tail shorter hxy hyz ht ih =>
      by_cases hxt : x ≤ t
      · have hyt : y ≤ t := le_trans hxy hxt
        simp only [insertDescending, hxt, hyt, ite_true]
        exact .step le_rfl hxt (.step hxy hyz ht)
      · by_cases hyt : y ≤ t
        · have hzt : z ≤ t := le_trans hyz hyt
          simp only [insertDescending, hxt, hyt, hzt, ite_false, ite_true]
          exact .step (le_of_not_ge hxt) le_rfl (.step hyt hyz ht)
        · simp only [insertDescending, hxt, hyt, ite_false]
          apply ih.prepend x y hxy
          intro r hr
          rcases (insertDescending_mem t r (z :: tail)).mp hr with rfl | hr
          · exact le_of_not_ge hyt
          · exact le_trans (ht.head_bounds.1 r hr) hyz

lemma insertDescending_sum_map (z : ℝ) (xs : List ℝ) (f : ℝ → ℝ) :
    ((insertDescending z xs).map f).sum = f z + (xs.map f).sum := by
  induction xs with
  | nil => simp [insertDescending]
  | cons x xs ih =>
      simp only [insertDescending]
      split
      · simp
      · simp only [List.map_cons, List.sum_cons, ih]
        ring

lemma insertDescending_prod_map (z : ℝ) (xs : List ℝ) (f : ℝ → ℝ) :
    ((insertDescending z xs).map f).prod = f z * (xs.map f).prod := by
  induction xs with
  | nil => simp [insertDescending]
  | cons x xs ih =>
      simp only [insertDescending]
      split
      · simp
      · simp only [List.map_cons, List.prod_cons, ih]
        ring

lemma InterlacingLists.shorter_bounds {xs ys : List ℝ} (h : InterlacingLists xs ys)
    (lo hi : ℝ) (hb : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi := by
  induction h with
  | single x => simp
  | @step x y z tail shorter hxy hyz ht ih =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨le_trans (hb z (by simp)).1 hyz, le_trans hxy (hb x (by simp)).2⟩
      · exact ih (fun r hr => hb r (by simp [hr])) v hv

lemma InterlacingLists.remove_endpoints (ys : List ℝ) :
    ∀ (a : ℝ) (tail : List ℝ), InterlacingLists (a :: tail) ys → ys ≠ [] →
      ∃ middle b, tail = middle ++ [b] ∧ InterlacingLists ys middle ∧
        ∀ v ∈ a :: tail, b ≤ v ∧ v ≤ a := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      intro a tail h _
      cases h with
      | @step _ _ z rest _ hay hyz ht =>
          by_cases hys : ys = []
          · subst ys
            cases ht with
            | single z =>
                refine ⟨[], z, rfl, .single y, ?_⟩
                intro v hv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨le_trans hyz hay, le_rfl⟩
                · exact ⟨le_rfl, le_trans hyz hay⟩
          · obtain ⟨middle, b, hrest, hmid, hb⟩ := ih z rest ht hys
            refine ⟨z :: middle, b, by simp only [List.cons_append, hrest], ?_, ?_⟩
            · exact hmid.prepend y z hyz ht.head_bounds.2
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hv
              · exact ⟨le_trans (hb z (by simp)).1 (le_trans hyz hay), le_rfl⟩
              · exact ⟨(hb v hv).1, le_trans (hb v hv).2 (le_trans hyz hay)⟩

end NLA.SP08.Proof

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.TwoCliqueSpectrum
public import Proof.CliqueJoinSpectrum

/-! Transfer the strict §2 comparisons back to finite repeated-cell matrices. -/

@[expose] public section

namespace NLA.SP08.Proof

lemma spectral_extrema_congr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    sSup (Set.range hA.eigenvalues) = sSup (Set.range hB.eigenvalues) ∧
      sInf (Set.range hA.eigenvalues) = sInf (Set.range hB.eigenvalues) := by
  subst B
  exact ⟨rfl, rfl⟩

lemma spread_matrix_congr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) : spread A hA = spread B hB := by
  subst B
  rfl

lemma cellMass_three {n : ℕ} (cell : Fin n → Fin 3) :
    cellMass cell = weights3 (cellSize cell 0) (cellSize cell 1) (cellSize cell 2) := by
  funext i
  fin_cases i <;> rfl

lemma cellSize_three_sum {n : ℕ} (cell : Fin n → Fin 3) :
    cellSize cell 0 + cellSize cell 1 + cellSize cell 2 = n := by
  have h := cellMass_sum cell
  simp only [Fin.sum_univ_three, cellMass] at h
  exact_mod_cast h

lemma repeated_two_cliques_strict {n : ℕ} (cell : Fin n → Fin 3) (a : ℝ)
    (ha : -1 < a ∧ a < 1) (hP : 0 < cellSize cell 0) (hB : 0 < cellSize cell 1)
    (hPB : cellSize cell 1 ≤ cellSize cell 0) :
    spread (repeatedArray cell (twoCliqueArray a))
      (repeatedArray_isHermitian cell _ (twoCliqueArray_isHermitian a)) ^ 2 < maxSpreadSq n a := by
  have hm : weightedArray (cellMass cell) (twoCliqueArray a) =
      twoCliqueCompression a (cellSize cell 0) (cellSize cell 1) (cellSize cell 2) := by
    rw [cellMass_three]
    rfl
  have hP' : (0 : ℝ) < cellSize cell 0 := by exact_mod_cast hP
  have hB' : (0 : ℝ) < cellSize cell 1 := by exact_mod_cast hB
  have hs := twoCliqueCompression_extreme_signs a _ _ (cellSize cell 2) ha hP' hB'
    (Nat.cast_nonneg _)
  have hext := three_extrema _ (twoCliqueCompression_isHermitian a
    (cellSize cell 0) (cellSize cell 1) (cellSize cell 2))
  have heq := spectral_extrema_congr _ _
    (weightedArray_isHermitian (cellMass cell) _ (twoCliqueArray_isHermitian a))
    (twoCliqueCompression_isHermitian a _ _ _) hm
  have hsp := repeated_weighted_spread (by decide : 0 < 3) cell (twoCliqueArray a)
    (twoCliqueArray_isHermitian a)
    (by simpa only [heq.2, hext.2] using hs.2) (by simpa only [heq.1, hext.1] using hs.1)
  rw [hsp, spread_matrix_congr _ _ _ (twoCliqueCompression_isHermitian a _ _ _) hm]
  have hb := twoCliqueCompression_integer_strict a ha (cellSize cell 0) (cellSize cell 1)
    (cellSize cell 2) hP hB hPB
  simpa only [cellSize_three_sum cell] using hb

lemma repeated_clique_join_strict {n : ℕ} (cell : Fin n → Fin 3) (a : ℝ)
    (ha : -1 < a ∧ a ≤ 0) (hB : 0 < cellSize cell 0) (hP : 0 < cellSize cell 1)
    (hv : 0 < cellSize cell 2) :
    spread (repeatedArray cell (cliqueJoinArray a))
      (repeatedArray_isHermitian cell _ (cliqueJoinArray_isHermitian a)) ^ 2 < maxSpreadSq n a := by
  have hm : weightedArray (cellMass cell) (cliqueJoinArray a) =
      cliqueJoinCompression a (cellSize cell 0) (cellSize cell 1) (cellSize cell 2) := by
    rw [cellMass_three]
    rfl
  have hB' : (0 : ℝ) < cellSize cell 0 := by exact_mod_cast hB
  have hP' : (0 : ℝ) < cellSize cell 1 := by exact_mod_cast hP
  have hv' : (0 : ℝ) < cellSize cell 2 := by exact_mod_cast hv
  have hs := cliqueJoinCompression_signs a _ _ _ ⟨ha.1, by linarith [ha.2]⟩ hB' hP' hv'
  have htop := sortedValue3_antitone (cliqueJoinCompression_isHermitian a
    (cellSize cell 0) (cellSize cell 1) (cellSize cell 2)) (by decide : (0 : Fin 3) ≤ 1)
  have hext := three_extrema _ (cliqueJoinCompression_isHermitian a
    (cellSize cell 0) (cellSize cell 1) (cellSize cell 2))
  have heq := spectral_extrema_congr _ _
    (weightedArray_isHermitian (cellMass cell) _ (cliqueJoinArray_isHermitian a))
    (cliqueJoinCompression_isHermitian a _ _ _) hm
  have hsp := repeated_weighted_spread (by decide : 0 < 3) cell (cliqueJoinArray a)
    (cliqueJoinArray_isHermitian a)
    (by simpa only [heq.2, hext.2] using hs.2)
    (by simpa only [heq.1, hext.1] using lt_of_lt_of_le hs.1 htop)
  rw [hsp, spread_matrix_congr _ _ _ (cliqueJoinCompression_isHermitian a _ _ _) hm]
  have hb := cliqueJoinCompression_integer_strict a ha (cellSize cell 0) (cellSize cell 1)
    (cellSize cell 2) hB hP hv
  simpa only [cellSize_three_sum cell] using hb

end NLA.SP08.Proof

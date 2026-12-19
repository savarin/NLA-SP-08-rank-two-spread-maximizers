# Reading the all-order argument

**Open.** No independent check of the new text has taken place. This is a guide for the next block.
Read [the question](sources/question.txt) and Theorem 1 first. The catalog asks only for existence.
Check the classification of every maximizer as a separate, stronger claim. All ranges below include rounding ties.

## Where a proof could fail

1. [all-orders.tex](all-orders.tex), lines 37–184. Check the bound at a half-integer, the argument forcing
   both test vectors into a coordinate kernel at an entry tie, and the sign switch when a = −1.
   For a > −1 the singleton cuts have nonnegative sums. Equality for all would contradict the pair cuts.
2. Lines 185–278. In (3) the weight w is V/(U+V), with U ≥ V > 0 for two cliques. Check zero isolate
   mass and tied clique sizes. In (4) check the trace split. Only the nonpositive case uses integer sizes there.
3. [negative-all.tex](negative-all.tex), lines 1–144. Match the two interlacings after padding by zero.
   In (6) a repeated Perron root makes the right side zero. Only cancel products when the root is simple.
   Track the determinant inequality through the completed square (9).
4. Lines 145–332. Check that the two four-vertex patterns and differing independent rows exhaust the cases
   left by the cut argument. Verify the signs of the quartics between their extreme roots, then (13) and (14).
5. Lines 333–422. In the nonclique case check the exact sum over missing **ordered** pairs, including
   diagonal entries. It equals p times the sum of zᵢ(1−zᵢ). This repairs an inequality reversed in a working draft.
   Keep the term in τ when estimating W. The last two bounds interpolate in γ with all other variables fixed.
6. [positive-all.tex](positive-all.tex), lines 1–234. Check the mass h = 1/r, the sign of the rank-one
   update at −1 and the Rayleigh gain (18). At zero sum both graphs have root one. No inverse at one is used
   on either. Keep the actual first clique when its mass exceeds two.
7. Lines 235–391. Redo Lemma 4 for both orders of the first three runs. Check the smaller quadratic root
   for total mass at least one, positivity of denominators and the reciprocal sign when the first run is universal.
8. Lines 392–640. The initial join has v ≥ h from an original universal vertex. The longer join might not.
   Check the full difference quotient (29) and the gain v² − v_f² in (28) before using the last join.
9. Lines 641–869. Verify the exterior contribution and the passage from real sizes back to vertex counts.
   For the exceptional pair with a singleton, keep the singleton's share of the rounding difference.
10. Lines 870–1063. The second comparison size in vertex units must lie strictly between k−1 and k.
    In (41) fix the other quantities while interpolating in β. Check the moment estimate and k = 2, 3 separately.

## Next block

**Idea.** After the no-contact restriction is lifted, obtain a fresh line-by-line review of these three files
against their hashes. Resolve issues in a separately versioned copy. The older review is only about the inputs.
If the argument survives, isolate the interlacing-list lemma and finite word exchange as first formalization
tests. Both have finite data and explicit inequalities. Neither test would estimate the full cost by itself.

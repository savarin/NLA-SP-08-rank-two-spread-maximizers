# Blueprint

How the Lean proof in `lean/` follows the paper, `paper/preprint.tex`. The statement in `lean/Challenge.lean` was
approved on 15 December 2026; since then only its header has changed, moving the copyright before `module`, and
its definitions and theorem types are as approved.

## Target

`NLA.SP08.rank_two_maximizer` is the catalog assertion: for every natural `n ≥ 2`
and real `-1 ≤ a < 1`, there is a symmetric matrix in the entry box, of rank exactly
2 and using only the two endpoints, whose spread dominates every symmetric matrix
in the box. The entry condition quantifies over every pair, including the diagonal.

`NLA.SP08.exact_maximum` combines the universal squared-spread bound, existence of
an integer-nearest natural block size, and attainment for every nearest size. It
proves that each such size lies in `[1, n-1]`, so an empty or full block cannot serve
as an extremizer. Universal quantification over nearest sizes retains both choices
at a tie. It does not classify all maximizers.

All boundary definitions are in `Challenge.lean` and import only Mathlib:

- `EntriesInInterval` is the entrywise pair of inequalities.
- `spread` uses the supremum minus infimum of the range of
  `Matrix.IsHermitian.eigenvalues`. For these positive finite dimensions those are
  the largest and smallest eigenvalues. Over the reals Hermitian means symmetric.
- `integerDistance x = |x - round x|`. Mathlib's `round_le` proves this is distance
  to the integers. The distance does not depend on the convention for rounding ties.
- `IsNearestInteger` compares with every integer, without breaking ties.
- `blockMatrix` is all ones except for its first principal `k × k` block of `a`'s.
- `maxSpreadSq` is exactly `4n²/(3+a) - (1-a)(3+a) dist(n/(3+a), ℤ)²`.
  All arithmetic in this expression is real; the admissible range gives `3+a ≥ 2`.

The two Challenge theorems keep one deliberate proof hole each; `comparator.json` selects them, and Solution
proves both, repeating Challenge's definitions and statements. The negative control changes the existential
matrix's required rank from 2 to 3. The README's Verification table records each run.

## Proof route

Theorem 1 of the paper reduces to one sharp squared upper bound: `Main.lean` derives both targets from it, with the
attainment of every nearest block (`BlockSpectrum.lean`) and the nonnegativity of spread. The bound first reduces to
endpoint matrices without ties (paper §1.1), then splits by the parameter:

1. **a = −1 and order two** (paper Section 1): `symmetric_interval_bound` and `order_two_upper_bound`.
2. **−1 < a ≤ 0** (paper Section 2): the cut structure and sign classes of a maximizer, the two interlacing lists
   (Lemma 2), the master inequality (Lemma 3), small compressions and the nonclique cost, closed by
   `nonpositive_upper_bound` for every n ≥ 3.
3. **0 < a < 1** (paper Section 3): `positive_branch_bound` (`FullJoin.lean`). After the normalization and the
   threshold words, the zero-sum case is excluded. With positive sum, either the two-clique comparison applies and
   `maximizer_positive_two_clique_bound` closes it (paper §§9–10 of the expanded review: the first component, the
   exceptional pair, and the cases k = 2, k = 3 and k ≥ 4), or the finite word exchange (Lemma 4) turns the active
   negative side into a join, which `positive_branch_of_active_join` excludes through the small and the large join
   (§§7–8).

Equation numbers are the paper's, (1)–(42). Section numbers § refer to the referee's expanded derivations,
`reviews/2026-12-15-ai-referee/details.md`, which follow the paper in order and split it into ten sections. The
written proof was checked by that review; the referee's numerical checks are not premises of the Lean proof.

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Block compression and (1), §1.1 | `lean/Proof/BlockSpectrum.lean` | `block_spread_sq`, `nearest_block_attains_maximum` | proved |
| Nearest size and rounding ties, §1.1 | `lean/Proof/NearestInteger.lean` | `nearest_block_size_exists` | proved |
| Finite endpoint reduction, §1.2 | `lean/Proof/EndpointReduction.lean` | `endpoint_maximizer_exists` | proved |
| Equality of Rayleigh bounds and no ties, §1.2 | `lean/Proof/NoTies.lean` | `maximizer_has_no_ties` | proved |
| Rounding allowance and spread > n, §1.3 | `lean/Proof/ComparisonAllowance.lean` | `maximizer_rounding_allowance` | proved |
| Symmetric interval, §1.4 | `lean/Proof/SymmetricInterval.lean` | `symmetric_interval_bound` | proved |
| Order-two upper bound, §1.5 | `lean/Proof/OrderTwo.lean` | `order_two_upper_bound` | proved |
| Asymmetric cut structure, §1.5 | `lean/Proof/CutStructure.lean` | `asymmetric_maximizer_structure` | proved |
| Two-clique deficit (3), §2.1 | `lean/Proof/TwoCliqueSpectrum.lean`, `lean/Proof/BlockExclusions.lean` | `repeated_two_cliques_strict` | proved |
| Clique/join identity (4) and trace split, §§2.2–2.3 | `lean/Proof/CliqueJoinSpectrum.lean`, `lean/Proof/BlockExclusions.lean` | `repeated_clique_join_strict` | proved, for −1 < a ≤ 0 |
| Lemma 2, interlacing lists (5)–(6), §§3.1–3.3 | `lean/Proof/InterlacingLists.lean`, `lean/Proof/RankOneInterlacing.lean`, `lean/Proof/PaddedLists.lean`, `lean/Proof/DeterminantSecant.lean` | `rank_one_downdate_interlacing`, `rank_one_padded_secant` | proved, including ties and padding |
| Lemma 3, master inequality (9), §§3.4–3.5 | `lean/Proof/MasterInequality.lean`, `lean/Proof/MatrixMaster.lean` | `matrix_master_inequality`, `matrix_deficit_identity` | proved, for binary symmetric matrices |
| Small compressions and mixed bound (12), §§4.1–4.3 | `lean/Proof/SmallCompressions.lean`, `lean/Proof/MixedPolynomials.lean`, `lean/Proof/MixedSpectra.lean`, `lean/Proof/MixedMiddle.lean`, `lean/Proof/MixedCompression.lean` | `mixed_zero_full_bound`, `mixed_one_full_bound` | proved |
| Necessary inequality (13), §§4.4–4.5 | `lean/Proof/MixedIncidence.lean` | `mixed_incidence_impossible` | proved, under the rounding deficit cap |
| Stronger interlacing (14), §4.6 | `lean/Proof/StrongInterlacing.lean`, `lean/Proof/PaddedStrongLoss.lean`, `lean/Proof/DifferingRows.lean` | `differing_rows_strong_loss`, `differing_rows_tau_quarter` | proved |
| Sign classes, mixed-incidence embedding, differing rows, §§1.5, 3.1, 4.2, 4.6 | `lean/Proof/NegativeClasses.lean` | `maximizer_sign_classes`, `maximizer_uniform_incidence`, `maximizer_differing_compression` | proved |
| Identical unlooped rows: target form, §2 comparisons, forbidden cuts, §3.1 | `lean/Proof/NegativeSplit.lean` | `clique_isolates_bound`, `maximizer_uniform_rows_bound` | proved |
| Clique Perron component, §4.7 | `lean/Proof/ComponentConstraints.lean`, `lean/Proof/CliqueComponent.lean` | `clique_component_scalar_impossible`, `clique_case_rank_le_three`, `rank_three_tail`, `matrix_differing_clique_impossible` | proved |
| Ordered missing-pair cost, §5.1 | `lean/Proof/NoncliqueCost.lean` | `small_perron_gap_forces_clique_component`, `nonclique_perron_cost` | proved |
| Final nonpositive inequalities (15), §§5.2–5.4 | `lean/Proof/NegativeMargins.lean`, `lean/Proof/NonpositiveScalarClosure.lean`, `lean/Proof/NegativeAssembly.lean` | `nonpositive_scalar_exclusion`, `nonclique_W_lower_weighted`, `perron_weighted_slack`, `matrix_differing_weighted_impossible` | proved |
| Nonpositive branch, §§3–5 | `lean/Proof/NonpositiveBranch.lean` | `clique_component_excluded`, `nonpositive_upper_bound` | proved, for n ≥ 3 and −1 < a ≤ 0 |
| Positive normalization (16), §6.1 | `lean/Proof/PositiveNormalization.lean` | `positive_maximizer_normalization` | proved |
| Finite threshold-word structure, §6.2 | `lean/Proof/ThresholdWords.lean`, `lean/Proof/PositiveStructure.lean` | `threshold_word_representation`, `maximizer_sign_set_word` | proved |
| Resolvent positivity and spread gain (18), §§6.3, 6.7 | `lean/Proof/ResolventBounds.lean`, `lean/Proof/ResolventGain.lean`, `lean/Proof/ReplacementGain.lean`, `lean/Proof/TwoCliqueGain.lean`, `lean/Proof/DeficitBound.lean` | `weighted_resolvent_rayleigh_gain`, `replacement_spread_gain`, `diagonal_replacement_spread_gain`, `two_clique_gain_at_maximizer`, `maximizer_deficit_bound` | proved |
| Exact Perron remainder (19)–(20), §6.4 | `lean/Proof/PerronRemainder.lean`, `lean/Proof/PerronNormalization.lean` | `perron_resolvent_remainder_bounds`, `weighted_perron_normalization` | proved |
| Pressure replacements and zero sum, §§6.5–6.6 | `lean/Proof/CliquePressure.lean`, `lean/Proof/SignSetRoots.lean`, `lean/Proof/ReplacementScalars.lean`, `lean/Proof/ZeroSumCase.lean`, `lean/Proof/PositiveSignEquations.lean`, `lean/Proof/PositiveMaximizerSigns.lean`, `lean/Proof/PositiveSidePressure.lean`, `lean/Proof/ReplacementTwoCliques.lean`, `lean/Proof/NegativeSideMass.lean`, `lean/Proof/ZeroSumReplacement.lean`, `lean/Proof/ZeroSumCosts.lean`, `lean/Proof/PositiveSumCosts.lean`, `lean/Proof/CostSplit.lean`, `lean/Proof/ZeroSumGain.lean`, `lean/Proof/PositiveCases.lean` | `replacement_clique_cost_lower`, `weighted_root_lt_one_of_resolvent`, `positive_side_pressure`, `zero_sum_maximizer_replacement`, `positive_branch_sum_cases` | proved |
| Lemma 4, finite word exchange, §§7.1–7.5 | `lean/Proof/WordExchange.lean`, `lean/Proof/WordEndpoints.lean`, `lean/Proof/RunResolvents.lean`, `lean/Proof/CrossingPositivity.lean`, `lean/Proof/WordReduction.lean` | `join_pressure_endpoint`, `universal_run_resolvent`, `crossing_sign_identity`, `crossingH_pos`, `join_from_word` | proved |
| Initial join and whole-vertex bound, §§8.1–8.2 | `lean/Proof/JoinSize.lean`, `lean/Proof/MaximizerWord.lean` | `join_initial_bounds`, `join_universal_mass_lower` | proved |
| Small independent mass (27), §§8.3–8.4 | `lean/Proof/JoinSize.lean`, `lean/Proof/MaximizerWord.lean` | `small_join_excluded_at_maximizer` | proved |
| Extension (28)–(29), §§8.5–8.7 | `lean/Proof/JoinExtension.lean` | `join_extension_compensation`, `extended_join` | proved |
| Full join (30) and branch closure, §§8.8–8.9 | `lean/Proof/FullJoin.lean` | `large_join_excluded_at_maximizer` | proved |
| Two-clique cost (31) and nonclique patterns, §9.1 | `lean/Proof/ReplacementDeficit.lean`, `lean/Proof/PatternSplit.lean`, `lean/Proof/FirstComponent.lean` | `two_clique_D91_at_maximizer`, `nonclique_pattern_split`, `maximizer_first_component_inputs` | proved |
| Exterior contribution (33), §9.2 | `lean/Proof/ExteriorSaving.lean`, `lean/Proof/FirstComponentSaving.lean` | `masked_resolvent_sum_lower`, `maximizer_resolvent_floor` | proved |
| Vertex cost (34)–(36), §9.3 | `lean/Proof/SquareTransfer.lean` | `clique_cost_square_transfer`, `perron_square_bound`, `perron_square_bound_half`, `exterior_saving_lower` | proved |
| First components with at least three vertices, §§9.4–9.5 | `lean/Proof/SquareTransfer.lean`, `lean/Proof/LargeFirstComponent.lean`, `lean/Proof/FirstComponentCases.lean` | `large_error_excluded`, `missing_loop_comparison`, `large_error_case_excluded`, `missing_loop_excluded`, `positive_maximizer_large_nonclique_excluded` | proved |
| Exceptional pair, zero sum and singleton, §§9.6–9.8 | `lean/Proof/SquareTransfer.lean`, `lean/Proof/ExceptionalPair.lean`, `lean/Proof/SecondComponent.lean` | `exceptional_pair_comparisons`, `zero_sum_exceptional_excluded`, `empty_second_side_excluded`, `exceptional_singleton_case_excluded` | proved |
| Integral first clique and fractional second size, §10.1 | `lean/Proof/SecondComponentLocation.lean` | `second_component_ratio`, `ratio_three_quarters` | proved |
| Pressure estimates (39)–(40), §§10.2–10.4 | `lean/Proof/SecondComponent.lean`, `lean/Proof/PositiveAssembly.lean` | `maximizer_second_component_inputs` | proved; (D10.3) and (D10.4) are derived in `PositiveAssembly.lean` |
| Final interpolation (41)–(42), §10.5 | `lean/Proof/SecondComponentPressure.lean` | `final_interpolation` | proved |
| Three moment bounds, §§10.6–10.8 | `lean/Proof/MomentBounds.lean`, `lean/Proof/ResolventMoments.lean`, `lean/Proof/LargeCase.lean` | `large_k_second_size`, `large_k_ratio`, `large_k_A_lower`, `large_k_moment`, `large_k_resolvent_gap`, `large_k_D108` | proved |
| Integer cases k=2, k=3, k≥4, §§10.8–10.12 | `lean/Proof/RemainingComponent.lean`, `lean/Proof/ResolventMoments.lean`, `lean/Proof/LargeCase.lean`, `lean/Proof/SecondComponent.lean`, `lean/Proof/PositiveAssembly.lean` | `k2_case_excluded`, `k3_three_case_excluded`, `k3_large_case_excluded`, `large_k_case_excluded`, `k2_D108`, `k3_three_vertices_D108`, `k3_large_D108`, `universal_vertex_root_bounds` | proved |
| Assemble positive branch, §§6–10 | `lean/Proof/FullJoin.lean`, `lean/Proof/BranchAssembly.lean` | `positive_branch_bound` | proved |
| Branches outside `0<a<1`, and both targets from the positive branch, §10.13 | `lean/Proof/BranchAssembly.lean`, `lean/Proof/PositiveAssembly.lean` | `upper_bound_outside_positive`, `exact_maximum_of_positive_branch`, `rank_two_maximizer_of_positive_branch`, `positive_branch_of_maximizer` | proved |
| Theorem 1, the maximum and its attainment: combine the parameter branches, §10.13 | `lean/Proof/Main.lean`, `lean/Proof/BranchAssembly.lean` | `exact_maximum_of_positive_branch` | proved; closes `NLA.SP08.exact_maximum` in `lean/Solution.lean` |
| Theorem 1, a rank-two maximizer with entries in {a, 1}, from the sharp bound | `lean/Proof/Main.lean`, `lean/Proof/BranchAssembly.lean` | `rank_two_maximizer_of_positive_branch` | proved; closes `NLA.SP08.rank_two_maximizer` in `lean/Solution.lean` |

Every declaration above is used by the two final theorems: a traversal of the constants that
`NLA.SP08.rank_two_maximizer` and `NLA.SP08.exact_maximum` depend on reaches each one.

## Pitfalls

Each is handled in the files above.

- The 51 case splits in the expanded review's index each have their own case: repeated roots, zero isolate mass, zero sign sum and the
  exceptional small components.
- Where the integer rounding allowance is attained, the exclusions must stay strict.
- Only the initial join has universal mass `v ≥ h`, one vertex; the extended join may have less, and the
  compensation in (28) must be kept.
- No step may assume that the first comparison clique has integer size before §§9–10 prove it.
- Diagonal entries vary like the others, and a diagonal change counts once (`EntryPerturbation.lean`).
- At a rounding tie both nearest sizes are kept: `IsNearestInteger` compares with every integer and breaks no tie.
- The classification of all maximizers, in the paper's Theorem 1, is not formalized.

## Code mapping

    lean/Challenge.lean        the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► BranchAssembly.lean: *_of_positive_branch ──► Main.lean: *_of_upper_bound
                                   ├─ upper_bound_outside_positive: a = −1, order two, −1 < a ≤ 0
                                   │    (symmetric_interval_bound, order_two_upper_bound, nonpositive_upper_bound)
                                   └─ positive_branch_bound (FullJoin.lean): 0 < a < 1
                                        ├─ maximizer_positive_two_clique_bound (PositiveAssembly.lean), §§9–10
                                        └─ positive_branch_of_active_join (MaximizerWord.lean), §§7–8

All 134 files under `lean/Proof/` are complete. `scripts/checks/ProofAudit.lean` prints the axioms of all 1,046
completed declarations; each uses only `propext`, `Classical.choice` and `Quot.sound`. Four files are proved but not used by
the final theorems: `MaskedResolvent.lean`, `NoncliqueSlack.lean`, `PerronRestriction.lean` and
`ResolventPositive.lean`.

`SpectralSupport.lean` connects the finite eigenvalue range to spectral extrema,
spread nonnegativity, and indefinite rank-two spectra. `RayleighBounds.lean` and
`RayleighEquality.lean` supply both the inequality and its eigenvector equality case.
`EntryPerturbation.lean` implements a symmetric entry change, counting a diagonal once.
`FrobeniusBounds.lean` gives the norm bound, opposite extreme signs, and the exact
Frobenius loss after removing the two extreme terms. `ThreeVertexLoss.lean` realizes
the obstruction's two positive directions as explicit supported vectors.
`SignConjugation.lean` handles the symmetric interval's switches and global negation.
`RankTwoTrace.lean` converts row proportionality to rank at most two and uses the
integer diagonal trace to pay the exact rounding loss. The symmetric classification
is not formalized. `WeightedCompression.lean` identifies repeated-cell and square-root weighted spectra,
including empty cells. `ThreeSpectrum.lean` orders the three real roots and
`PlaneInterlacing.lean` proves the needed coordinate-plane comparisons.
`BlockCompressions.lean` supplies the actual cubics and quadratic forms.
`BinaryComplement.lean` proves the binary second-moment and rank-one identities.
`KernelLowerBound.lean` proves the lower spectral bound `-mass/2` and shifted positivity.
`PerronVector.lean` constructs nonnegative unit Perron vectors and controls spectral radius.
`SpectralCoordinates.lean`, `PrincipalCompression.lean`, `PrincipalLower.lean`, and
`OrderedMinmax.lean` prove both halves of principal-compression interlacing and positive scaling.
`RankOneDeterminant.lean` and `SpectralDeterminant.lean` evaluate the rank-one determinant
at the Perron root without a simplicity assumption. `MatrixData.lean`, `CompressionMoments.lean`,
and `NegatedMoments.lean` supply endpoint and moment transport. `ExchangePressure.lean`,
`ExchangeSpacing.lean`, and `ExchangeUIU.lean` derive both run orders' reciprocal inequalities
from equal pressures and the zero-boundary crossing sign.
`WordDomains.lean` proves feasibility of suffixes at nonnegative arguments and positivity at
negative arguments under the mass budget. These are ingredients of the finite reduction (`word_reduction`).
None of these files adds an assumption to the approved statements.

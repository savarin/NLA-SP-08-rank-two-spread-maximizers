# NLA-SP-08: Rank-two maximizers of spectral spread on an entry interval

Fix n ≥ 2 and −1 ≤ a < 1, and look at the real symmetric n × n matrices whose entries, diagonal included, all lie
in [a, 1]. The largest spread λ_max − λ_min among them is attained by the matrix of ones with a k × k principal
block of a's, for each integer k nearest to n/(3 + a), and its square is
4n²/(3 + a) − (1 − a)(3 + a) dist(n/(3 + a), ℤ)². That matrix has rank exactly two and entries in {a, 1}. This
answers problem SP-08 of OpenProblemsInNLA, the Fallat–Xing conjecture, in every order, with no computer search.
For n = 2 and a = 0, k = 1: the matrix with rows (0, 1) and (1, 1) has eigenvalues (1 ± √5)/2, so its spread is
√5, and no matrix with entries in [0, 1] does better.

## Status

| Part | State |
|---|---|
| Paper | final, 24 pages (`paper/preprint.tex`, SHA-256 `21998fb1…`). No human review. AI checks only; the last read `391e01e9…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | two theorems; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2, interlacing lists | `lean/Proof/RankOneInterlacing.lean`, `lean/Proof/DeterminantSecant.lean` | proved |
| Lemma 3, master inequality | `lean/Proof/MatrixMaster.lean` | proved |
| Lemma 4, finite word exchange | `lean/Proof/WordReduction.lean` | proved |
| Theorem 1, every maximizer, up to permutation (and sign conjugation at a = −1) | none | paper only |
| Theorem 1, the maximum and its attainment | `lean/Solution.lean`, proved in `lean/Proof/Main.lean` | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md). The paper proves more than the
Lean states: it also finds every maximizer. The Lean checks the maximum, its attainment by every nearest block, and
so the catalog's rank-two maximizer.

## Main results

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `NLA.SP08`; one line for each theorem Comparator checks.

- `rank_two_maximizer`: for every `n ≥ 2` and `-1 ≤ a ∧ a < 1` there is a symmetric `B` with entries in `[a, 1]`,
  `B.rank = 2` and every entry `a` or `1`, whose `spread` is at least that of every symmetric `A` with entries in
  `[a, 1]`.
- `exact_maximum`: every such `A` has `spread A hA ^ 2 ≤ maxSpreadSq n a`; a nearest integer `k` to `n / (3 + a)`
  exists; and for every such `k`, `1 ≤ k < n` and `blockMatrix n a k` is symmetric, has entries in `[a, 1]`, rank 2
  and `spread ^ 2 = maxSpreadSq n a`.

`spread` is the supremum minus the infimum of the eigenvalues, which for n ≥ 2 are the largest and smallest.
`maxSpreadSq n a` is 4n²/(3 + a) − (1 − a)(3 + a) dist(n/(3 + a), ℤ)², and `IsNearestInteger` compares with
every integer, so at a tie both sizes count.

## How to check it

`lean/Challenge.lean` is the only file to trust: 37 lines of Lean code (83 with comments) that define the
entry box, the spread, the block matrix and the squared maximum, and state the two theorems. Everything else is
checked by machine:

    lake exe cache get && lake build         # the project after the Mathlib cache
    uv run scripts/check_boundary.py         # the two targets, imports and axioms
    bash scripts/run_comparator.sh           # Comparator with NanoDa; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject rank 3 in place of rank 2

Further controls: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| b8b78f2 | v4.37.0-rc1 | 7,111 jobs, 184 s; peak 5.2 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 89 s; peak 3.7 GiB | baseline accepted; rank 3 in place of rank 2 rejected, 161 s | 2026-12-19 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since b8b78f2, so its runs
cover every later commit.

## Novelty and audience

Before this proof the catalog listed SP-08 as partially resolved; it now lists it as Lean verified (pull request
#465). When this proof was written, on 15 December 2026, earlier proofs covered a = −1, a = 0 when 3 divides n, a
strip of a near −1 in every order, and, with computer assistance, every order up to 20 and the orders n ≥ 21 with
0 < a ≤ 43/50. This proof needs no computer search at any order. It builds on Holden's reduction and report and on
Sahraneshinsamani's approach, all in the catalog and cited in the paper, and makes no priority claim. GPT 6.3 Astra
constructs the proof. GPT 6.1 Sol checks it line by line. GPT 6.1 Sol and Claude Opus 5.5 formalize it in Lean. The
author directs the research, verification and exposition. The proof has not been examined in depth by human experts;
the novelty of its ideas has not been established. It has been checked by AI agents; see
[reviews/](reviews/README.md). The paper is for readers who know the spectral theorem, Cauchy interlacing and the
Perron–Frobenius theorem.

## License

Apache-2.0; see [LICENSE](LICENSE).

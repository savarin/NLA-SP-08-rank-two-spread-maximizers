# Paper

*Rank-two maximizers of spectral spread on an entry interval*

A preprint dated 24 December 2026, not peer reviewed: [preprint.pdf](preprint.pdf), 24 pages.
[BLUEPRINT.md](../BLUEPRINT.md) maps each step to its Lean file.

## Highlights

- **The question and answer.** For n ≥ 2 and −1 ≤ a < 1, the paper proves Fallat and Xing's conjecture: among real
  symmetric n × n matrices with every entry, diagonal included, in [a, 1], the spread λmax − λmin is largest for a
  rank-two matrix, the matrix of ones with a principal k × k block of a's, k a nearest integer to n/(3 + a) (the
  abstract).
- **The angle.** No search over orders or endpoint matrices: interlacing handles −1 < a ≤ 0 (Section 2); for
  0 < a < 1, two values of a resolvent reduce the graph of entries equal to a to a few simple shapes (Section 3).
  The proof builds on Holden's signed-threshold reduction and Sahraneshinsamani's Perron moment approach, and follows
  Holden for one identity and its comparison (Section 1).
- **Checked on paper only.** Lean checks the maximum spread and its attainment; the list of every maximizer is
  proved on paper only ("What Lean checks").

## Contents

- The question
- **1** Statement and reductions
- **2** Nonpositive lower endpoints
- **3** Positive entries
- Acknowledgments
- AI disclosure

## Files

| File | What it is |
|---|---|
| [preprint.pdf](preprint.pdf) | the paper, 24 pages |
| [preprint.tex](preprint.tex) | its source, SHA-256 `21998fb1…` |
| [refs.bib](refs.bib) | the references |
| [style.sty](style.sty) | the style shared by papers made from the template |

Build the PDF here with `latexmk -pdf preprint.tex`.

## Checks

Who checked this paper, what each audit read, and what changed since: [reviews/](../reviews/README.md).

# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer. Each file name gives the date, AI or human, and the kind of check:
`2026-12-13-ai-reader-test-1.md`.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee](2026-12-15-ai-referee.md), 12-15 | the 24-page draft: `all-orders.tex` (`391e01e9…`) with `negative-all.tex` (`625286a7…`) and `positive-all.tex` (`6b1aa145…`) | correct, both the maximum with its attainment and the classification of maximizers; no issue found |

GPT 6.1 Sol read the draft line by line, with no part in writing it, then checked the ten fragile steps its review
guide names. Its expanded derivations, case index and computations are in
[2026-12-15-ai-referee/](2026-12-15-ai-referee/); the numerical checks there are supporting evidence only. No human
has reviewed the proof.

The report's links name files in that folder. The files it gives under `../sp08-structural/` are kept byte for byte
in [revisions/referee/](revisions/referee/): the three TeX sources and the PDF, the draft's README, its review guide
and the question statement. Its brief, an instruction naming local folders, is not copied.

## What changed since the last audit

The paper is the reviewed draft in the template's frame, and its mathematics is unchanged. A line diff of the paper's
body against the three reviewed sources finds only these changes:

- New front matter: the title, abstract, the question, its context with references, an example for n = 2 and a = 0,
  and what Lean checks.
- The credits note after Theorem 1 cites Holden and Sahraneshinsamani by reference, and no longer mentions an
  earlier unpublished version of the argument.
- A Lean line under each of Lemmas 2, 3 and 4.
- The template's document class and style, with one page break removed; the theorem and equation numbers are kept.
- New closing sections: acknowledgments, AI disclosure and references.

On 20 December 2026 the files `paper/paper.tex` and `paper/paper.pdf` became `paper/preprint.tex` and
`paper/preprint.pdf`, and page one's foot gained one line: "Preprint, 19 December 2026. Not peer reviewed." Audits
name the paper by its old file name.

On 24 December 2026 the context gained one sentence citing Biborski's endpoint theorem and Lu and Urschel's case
a = 0, the abstract's list of earlier proofs gained that case, and page one's date became 24 December 2026; the
mathematics is unchanged. Later that day the context gained one sentence crediting Holden's 12 September
signed-threshold reduction, which the proof re-derives, and his three finite cases; the credits note and the
acknowledgments now name that reduction as Holden's and Sahraneshinsamani's approach as Perron moment only.

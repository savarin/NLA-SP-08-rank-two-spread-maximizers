# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-ai-<kind>[-<n>].md` after what was checked, not the tool that
ran it (`2026-12-13-ai-reader-test-1.md`). The kinds: `referee` (the written proof, line by line),
`mathematics-check` (every derivation of the paper), `reader-test` (a fresh reader of the paper),
`statement-review` (the Lean statement against the problem), `lean-review` (the Lean proof's structure)
and `records-audit` (the public records). A human audit uses `human` in place of `ai`. Anything else an
audit produced or read, such as parts, input lists or scripts, goes in a folder of the same name beside
it, `2026-12-13-ai-reader-test-1/`. Each audit says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256. If that revision is not a commit of
   this repository, keep a byte-for-byte copy in `revisions/`, so anyone can check the hash. A cited
   file that is someone else's is linked at a fixed commit instead; one that is lost, or must not be
   published, says so with its reason. Both go in a `| SHA-256 | File | Where |` table under
   `## Cited files kept elsewhere`, after this folder's other sections.
3. **Who**: the reviewer as the subject, by model or name ("GPT 6.1 Sol read…"), and whether they
   took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

After the audits, list what changed in the paper since the last one, so that no audit is credited
with text it never read. A record kept in `revisions/` beside the copies, such as the author's notes on
what changed between readings or the list of files a reader was given, is listed under
`## Records kept with the revisions`, one line each: `` - `revisions/<file>`: what it is ``.

An example verdict line:

> Correct. Read `paper/preprint.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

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

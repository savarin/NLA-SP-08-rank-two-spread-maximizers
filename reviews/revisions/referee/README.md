# SP-08 in every order without enumeration

**Open under evidence.md.** The [24-page draft](all-orders.pdf) contains a proposed full proof.
I know of no untreated order, endpoint or tie. Independent line-by-line review is still required.
This was a solo, local block on 15 December 2026. No new claim here has the status **proved**.

## Claim and scope

For real symmetric matrices of order n ≥ 2 with every entry, diagonal included, in [a,1], −1 ≤ a < 1,
let k be a nearest integer to n/(3+a). The matrix of ones with a principal k by k block of a's
has rank two and maximizes the difference of largest and smallest eigenvalues. Its squared spread is

    4n²/(3+a) − (1−a)(3+a) dist(n/(3+a), ℤ)².

The draft also classifies equality. Both choices work at a tie. Up to simultaneous permutation these
are the only maximizers for −1 < a < 1. At a = −1 allow diagonal sign conjugation as well.

## What changes

The [proof map](proof-map.md) traces how each branch retains the integer rounding loss.

- [Section 1](all-orders.tex) derives the sign rule and the two block identities. It includes the a = −1 case.
- [Section 2](negative-all.tex) handles −1 < a ≤ 0 by comparing the eigenvalues left after removing the extremes.
- [Section 3](positive-all.tex) handles 0 < a < 1. An exchange of the first three runs preserves one resolvent
  value while lowering or preserving the other. A separate integer estimate recovers the rounding loss.
- This replaces the order searches of López-Alfonso and Calkin et al. as well as Holden's positive certificate.
  Holden's analytic comparison is derived in Section 1. No machine case list enters the proof at any order.

## Files and next step

- [Review guide](review-guide.md) identifies the fragile steps and where a new reader should start.
  Review the three sources above before relying on this result. The prior review covered different files.
- [Inputs and earlier review](sources/README.md), [route decisions](routes.md) and
  [superseded draft](earlier/README.md) document what was carried forward.
- [Checks](checks/README.md) gives scripts and raw output for algebraic sanity checks only.
  No Lean run or timing estimate was made.
- Rebuild from this folder with `sh build-all.sh`. See [build output](build-all-report.txt).
  Verify the filed files before rebuilding with `shasum -a 256 -c SHA256SUMS`.

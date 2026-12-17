# Counting 2-neighborly reorientations of alternating oriented matroids

**Proofs and computational checks · v1.0 · 17 December 2026**  
Michael S. Moniz · Solo Artificial Intelligence Laboratory (S.A.I.L.)  
[ORCID 0009-0002-7869-5183](https://orcid.org/0009-0002-7869-5183) · Preprint · No external peer review

[Paper (PDF)](SAIL_Quill_Two_Neighborly_Reorientations_v1_0.pdf) · [Paper (text)](SAIL_Quill_Two_Neighborly_Reorientations_v1_0.txt) · [Windows build output](expected/windows-replay.txt)

## Reproduce the checks

Extract the archive, then open a terminal in the directory containing this file.
Use Python 3.10 or later and Lean 4.19.0 with its standard library. No Mathlib
or Python packages are required. Once the toolchain is installed, the checks
can run offline. Use `python3` in place of `python` where needed.

```sh
python -I -X utf8 replay.py --lean --full
```

To use an explicit path, supply it immediately after `--lean`. With no flags,
the driver verifies SHA-256 and runs the two shorter Python checks. Use
`--lean` for the 18-module formal build and `--full` for the extended
arithmetic checks. Allow several minutes. The driver works in a fresh
temporary directory. It stops on a hash mismatch, a failed check, a compiler
warning or an unexpected dependency report. A complete run prints
`18 modules compiled. All 223 reports match.` followed by `PASS`.
The 223 lines are dependency reports for selected declarations. Eleven
report no axioms. The others use subsets of propext, Classical.choice and
Quot.sound. The driver compares all lines with [the reference log](expected/axioms.txt).

## Start with the theorem

[QuillPaper.lean](QuillPaper.lean) states the formula in the manuscript's
variables, with a guard for negative binomial tops. Lean labels positions
from 0, the paper from 1. A true membership bit reverses the sign.
Complementary subsets count separately. The circuit inputs are both
alternating sign choices on each increasing support of size r + 1.

| Paper | Lean entry point |
| --- | --- |
| Subsets counted exactly once | [QuillCircuits.masks_exactly_once](QuillCircuits.lean) |
| Signed circuits to word test | [QuillCircuits.neighborly_iff_pos and count_transfer](QuillCircuits.lean) |
| Lemma 2 and seven-label example | [QuillPaper.circuit_runs and windows_miss](QuillPaper.lean) |
| Change of signs and deletion test | [QuillBall](QuillBall.lean) and [QuillBallCount](QuillBallCount.lean) |
| Circular criterion and three cases | [QuillCircle](QuillCircle.lean), [QuillTwo](QuillTwo.lean) and [QuillGaps](QuillGaps.lean) |
| Branch counts | [Upper](QuillUpper.lean), [Low](QuillLow.lean), [Middle](QuillMid.lean) and [Total](QuillTotal.lean) |
| Theorem 1, including its cutoff | [QuillPaper.paper_formula and exact_cutoff](QuillPaper.lean) |
| Rank 11 on 15 labels | [QuillCircuits.neighborly_15_11](QuillCircuits.lean) |

The count coincides with the large-n expression exactly when n ≥ 2r − 3.
The deletion–contraction difference first vanishes at n = 2r − 2.
Corollary 4, including this second threshold, has a prose proof and
finite checks. The Lean formalization takes the alternating circuit
description as input. It does not derive realizability, formalize the
general oriented-matroid axioms, or prove the extremal comparison.

## Independent finite checks

- [CheckCounts.py](checks/CheckCounts.py) enumerates signs on all supports
  for the 105 rank-size pairs with 1 ≤ r < n ≤ 15. It also checks the
  gap formula for all 43,660 pairs with 5 ≤ r < n ≤ 300.
- [check_circuits.py](checks/check_circuits.py) computes circuit signs
  by exact determinants through n = 10 and compares the position test
  mask by mask.
- [final_checks.py](checks/final_checks.py) tests both orientations through
  n = 11, enumerates circular gap sets through n = 14, checks the algebra
  and examples, and verifies that seven intentionally wrong variants fail.
  Its output includes a caution about a sentence removed during review.
  The released proof uses Pascal's identity with integer tops instead.

The [expected](expected/) directory contains the reference output.
[SHA256SUMS](SHA256SUMS) lists all other files in this directory tree.
The [notice](NOTICE) gives attribution and the two license scopes.
Code and configuration use [Apache 2.0](LICENSE). The paper and documentation
use [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

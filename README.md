# Counting 2-neighborly reorientations of alternating oriented matroids

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory (S.A.I.L.)  
**Preprint v1.0 · 17 December 2026 · Not peer reviewed**

[Zenodo DOI 10.5281/zenodo.25316193](https://doi.org/10.5281/zenodo.25316193) · [Try the seven-label test](https://suposystem.ai/research/two-neighborly-reorientations/#quill-test) · [Paper (PDF)](SAIL_Quill_Two_Neighborly_Reorientations_v1_0.pdf) · [Plain text](proofs/SAIL_Quill_Two_Neighborly_Reorientations_v1_0.txt) · [Proof archive](SAIL_Quill_Proofs_v1_0.zip) · [Replay instructions](proofs/README.md)

Choose six of seven labels in increasing order. Give the chosen labels alternating signs, starting with plus, and reverse the signs at labels 4 and 5 if present. Does every choice still have three plus signs and three minus signs?

| Label omitted | Remaining labels | Signs after reversal | Split |
| --- | --- | --- | --- |
| 7 | 1, 2, 3, 4, 5, 6 | + − + + − − | 3–3 |
| 1 | 2, 3, 4, 5, 6, 7 | + − − + + − | 3–3 |
| 5 | 1, 2, 3, 4, 6, 7 | + − + + + − | 4–2 |

Both consecutive selections pass. Omitting label 5 shows why all selections matter.

## The count

For rank $r$ on $n$ ordered elements, count the reversal sets that leave at least three signs of each kind on **every** alternating signed circuit. Count complementary sets separately. Theorem 1 gives a formula for all $5 \le r < n$. The proof reduces the circuit condition to deleting at most two letters of a binary word, then counts three cases on a circle.

At rank 11 on 15 labels, 14,668 of 32,768 sets pass. The large-size expression contributes 12,952. The remaining 1,716 come from the two correction terms.

| Claim | Exact range | Verification |
| --- | --- | --- |
| The correction terms vanish | $n \ge 2r-3$ | [Formal count and cutoff](proofs/QuillPaper.lean) |
| The deletion–contraction bound is strict | $n \le 2r-3$ | Corollary 4, prose proof and [finite checks](proofs/checks/final_checks.py) |

[QuillCircuits.lean](proofs/QuillCircuits.lean) starts with the explicit alternating signed circuits. The formalization does not derive their geometric realization or compare the alternating family with every other oriented matroid.

## Run the complete verification

With Python 3.10+ and Lean 4.19.0 installed, run from the repository root

```sh
cd proofs
python -I -X utf8 replay.py --lean --full
```

The driver checks the [manifest](proofs/SHA256SUMS), runs three arithmetic and enumeration programs and builds all 18 modules in a temporary directory. It compares 223 printed axiom reports with the [reference output](proofs/expected/axioms.txt). No Mathlib or third-party Python packages are needed.

## Prior work and credit

The large-size count uses [Hernández-Ortiz, Knauer and Montejano, Theorem 3.11](https://arxiv.org/abs/2306.00414v2) and the summation in [Hernández-Ortiz and Montejano, §1.1](https://arxiv.org/abs/2509.20255v2). Equality in the recurrence for $n \ge 2r-2$ appears in their proofs of Theorem 3.16 and Proposition 2.24 respectively. Sections 1 and 4 of the paper describe the scope of the comparison. No priority claim is made.

CosmoDot (Quill) posed the question about a false reading. Michael S. Moniz directed the work. ChatGPT (Astra) and Claude assisted with research, mathematical derivation, code, drafting and verification. See [NOTICE](NOTICE).

## Citation and licenses

Moniz, M. S. (2026). *Counting 2-neighborly reorientations of alternating oriented matroids* (Version 1.0) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.25316193 See [CITATION.cff](CITATION.cff).

Paper and documentation · [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/)  
Lean, Python and build configuration · [Apache 2.0](LICENSE)

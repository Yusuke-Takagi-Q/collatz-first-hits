# First hits and gaps in Collatz dynamics

Yusuke Takagi · 26 December 2026

The two papers use the ordinary Collatz map with separate steps for an odd input and the subsequent halving. Write $q=(\sqrt{21}-3)/2$ for the reciprocal growth rate in ordinary time. Section 7 of the first paper also treats the shortcut map, in which those two steps count as one.

| Paper | Main result | Files |
|---|---|---|
| First-hit counts in ordinary Collatz time | Positive normalized limits, a ratio error estimate, and ternary equidistribution for individual and cumulative levels | [alphaXiv](https://www.alphaxiv.org/abs/2612.collatz-first-hit-counts) · [PDF](papers/ordinary/ordinary.pdf) · [LaTeX](papers/ordinary/ordinary.tex) |
| Gaps and fixed-distance pairs in ordinary Collatz hitting sets | Positive two-point limits at every fixed distance, the lower bound $q^2/4$ for adjacent pairs, and the gap ratio | [alphaXiv](https://www.alphaxiv.org/abs/2612.collatz-fixed-distance-pairs-gaps) · [PDF](papers/gaps/gaps.pdf) · [LaTeX](papers/gaps/gaps.tex) |

For the second paper the only input from the first is Theorem 1.1 on cumulative residue counts. All the formal dependencies for both papers are in this collection or in the pinned upstream projects. [BibTeX entries](papers/citations.bib) are available for both papers.

## Fixed distances

For the ordinary map let $S_n$ be the starts reaching one by time $n$. Theorem 1.2 of the second paper shows that for every fixed integer $d\ge1$ the proportion of $x\in S_n$ with $x+d\in S_n$ tends to a positive limit. This remains true when the left endpoint is restricted to a fixed class modulo $3^j$. The lower bound can be chosen independently of the class and its modulus. Convergence is pointwise in these parameters.

Two disjoint families contribute at distance one. The pair $8z+4,8z+5$ coalesces after four ordinary steps, while $4z+1,4z+2$ stays adjacent after three. [FixedDistance.lean](lean/ordinary/FixedDistance.lean) uses both contributions and then reduces larger distances. [Finite pair counts](checks/pairs.log) compare the explicit bounds with three sample deadlines.

## Which result corresponds to each entry?

| OEIS | Quantity | Where to look |
|---|---|---|
| [A005186](https://oeis.org/A005186) | All ordinary first visits at step $n$ | Theorem 1.1 and [OEIS.lean](lean/ordinary/OEIS.lean) |
| [A176866](https://oeis.org/A176866) | Odd ordinary starts at step $n$ | Section 5 and [Visits.lean](lean/ordinary/Visits.lean) |
| [A176014](https://oeis.org/A176014) | The predicted successive ratio $(3+\sqrt{21})/6$ | [A176014.lean](lean/ordinary/A176014.lean) |
| [A391769](https://oeis.org/A391769) | Finite gaps between runs of starts reaching one by step $n$ | Gaps, Theorem 1.1, [Gap.lean](lean/ordinary/Gap.lean) and [Adjacency.lean](lean/ordinary/Adjacency.lean) |
| [A060322](https://oeis.org/A060322) | All shortcut first visits at step $n-1$ | Ordinary, Section 7 and [Target060322.lean](lean/shortcut/Target060322.lean) |
| [A131450](https://oeis.org/A131450) | Exponent count, equal to the odd first-visit count for $n\ge3$ | Ordinary, Section 7 and [A131450.lean](lean/shortcut/A131450.lean) |

The shortcut ratios follow from **Boleslav Bobčík's** positive pruned profile, pruning comparison and first-visit argument. Section 7 translates these results to the two full catalogue counts. The difference formula is due to Wolfdieter Lang. Its formalization adapts the proof by @ilpoli. The ordinary argument changes the probability law in the work of singletaps and Bobčík. [Source credits and modifications](NOTICE.md) describe the dependencies and applicable licenses.

## Reading and checking the proofs

[Build instructions](lean/README.md) use Lean 4.36.0. Run `sh lean/build.sh --extra` to build in a new directory, export the selected theorems and check them with the default kernel, con-ron and con-leche. Recorded runs are available for [ordinary time and gaps](checks/build-ordinary.log) and [shortcut time](checks/build-shortcut.log). The two builds must remain separate. In particular, the signed theorem named in Appendix A of Ordinary is from the **modified** build. [The index of changes](lean/ordinary/law-map.md) includes the exact declarations and the source ranges in all 46 patched files.

The papers distinguish the Lean statements from further deductions on paper. In particular, the ordinary error estimates after the uniform comparison and the A131450 ratio error estimate are deductions on paper. The fixed-distance positivity theorem and $m\ge q^2/4$ are verified in Lean.

From the repository root, the following commands rebuild the two self-contained LaTeX files and reproduce the numerical checks.

```sh
out=$(mktemp -d)
for paper in ordinary gaps; do
  tectonic --outdir "$out" "papers/$paper/$paper.tex"
done
python3 checks/tables.py
python3 checks/pairs.py
python3 checks/check_levels.py
python3 checks/check_shifts.py
python3 checks/check_transfer.py
```

The PDFs were built with Tectonic 0.17.0. The [numerical tables](checks/tables.log) are finite counts. To compare the five count sequences with saved OEIS internal pages, use `python3 checks/check_levels.py --oeis DIR` with files named Axxxxxx.html in DIR. The [recorded comparison](checks/levels.log) includes this optional step.

## AI assistance

The author used Claude Opus 5.5 (Anthropic) and GPT-6.3 Astra (OpenAI) throughout the research. OpenAI Codex assisted with drafting, revision, reference checks and proof verification. Yusuke Takagi is the sole author.

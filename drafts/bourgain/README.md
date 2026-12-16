# Eight Bourgain problems in Lean

These drafts give precise statements for review alongside proposals to [Left to Solve](https://lefttosolve.com/submit). The sheet numbers come from [Paata Ivanisvili’s Bourgain collection](https://github.com/paatai/bourgain-problems). Each Lean file has one open theorem, `main`, with one intentional `sorry`. All definitions are complete.

| Sheet | Lean draft | Scope and source |
| --- | --- | --- |
| [P175](https://github.com/paatai/bourgain-problems/blob/main/problems/p175-erdos-szemeredi-z-k-fold-version/problem.pdf) | [Integer sum–product](statements/bourgain-p175.lean) | [Bourgain–Chang, §1(ii)](https://arxiv.org/abs/math/0309055). All fixed $k\ge 2$, allowing repetitions. [Erdős 52](https://lefttosolve.com/p/Erdos52.erdos_52) covers $k=2$. |
| [P269](https://github.com/paatai/bourgain-problems/blob/main/problems/p269-mcmullen-s-trace-question-cf-semigroups/problem.pdf) | [Traces with bounded digits](statements/bourgain-p269.lean) | Does some alphabet $\{1,\ldots,H\}$ suffice for all large traces? The [determinant-one convention](https://arxiv.org/abs/1310.7190) uses even words. This version asks only for existence, without a multiplicity estimate. See also [Question 8.1](https://github.com/paatai/bourgain-problems/blob/main/papers/p327-local-global-conjecture-traces.pdf). |
| [P288](https://github.com/paatai/bourgain-problems/blob/main/problems/p288-minimal-spacing-lattice-points-s/problem.pdf) | [Closest points on a sphere](statements/bourgain-p288.lean) | [Bourgain–Sarnak–Rudnick, Conjecture 1.6](https://arxiv.org/abs/1204.0134). Chord distance after normalization for every sufficiently large $n\not\equiv 0,4,7\pmod 8$. All signed, ordered representations count. |
| [P300](https://github.com/paatai/bourgain-problems/blob/main/problems/p300-points-thin-strips-n-points-unit-square-o-every/problem.pdf) | [Occupancy of thin strips](statements/bourgain-p300.lean) | [Varjú, p. 957](https://www.ams.org/notices/202106/rnoti-p942.pdf). An absolute bound on the number of chosen points within distance $1/n$ of any line, including the boundary. |
| [P335](https://github.com/paatai/bourgain-problems/blob/main/problems/p335-sum-free-multiplicative-subgroups-p-q/problem.pdf) | [Additive triples in subgroups](statements/bourgain-p335.lean) | [Alon–Bourgain, §4](https://web.math.princeton.edu/~nalon/PDFS/multip3.pdf#page=12). The upper bound direction over prime fields with exponent $2/3+\varepsilon$. |
| [P339](https://github.com/paatai/bourgain-problems/blob/main/problems/p339-uniform-expansion-sl-p-cayley-graphs/problem.pdf) | [Uniform expansion of Cayley graphs](statements/bourgain-p339.lean) | [Bourgain, Conjecture 4](https://library.slmath.org/books/Book61/files/10bourg.pdf#page=4). All primes and all generating sets of a given size in $\mathrm{SL}_2(\mathbb F_p)$. Each undirected edge crossing a cut counts once. |
| [P376](https://github.com/paatai/bourgain-problems/blob/main/problems/p376-markoff-mod-p-graphs-expanders/problem.pdf) | [Markoff graph expansion](statements/bourgain-p376.lean) | [Bourgain–Gamburd–Sarnak](https://arxiv.org/abs/1505.06411). Vertex expansion under the three Vieta involutions for primes $p\ge 5$, excluding the origin. |
| [P394](https://github.com/paatai/bourgain-problems/blob/main/problems/p394-gaps-between-sums-two-squares-n-eps/problem.pdf) | [Gaps between sums of two squares](statements/bourgain-p394.lean) | [Bourgain–Rudnick–Sarnak, final section](https://arxiv.org/abs/1606.05880). A bound for every $\varepsilon>0$ on every consecutive gap. The upper bound on [Erdős 222](https://lefttosolve.com/p/erdos-222) has exponent $1/4$. |

## Checking the statements

The drafts use Mathlib from the [formal-conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1. From that Lake project, run `lake env lean /path/to/statements/bourgain-p339.lean` for one file. The expected warning identifies the open theorem.

The filenames and namespaces use provisional sheet labels. Once Left to Solve assigns catalog IDs, use those IDs and the corresponding namespaces for the formal statement submissions.

Prepared by artnoage with Codex, including GPT-6.2 Sol, and OpenCode with DeepSeek V4.1 Flash.

# Empty bands in Gaussian samples

Verification companion to Joshua Nunley's paper. A hyperplane through the origin must stay at distance at least $a$ from **every** point of an independent standard Gaussian sample. The paper compares unrestricted search with two restrictions, noise stability and limited adaptive linear access. At small $a$ the numbers of points per dimension differ by a logarithmic factor.

[From the paper to Lean](PROOFS.md) · [Reproduction and trust boundary](VERIFY.md) · [Lean statements](records/Statements.log) · [Dependency paths](records/Routes.log)

## What is proved in Lean

| Claim in the paper | Lean | Status |
|---|---|---|
| Theorem 1, equation (3), unrestricted search | `search_lower`, `search_upper`, `Motion.free_capacity`, `Motion.free_expansion` | Proved. The capacity exists, has the value in the price formula and satisfies the expansion. |
| Theorem 1, equation (4), matrix products | `product_capacity`, `small_margin` | Proved for procedures that use matrix products with a total of $o(d)$ columns. |
| Theorem 1, equation (4), stable procedures | `stable_capacity`, `stable_fail` | Proved, with the value in the price formula. |
| Theorem 1, one procedure for both restrictions | `both_restrictions` | Proved, by procedures without a seed. |
| Theorem 1, equation (4), scalar queries | `query_capacity`, `queries_succeed`, `queries_fail` | Proved for $o(nd)$ adaptive scalar queries with any seed, with the value in the price formula. |
| Theorem 2, number of rounds | `rounds_suffice`, `rounds_fail` | Proved for the band, with rounds of width $w=o(n)$. The procedures are proved to be noise-stable and to use $o(nd)$ scalar queries (`rounds_questions`). |
| Theorem 3, upper bound | `lists_fit`, `lists_both` | Proved. One procedure without a seed is noise-stable, uses $o(d)$ columns, and can use $\log^*(n/w)+O(1)$ rounds. |
| Theorem 3, lower bounds | `lists_fail`, `lists_rounds`, `stable_lists_fail`, `queries_lists_fail`, `exists_nearest` | Proved for matrix products, with the number of rounds for bounded lists. Proved for stable procedures and for $o(nd)$ scalar queries. |
| Theorem 3, unrestricted search | `wide_fit`, `wide_fail`, `wide_nearest` | Proved for frames with any fixed number of columns. |
| Section 2, the restricted region by prices on one schedule | `pricedRegion_eq`, `one_schedule`, `one_sequence` | Proved. This is the one-schedule theorem of the projection-access paper (Theorem 7). |
| Section 2, both regions are weakly compact | `region_compact`, `wide_compact` | Proved for every number of columns. |
| Lemma 4, correction on the frame | `row_correction`, `stable_correction` | Proved, including noise stability. |
| Proposition 5, price formula | `price_formula`, `Motion.free_price` | Proved for the restricted model and for unrestricted search. |
| Section 5, the constant $\mathfrak m$ | `horizonMass_tendsto`, `limitMass_ge`, `peak_tendsto` | Proved, with $1/36\le\mathfrak m\le8$. |
| Proposition 6, finite bounds | `horizon_error`, `grid_bounds` | Proved. |

No theorem of another paper enters as a hypothesis. The paper defines the restricted region $\mathcal L_r(u)$ of Section 2 by prices on one schedule, `pricedRegion` in Lean. The statements about it use `Access.region`, the closure in quadratic distance of the output laws of delayed displacements, as in Theorem 1 of the projection-access paper. `pricedRegion_eq` proves that the two are equal. The proofs for matrix products and stable procedures use the theorems of the [projection-access](https://github.com/joshnunley/projection-access) development. Those for unrestricted search use the [gaussian-projection-pursuit](https://github.com/joshnunley/gaussian-projection-pursuit) development. The verifier builds both from source. The proofs for scalar queries replace the queries by matrix products, with the simulation theorem of [Zhang and Sun](https://arxiv.org/abs/2612.24697). Its Lean proof comes from the [multiclass-margins](https://github.com/joshnunley/multiclass-margins) development, and 16 of the modules here are copies from there.

## Getting started

For a quick inventory and consistency check with Python 3, run `python3 -B verify.py --records`. This reads saved outputs without invoking Lean. For a fresh verification with the pinned Lean 4.33.1 and Mathlib environment, run the following from the repository root.

~~~sh
lake exe cache get
python3 -B verify.py
~~~

The verifier compiles the needed modules of the two companion developments and the modules of this paper in a new temporary directory. It checks every project declaration for extra axioms, compares the displayed statements and proof dependencies, runs Lean's kernel replay on each module of this paper and tests that intentionally damaged proofs and records are rejected. The [guide](VERIFY.md) describes the dependency cache used for the archived run.

## Where computation enters

No external calculation supplies a premise of a Lean theorem. Proposition 6 encloses the constant $\mathfrak m$ by a finite calculation, and Lean proves the enclosure. Neither the paper nor this tree carries out that calculation. The files in [records](records) are outputs from proof checking.

Joshua Nunley directed this work. OpenAI Codex (GPT-6) contributed extensively to the mathematics, Lean proofs, verification programs and documentation. Claude (Anthropic) formalized the results in Lean (145 of 151 modules), working from the written proofs by Codex, which also wrote the remaining modules. For the simulation theorem of Zhang and Sun, Claude found and formalized a different proof.

# Empty bands in Gaussian samples

Verification companion to Joshua Nunley's paper. A hyperplane through the origin must stay at distance at least $a$ from **every** point of an independent standard Gaussian sample. The paper compares unrestricted search with two restrictions, noise stability and limited adaptive linear access. At small $a$ the numbers of points per dimension differ by a logarithmic factor.

[From the paper to Lean](PROOFS.md) · [Reproduction and trust boundary](VERIFY.md) · [Lean statements](records/Statements.log) · [Dependency paths](records/Routes.log)

## What is proved in Lean

| Claim in the paper | Lean | Status |
|---|---|---|
| Theorem 1, equation (3), unrestricted search | `search_lower`, `search_upper`, `search_capacity` | Proved for any number that is the capacity. That the capacity exists is an input from the projection pursuit paper. |
| Theorem 1, equation (4), matrix products | `product_capacity`, `small_margin` | Proved for procedures that use matrix products with a total of $o(d)$ columns. |
| Theorem 1, equation (4), stable procedures | `stable_capacity`, `stable_fail`, `stable_succeed` | Proved from the two facts about stable procedures that the paper takes from the projection-access paper. The hypothesis `StableRegion` states them. |
| Theorem 1, equation (4), scalar queries | `confined_fail`, `product_capacity` | Success below the capacity is proved, by matrix products. Failure above it follows from the confinement theorem of the projection-access paper, which is a hypothesis of `confined_fail`. |
| Theorem 2, number of rounds | `rounds_suffice`, `rounds_fail` | Proved for the band, with rounds of width $w=o(n)$. The noise stability of the procedures is not proved. |
| Theorem 3, matrix products | `lists_fit`, `lists_fail`, `lists_rounds`, `exists_nearest` | Proved, with $\log^*(n/w)+O(1)$ rounds and the converse. The noise stability of these procedures is not proved. |
| Theorem 3, stable procedures | `stable_lists_fit`, `stable_lists_fail` | Both bounds are proved from the two facts in `StableRegion`. |
| Theorem 3, unrestricted search | `search_fit`, `search_apart` | Proved from two facts of the projection pursuit paper that the statements display as hypotheses. |
| Lemma 4, correction on the frame | `row_correction`, `stable_correction` | Proved, including noise stability. |
| Proposition 5, price formula | `price_formula` | Proved for the restricted model. |
| Section 5, the constant $\mathfrak m$ | `horizonMass_tendsto`, `limitMass_ge`, `peak_tendsto` | Proved, with $1/36\le\mathfrak m\le8$. |
| Proposition 6, finite bounds | `horizon_error`, `grid_bounds` | Proved. |

The table names every hypothesis that stands for a theorem of another paper. All of them appear in the displayed statements. The proofs for matrix products use the theorems of the [projection-access](https://github.com/joshnunley/projection-access) development, which the verifier builds from source.

## Getting started

For a quick inventory and consistency check with Python 3, run `python3 -B verify.py --records`. This reads saved outputs without invoking Lean. For a fresh verification with the pinned Lean 4.33.1 and Mathlib environment, run the following from the repository root.

~~~sh
lake exe cache get
python3 -B verify.py
~~~

The verifier compiles the projection-access modules and the modules of this paper in a new temporary directory. It checks every project declaration for extra axioms, compares the displayed statements and proof dependencies, runs Lean's kernel replay on each module of this paper and tests that intentionally damaged proofs and records are rejected. The [guide](VERIFY.md) describes the dependency cache used for the archived run.

## Where computation enters

No external calculation supplies a premise of a Lean theorem. Proposition 6 encloses the constant $\mathfrak m$ by a finite calculation, and Lean proves the enclosure. Neither the paper nor this tree carries out that calculation. The files in [records](records) are outputs from proof checking.

Joshua Nunley directed this work. OpenAI Codex (GPT-6) contributed extensively to the mathematics, Lean proofs, verification programs and documentation.

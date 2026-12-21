# Empty bands in Gaussian samples

Verification companion to Joshua Nunley's paper. A hyperplane through the origin must stay at distance at least $a$ from **every** point of an independent standard Gaussian sample. The paper compares unrestricted fitting with two restrictions, noise stability and limited adaptive linear access. At small $a$ the numbers of points per dimension differ by a logarithmic factor.

[Mathematical guide](PROOFS.md) · [Reproduction and trust boundary](VERIFY.md) · [Lean statements](records/Statements.log) · [Dependency paths](records/Routes.log)

The main probability and asymptotic results have written proofs. The Lean files establish parts of those proofs. The strongest conclusions here include a bound on the integral lost at each price change, survival of a positive mass along the dyadic schedule, a conditional two-sided estimate for the limiting mass, and exact matrix identities for the correction procedure. They do not formalize the capacity theorems in full.

## Getting started

For a quick inventory and consistency check with Python 3, run `python3 -B verify.py --records`. This reads saved outputs without invoking Lean. For a fresh verification with the pinned Lean 4.33.1 and Mathlib environment, run the following from the repository root.

~~~sh
lake exe cache get
python3 -B verify.py
~~~

The verifier compiles the project in a new temporary directory. It checks every project declaration for extra axioms, compares the displayed statements and proof dependencies, runs Lean's kernel replay on each proof module and tests that intentionally damaged proofs and records are rejected. The [guide](VERIFY.md) describes the dependency cache used for the archived run.

## Where computation enters

No external calculation supplies a premise of a Lean theorem. The paper specifies a finite approximation to a variational constant and proves an error bound. Neither the paper nor this tree evaluates the limiting constant numerically. In particular, `finite_grid` is a theorem about profiles with specified bounds. It does not read a grid of computed values. The files in [records](records) are outputs from proof checking.

Joshua Nunley directed this work. OpenAI Codex (GPT-6) contributed extensively to the mathematics, Lean proofs, verification programs and documentation.

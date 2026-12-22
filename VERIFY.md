# Reproducing the checks

Use Python 3.9 or later, Git, Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and ten package revisions. One of the packages is [projection-access](https://github.com/joshnunley/projection-access), which has the theorems on matrix products used here. The Python entry point uses only the standard library. Run from a clean checkout.

~~~sh
lake exe cache get
python3 -B verify.py
~~~

The default package root is `.lake/packages`. A matching existing set of packages can be specified with `--packages /path/to/packages`. The compiler, `leanchecker` and Git must be on the command path. Elan selects the pinned toolchain in the project. The script checks the compiler version and all ten package HEADs, and that the Lean files of projection-access have no local changes. The bytes in the local Mathlib cache are a separate assumption. The archived run used prebuilt Mathlib libraries, a node-local copy that was compared byte by byte with the installed ones, given with `--binary-mirror`. A first installation with network downloads was not tested in the archived run. `--jobs` sets the number of parallel Lean processes. Each may need several gigabytes of memory.

## Evidence

* `python3 -B verify.py --records` checks the [manifest](SHA256SUMS), module inventory and archived reports, then exercises six corrupted reports. It skips compilation.
* A full run first builds the needed modules of projection-access from source. It then builds each of the [modules](lean/modules.txt) of this paper with warnings treated as errors. It uses a new temporary directory and never relies on prior project objects.
* [Inspect](checks/Inspect.lean) enumerates all constants of the modules of this paper, including generated ones, and rejects project axioms. From these constants it follows every reference through projection-access and Mathlib, and permits only propositional extensionality, classical choice and quotient soundness among the axioms that are reached. [Inspection record](records/Inspect.log).
* [Statements](checks/Statements.lean) displays every theorem and definition and its axiom dependencies. Auxiliary results are declared as `lemma` and appear only in the inspection. [Statement record](records/Statements.log). The verifier checks the expected names and compares the new display to the record, ignoring whitespace.
* [Routes](checks/Routes.lean) follows constants referenced inside proof bodies. It checks that twenty endpoints use the specified results and do not use others. [Route record](records/Routes.log). This is a reference test.
* Lean's own `leanchecker -v` replays the declarations of each module of this paper against its imports, one process for each module. [Replay record](records/Kernel.log). This uses the same kernel and trusts the imported objects.
* Seven temporary copies change the price identity, the expected survivor count, the required frame length, the threshold in the price formula, the constant in the small margin limit, the side of the capacity on which few rounds suffice or the side of the least distance on which lists can be matched. Each must fail compilation. A further fixture adds an unused axiom and must fail the inspection. No project source is edited by these checks.

The main check is successful when the verifier exits with status zero and ends with `PASS rebuilt statement and route comparison`. The developer option `--save NEW_DIRECTORY` generates candidate records and bypasses the old manifest and record comparison. It is not a release check.

Whether the Lean statements say what the paper means is not something the verifier can check. [PROOFS.md](PROOFS.md) describes the correspondence and lists what is not proved. Comparing hashes detects changes relative to a trusted copy of the manifest. It does not authenticate the source of the distribution.

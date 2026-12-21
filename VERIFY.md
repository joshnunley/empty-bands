# Reproducing the checks

Use Python 3.9 or later, Git, Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the nine package revisions. The Python entry point uses only the standard library. Run from a clean checkout.

~~~sh
lake exe cache get
python3 -B verify.py
~~~

The default package root is `.lake/packages`. A matching existing cache can be specified with `--packages /path/to/packages`. The compiler, `leanchecker` and Git must be on the command path. Elan selects the pinned toolchain in the project. The script checks the compiler version and all nine package HEADs. Package revisions and bytes in the local binary cache are separate assumptions. The archived run used prebuilt dependencies and an offline merged mirror in a temporary directory with `--binary-mirror`. Use that option only for an independently checked mirror. A first installation with network downloads was not tested in the archived run.

## Evidence

* `python3 -B verify.py --records` checks the [manifest](SHA256SUMS), module inventory and archived reports, then exercises five corrupted reports. It skips compilation.
* A full run also builds each of the twelve [modules](lean/modules.txt) with warnings treated as errors. It overrides the project search path, puts the new objects first and never relies on prior project objects. After the joint imports it runs the three files in [checks](checks).
* [Inspect](checks/Inspect.lean) enumerates all project constants, including generated ones, rejects project axioms and permits only propositional extensionality, classical choice and quotient soundness in their axiom dependencies. [Inspection record](records/Inspect.log).
* [Statements](checks/Statements.lean) displays every named statement or definition and its axiom dependencies. [Statement record](records/Statements.log). The verifier checks the expected names and compares the new display to the record, ignoring whitespace.
* [Routes](checks/Routes.lean) follows constants referenced inside proof bodies. It checks that nine endpoints actually use the specified lemmas and do not use an independent downstream limit. [Route record](records/Routes.log). This is a reference test. It does not show that each assumption follows from the intended Gaussian model.
* Lean's own `leanchecker -v` replays the declarations of all twelve modules against their imports. [Replay record](records/Kernel.log). This uses the same kernel and trusts imported Mathlib objects.
* Three temporary copies change the price identity, the expected survivor count or the required frame length. Each must fail compilation. A fourth fixture adds an unused axiom and must fail the whole-module inspection. No project source is edited by these checks.

The main check is successful when the verifier exits with status zero and ends with `PASS rebuilt statement and route comparison`. The developer option `--save NEW_DIRECTORY` generates candidate records and bypasses the old manifest and record comparison. It is not a release check.

All mathematical hypotheses that come from outside these modules are described in [PROOFS.md](PROOFS.md). Comparing hashes detects changes relative to a trusted copy of the manifest. It does not authenticate the source of the distribution.

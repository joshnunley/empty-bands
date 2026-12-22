"""Rebuild the proofs in an empty directory and audit the declarations."""
import argparse
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
AUDIT = ROOT / "checks"
RECORDS = ROOT / "records"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
COMMITS = {"ProjectionAccess": "56cf4b7", "ProjectionPursuit": "4e9fbd6"}
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BINARY = {"mathlib", "Qq", "aesop", "batteries", "plausible", "proofwidgets",
          "LeanSearchClient", "importGraph", "Cli"}
# Some module names of the two companion libraries agree. The modules of the second one are therefore
# copied with this prefix, and only their import lines change.
PREFIX = "Pursuit"
TRUST = {"propext", "Classical.choice", "Quot.sound"}
LOGS = ["Statements", "Routes", "Inspect", "Kernel"]
ROUTES = 47


def need(test, reason):
    if not test:
        raise ValueError(reason)


def command(args, cwd=ROOT, env=None, fails=False):
    p = subprocess.run(list(map(str, args)), cwd=str(cwd), env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, universal_newlines=True)
    if (p.returncode != 0) != fails:
        raise RuntimeError("Unexpected status for " + str(args) + "\n" + p.stdout[-4000:])
    return p.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def listing():
    paths = [p for folder in (LEAN, AUDIT, RECORDS) for p in folder.rglob("*") if p.is_file()]
    paths += [ROOT/name for name in ["lakefile.toml", "lean-toolchain", "lake-manifest.json",
                                     "verify.py", "README.md", "PROOFS.md", "VERIFY.md", ".gitignore"]]
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in paths}


def check_files():
    seen = {}
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        value, name = line.split("  ", 1)
        need(name not in seen, "Duplicate path " + name)
        seen[name] = value
    need(listing() == seen, "Unexpected file or byte change in the declared inventory")
    print("Matched", len(seen), "file digests", flush=True)


def pins():
    data = json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
    need(len(data) == 11 and {p["name"] for p in data} == BINARY | set(COMMITS), "Wrong dependency set")
    need((ROOT/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Lean pin")
    deps = {p["name"]: p["rev"] for p in data if p["type"] == "git"}
    need(len(deps) == 11 and deps["mathlib"] == PIN, "Unexpected Mathlib pin")
    for name, commit in COMMITS.items():
        need(deps[name].startswith(commit), "Unexpected pin for " + name)
    return deps


def imports(text):
    return re.findall(r"^import (\S+)", text, re.M)


def declared(text):
    """The displayed theorems and definitions of a module, with their namespaces."""
    found, scopes = [], []
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        if start := re.match(r"(?:noncomputable )?section\b|namespace (\S+)", line):
            scopes.append(start[1])
        elif re.match(r"end\b", line):
            need(scopes, "Unmatched end")
            scopes.pop()
        elif item := re.match(r"(?:@\[[^\]]*\] )?(?:theorem|def|structure|abbrev) ([^\s:({\[]+)",
                              line):
            found.append(".".join([s for s in scopes if s] + [item[1]]))
    return found


def inventory():
    order = (LEAN/"modules.txt").read_text().splitlines()
    main, seen, outside = [], set(), set()
    for name in order:
        need(re.fullmatch("[A-Z][a-zA-Z]+", name) and name not in seen, "Invalid module")
        text = (LEAN/(name+".lean")).read_text()
        need(not re.search(r"\b(axiom|admit|sorry|sorryAx|unsafe|native_decide|run_cmd|extern)\b",
                           text), "Unexpected proof primitive in " + name)
        for module in imports(text):
            need(module not in order or module in seen, "Wrong order " + module)
            if module not in seen and not module.startswith("Mathlib."):
                outside.add(module)
        seen.add(name)
        main += declared(text)
    need(seen == {p.stem for p in LEAN.glob("*.lean")}, "Module list")
    need(len(main) == len(set(main)), "Repeated name")
    text = (AUDIT/"Statements.lean").read_text()
    for pattern in [r"^#print axioms (\S+)", r"^#(?:check @|print (?!axioms ))(\S+)"]:
        need(re.findall(pattern, text, re.M) == main, "Missing statement or report")
    return order, main, outside


def reports(order, main, logs):
    entries = re.findall(r"^'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                         logs["Statements"], re.M)
    need([n for n, _ in entries] == main, "Dependency report inventory differs")
    for n, dep in entries:
        need(not dep or set(re.split(r",\s*", dep)) <= TRUST, "Unexpected dependency for " + n)
    text = logs["Inspect"]
    files = re.findall(r"^MODULE (\w+) (\d+)$", text, re.M)
    need(len(files) == len(order) and {n for n, _ in files} == set(order), "Inspection modules")
    found = re.findall(r"^CHECK (\w+) (\w+) (\S.*)$", text, re.M)
    need({n for _, _, n in found} >= set(main), "Partial inspection")
    for mod, count in files:
        need(sum(m == mod for m, _, _ in found) == int(count), "Incomplete module " + mod)
    axioms = re.findall(r"^AXIOMS (.*)$", text, re.M)
    need(len(axioms) == 1 and set(axioms[0].split()) <= TRUST, "Unexpected axiom")
    need(f"PASS {len(order)} modules, {len(found)} entries" in text, "Missing inspection summary")
    need("Proof dependency routes passed." in logs["Routes"] and
         len(re.findall(r"reaches \d+ project constants", logs["Routes"])) == ROUTES,
         "Missing proof path checks")
    seen = re.findall(r"^replaying (\w+)$", logs["Kernel"], re.M)
    need(len(seen) == len(order) and set(order) == set(seen), "Incomplete kernel replay")
    print("PASS", len(order), "modules,", len(main), "displayed theorems and definitions,",
          len(found), "entries including lemmas and generated ones,", ROUTES, "dependency checks",
          flush=True)


def reject_records(order, main, logs):
    for kind, old, new in [
            ("Statements", "'Band.harmonic'", "'Band.badName'"),
            ("Statements", "propext", "unusedAxiom"),
            ("Routes", "Proof dependency routes passed.", ""),
            ("Kernel", "replaying Prices", "replaying Dyadic"),
            ("Inspect", "AXIOMS ", "AXIOMS sorryAx "),
            ("Inspect", "CHECK ", "MISSING ")]:
        item = dict(logs)
        item[kind] = logs[kind].replace(old, new, 1)
        need(item != logs, "Stale rejection fixture")
        try:
            reports(order, main, item)
        except ValueError:
            continue
        raise RuntimeError("Accepted corrupted " + kind)
    print("Rejected six damaged reports", flush=True)


def environment(packages, out, binary):
    need(shutil.which("leanchecker"), "leanchecker is not on the command path")
    version = command(["lean", "--version"]).strip()
    need("version 4.33.1," in version and VERSION in version, "Wrong Lean binary")
    print(version, flush=True)
    paths = []
    for name, pin in sorted(pins().items()):
        root = packages/name
        git = ["git", "--no-optional-locks"]
        need(command(git+["rev-parse", "HEAD"], cwd=root).strip() == pin, "Wrong revision for "+name)
        if name in COMMITS:
            need(not command(git+["status", "--porcelain", "--", "lean"], cwd=root).strip(),
                 "Changed files in " + name)
            continue
        path = root/".lake"/"build"/"lib"/"lean"
        if path.is_dir():
            paths.append(str(path))
    if binary:
        # An independently checked copy of the prebuilt libraries may replace these directories.
        paths = [str(Path(p).resolve()) for p in binary.split(os.pathsep)]
    need(any((Path(p)/"Mathlib").is_dir() for p in paths), "Mathlib cache missing")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] + paths))
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
    print("Eleven dependency HEADs match. Prebuilt Mathlib imports are trusted.", flush=True)
    return env


def closure(folder, roots):
    """The modules of a companion library that are needed, with their imports."""
    deps, todo = {}, sorted(roots)
    while todo:
        name = todo.pop()
        if name not in deps:
            path = folder/(name+".lean")
            need(path.is_file(), "Unknown import " + name)
            deps[name] = [m for m in imports(path.read_text()) if not m.startswith("Mathlib.")]
            todo += deps[name]
    return deps


def copied(folder, roots, out):
    """Copy the needed modules of the projection pursuit library under their new names."""
    deps = closure(folder, [n[len(PREFIX):] for n in roots])
    for name in deps:
        text = re.sub(r"^import (\S+)", lambda m: "import " + (PREFIX if m[1] in deps else "") + m[1],
                      (folder/(name+".lean")).read_text(), flags=re.M)
        (out/(PREFIX+name+".lean")).write_text(text)
    return {PREFIX+name: [PREFIX+m for m in more] for name, more in deps.items()}


def compile_all(folder, deps, out, env, jobs):
    """Compile modules in parallel, each after its imports. Every diagnostic is an error, except the
    axiom reports printed by the companion libraries."""
    done, running, waiting = set(), {}, dict(deps)
    known = set(deps)

    def one(name):
        return command(["lean", "-DwarningAsError=true", "-o", out/(name+".olean"), name+".lean"],
                       folder, env)

    with ThreadPoolExecutor(jobs) as pool:
        while waiting or running:
            for name in sorted(waiting):
                if all(m in done for m in waiting[name] if m in known) and len(running) < jobs:
                    running[pool.submit(one, name)] = name
                    del waiting[name]
            need(running, "Import cycle")
            for task in wait(running, return_when=FIRST_COMPLETED)[0]:
                name = running.pop(task)
                for dep in re.findall(r"depends on axioms: \[([^\]]*)\]", task.result()):
                    need(set(re.split(r",\s*", dep)) <= TRUST, "Unexpected axiom in " + name)
                need(folder != LEAN or not task.result().strip(), "Diagnostic in " + name)
                done.add(name)
                print("Checked", name, flush=True)


def negative_build(out, env):
    # Each of these edits leaves the module imports intact and alters a proof obligation.
    for mod, old, new in [
            ("Prices", "p * x ^ 2 =", "2 * p * x ^ 2 ="),
            ("Survival", "2*n*q ≤ N*prob", "3*n*q ≤ N*prob"),
            ("Geometry", "s^2+t^2 = 1", "s^2+t^2 = 2"),
            ("Success", "↔ peak (1 / a ^ 2) ≤ u ^ 2", "↔ peak (1 / a ^ 2) < u ^ 2"),
            ("SmallMargin", "(𝓝 (2 / limitMass)) :=", "(𝓝 (1 / limitMass)) :="),
            ("BandRounds", "(hcap : α < 1 / peak (1 / a ^ 2))\n    {n d w",
             "(hcap : 1 / peak (1 / a ^ 2) < α)\n    {n d w"),
            ("Bounded", "(hc : ⨅ μ ∈ region r u, Winf μ ν < ENNReal.ofReal c)",
             "(hc : ENNReal.ofReal c < ⨅ μ ∈ region r u, Winf μ ν)"),
            ("QueryCapacity", "(hu : u ^ 2 < peak (1 / a ^ 2))", "(hu : peak (1 / a ^ 2) < u ^ 2)")]:
        orig = (LEAN/(mod+".lean")).read_text()
        need(orig.count(old) == 1, "Stale mutation for " + mod)
        wrong = out/"Wrong.lean"
        wrong.write_text(orig.replace(old, new))
        log = command(["lean", "-DwarningAsError=true", wrong.name], out, env, True)
        need("error" in log and ("failed" in log or "unsolved goals" in log or
             "mismatch" in log or "occurrence" in log) and "unknown module" not in log,
             "Inconclusive negative test\n" + log)
        print("Rejected changed theorem in", mod, flush=True)
    source = out/"Fault.lean"
    source.write_text("axiom unsupported : False\n")
    command(["lean", "-o", "Fault.olean", source.name], out, env)
    probe = (AUDIT/"Inspect.lean").read_text()
    check = out/"Rejected.lean"
    check.write_text("import Fault\n" + probe.replace("\x60HeatDrop,", "\x60Fault,", 1))
    log = command(["lean", check.name], out, env, True)
    need("Project axiom unsupported" in log, "Missing project axiom detection\n" + log)
    print("Rejected a new unused axiom", flush=True)


def rebuild(args, order, main, outside):
    with tempfile.TemporaryDirectory(prefix="bands-") as tmp:
        out = Path(tmp)
        packages = args.packages.resolve()
        env = environment(packages, out, args.binary_mirror)
        pursuit = {n for n in outside if re.match(PREFIX+"[A-Z]", n)}
        folder, copies = packages/"ProjectionAccess"/"lean", out/"copies"
        copies.mkdir()
        deps = closure(folder, outside-pursuit)
        more = copied(packages/"ProjectionPursuit"/"lean", pursuit, copies)
        need(not set(deps) & set(order) and not set(more) & (set(deps) | set(order)),
             "Module name used twice")
        print("Building", len(deps), "modules of projection-access", flush=True)
        compile_all(folder, deps, out, env, args.jobs)
        print("Building", len(more), "modules of gaussian-projection-pursuit", flush=True)
        compile_all(copies, more, out, env, args.jobs)
        print("Building", len(order), "modules of this paper", flush=True)
        compile_all(LEAN, {n: imports((LEAN/(n+".lean")).read_text()) for n in order}, out, env,
                    args.jobs)
        logs = {}
        for name in ["Inspect", "Routes", "Statements"]:
            s = command(["lean", "-DwarningAsError=true", name+".lean"], AUDIT, env)
            need("warning:" not in s and "error:" not in s, "Diagnostics in " + name)
            logs[name] = s
        print("Replaying", len(order), "modules", flush=True)
        # One process for each module, so that memory is returned after each replay.
        with ThreadPoolExecutor(max(1, args.jobs//2)) as pool:
            logs["Kernel"] = "".join(pool.map(
                lambda name: command(["leanchecker", "-v", name], out, env), order))
        reports(order, main, logs)
        reject_records(order, main, logs)
        negative_build(out, env)
        if args.save:
            args.save.mkdir(exist_ok=False)
            for name, data in logs.items():
                (args.save/(name+".log")).write_text(data)
            print("Saved candidate records")
        else:
            for name in ["Statements", "Routes"]:
                need(logs[name].split() == (RECORDS/(name+".log")).read_text().split(),
                     "Changed statements or routes in " + name)
            print("PASS rebuilt statement and route comparison")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--records", action="store_true", help="Only inspect existing records")
    p.add_argument("--packages", type=Path, default=ROOT/".lake"/"packages")
    p.add_argument("--jobs", type=int, default=4, help="Number of parallel Lean processes")
    p.add_argument("--binary-mirror", help="Previously checked copy of the prebuilt libraries, "
                   "one or more directories separated like PATH")
    p.add_argument("--save", type=Path, help="Developer mode to generate records in a new directory")
    p.add_argument("--list", action="store_true", help="Print the digests in the format of SHA256SUMS")
    args = p.parse_args()
    if args.list:
        for name, value in sorted(listing().items()):
            print(value + "  " + name)
        return
    need(not(args.records and args.save), "Conflicting options")
    pins()
    order, names, outside = inventory()
    if not args.save:
        check_files()
        logs = {n: (RECORDS/(n+".log")).read_text() for n in LOGS}
        reports(order, names, logs)
        reject_records(order, names, logs)
    if args.records:
        print("Stored records only. No fresh Lean checks.")
    else:
        rebuild(args, order, names, outside)


if __name__ == "__main__":
    main()

"""Rebuild the private proof tree in an empty directory and audit the declarations."""
import argparse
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
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DEPS = {"mathlib", "Qq", "aesop", "batteries", "plausible", "proofwidgets",
        "LeanSearchClient", "importGraph", "Cli"}
TRUST = {"propext", "Classical.choice", "Quot.sound"}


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


def check_files():
    paths = [p for folder in (LEAN, AUDIT, RECORDS) for p in folder.rglob("*") if p.is_file()]
    paths += [ROOT/name for name in ["lakefile.toml", "lean-toolchain", "lake-manifest.json",
                                     "verify.py", "README.md", "PROOFS.md", "VERIFY.md", ".gitignore"]]
    expected = {str(f.relative_to(ROOT)): digest(f) for f in paths}
    seen = {}
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        value, name = line.split("  ", 1)
        need(name not in seen, "Duplicate path " + name)
        seen[name] = value
    need(expected == seen, "Unexpected file or byte change in the declared inventory")
    print("Matched", len(seen), "file digests", flush=True)


def pins():
    data = json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
    need(len(data) == 9 and {p["name"] for p in data} == DEPS, "Wrong dependency set")
    need((ROOT/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Lean pin")
    deps = {p["name"]:p["rev"] for p in data if p["type"] == "git"}
    need(len(deps) == 9 and deps["mathlib"] == PIN, "Unexpected Mathlib pin")
    return deps


def inventory():
    order = (LEAN/"modules.txt").read_text().splitlines()
    names = []
    seen = set()
    for name in order:
        need(re.fullmatch("[A-Z][a-zA-Z]+",name) and name not in seen, "Invalid module")
        text = (LEAN/(name+".lean")).read_text()
        need(not re.search(r"\b(axiom|admit|sorry|sorryAx|unsafe|native_decide|run_cmd|extern)\b",
                           text), "Unexpected proof primitive in " + name)
        for module in re.findall(r"^import (\S+)",text,re.M):
            need(module.startswith("Mathlib.") or module in seen, "Wrong order " + module)
        seen.add(name)
        names += re.findall(r"^(?:theorem|inductive|structure|abbrev|def) (\w+)",text,re.M)
    need(len(seen) == 12 and seen == {p.stem for p in LEAN.glob("*.lean")}, "Module list")
    expected = ["Band."+s for s in names]
    need(len(expected) == len(set(expected)) == 72, "Public declaration inventory")
    statements = (AUDIT/"Statements.lean").read_text()
    for pattern in [r"^#print axioms (\S+)", r"^#(?:check|print) (Band\.\w+)"]:
        need(re.findall(pattern,statements,re.M) == expected, "Missing statement or report")
    return order, expected


def reports(order, names, logs):
    text = logs["Statements"]
    entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                         text,re.M)
    need([n for n,_ in entries] == names,"Dependency report inventory differs")
    for n,dep in entries:
        need(not dep or set(dep.split(", ")) <= TRUST, "Unexpected dependency for "+n)
    text = logs["Inspect"]
    files = re.findall(r"^MODULE (\w+) (\d+)$",text,re.M)
    need(len(files) == len(order) and {n for n,_ in files} == set(order),"Inspection modules")
    found = re.findall(r"^CHECK (\w+) (\w+) (\S+) \|(.*)$",text,re.M)
    need(len(found) == sum(int(k) for _,k in files) and
         {s for _,_,s,_ in found} >= set(names), "Partial inspection")
    for mod, count in files:
        need(sum(m==mod for m,_,_,_ in found)==int(count),"Incomplete module "+mod)
    for _,_,n,deps in found:
        need(set(deps.split()) <= TRUST, "Found unexpected axiom for "+n)
    need("PASS 12 modules" in text, "Missing inspection summary")
    need("Proof dependency routes passed." in logs["Routes"] and
         logs["Routes"].count("reaches ") == 9, "Missing proof path checks")
    seen = re.findall(r"^replaying (\w+)$",logs["Kernel"],re.M)
    need(len(seen)==len(order) and set(order)==set(seen),"Incomplete kernel replay")
    print("PASS",len(order),"modules,", len(names),"explicit declarations,",
          len(found),"entries including generated ones, 9 dependency checks",flush=True)


def environment(packages, out, binary):
    version = command(["lean","--version"]).strip()
    need("version 4.33.1," in version and VERSION in version, "Wrong Lean binary")
    print(version,flush=True)
    paths = []
    for name, pin in sorted(pins().items()):
        root = packages/name
        got = command(["git","--no-optional-locks","rev-parse","HEAD"],cwd=root).strip()
        need(got == pin, "Wrong revision for "+name)
        path = root/".lake"/"build"/"lib"/"lean"
        if path.is_dir():
            paths.append(str(path))
    if binary:
        # A merged, previously verified offline cache may replace these directories.
        paths = [str(binary.resolve())]
    need(any((Path(p)/"Mathlib").is_dir() for p in paths), "Mathlib cache missing")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out)] + paths))
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
    print("Nine dependency HEADs match. Prebuilt imports are trusted.",flush=True)
    return env


def reject_records(order,names,logs):
    bad = []
    for kind, old, new in [
        ("Statements","'Band.harmonic'","'Band.badName'"),
        ("Statements","propext","unusedAxiom"),
        ("Routes","Proof dependency routes passed.",""),
        ("Kernel","replaying Prices","replaying Dyadic"),
        ("Inspect","CHECK ","MISSING ")]:
        item = dict(logs)
        item[kind] = logs[kind].replace(old,new,1)
        need(item != logs, "Stale rejection fixture")
        try:
            reports(order,names,item)
        except ValueError as error:
            bad.append(str(error))
        else:
            raise ValueError("Accepted corrupted " + kind)
    print("Rejected five damaged reports",flush=True)


def negative_build(out,env):
    # Each of these edits leaves the module imports intact and alters a proof obligation.
    for mod,old,new in [
        ("Prices","p * x ^ 2 =","2 * p * x ^ 2 ="),
        ("Survival","2*n*q ≤ N*prob","3*n*q ≤ N*prob"),
        ("Geometry","s^2+t^2 = 1","s^2+t^2 = 2")]:
        orig = (LEAN/(mod+".lean")).read_text()
        need(orig.count(old)==1,"Stale mutation for "+mod)
        wrong = out/"Wrong.lean"
        wrong.write_text(orig.replace(old,new))
        log = command(["lean","-DwarningAsError=true",wrong.name],out,env,True)
        need("error" in log and ("failed" in log or "unsolved goals" in log or
             "mismatch" in log or "occurrence" in log) and "unknown module" not in log,
             "Inconclusive negative test\n"+log)
        print("Rejected changed theorem in",mod,flush=True)
    source = out/"Fault.lean"
    source.write_text("axiom unsupported : False\n")
    command(["lean","-o","Fault.olean",source.name],out,env)
    probe = (AUDIT/"Inspect.lean").read_text()
    check = out/"Rejected.lean"
    check.write_text("import Fault\n"+probe.replace("\x60Prices,","\x60Fault,",1))
    log = command(["lean",check.name],out,env,True)
    need("Project axiom unsupported" in log,"Missing project axiom detection\n"+log)
    print("Rejected a new unused axiom",flush=True)


def rebuild(args, order, names):
    with tempfile.TemporaryDirectory(prefix="bands-") as tmp:
        out = Path(tmp)
        env = environment(args.packages.resolve(), out, args.binary_mirror)
        for name in order:
            print("Checking",name,flush=True)
            s = command(["lean","-DwarningAsError=true","-o",out/(name+".olean"),name+".lean"],
                        LEAN,env)
            need(not s.strip(),"Unexpected diagnostic "+s)
        logs = {}
        for name in ["Inspect","Routes","Statements"]:
            s=command(["lean","-DwarningAsError=true",name+".lean"],AUDIT,env)
            need("warning:" not in s and "error:" not in s,"Diagnostics in "+name)
            logs[name]=s
        logs["Kernel"]=command(["leanchecker","-v"]+order,out,env)
        reports(order,names,logs)
        reject_records(order,names,logs)
        negative_build(out,env)
        if args.save:
            args.save.mkdir(exist_ok=False)
            for name, data in logs.items():
                (args.save/(name+".log")).write_text(data)
        else:
            for name in ["Statements","Routes"]:
                need(logs[name].split()==(RECORDS/(name+".log")).read_text().split(),
                     "Changed statements or routes in "+name)
            print("PASS rebuilt statement and route comparison")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--records",action="store_true",help="Only inspect existing records")
    p.add_argument("--packages",type=Path,default=ROOT/".lake"/"packages")
    p.add_argument("--binary-mirror",type=Path,help="Previously checked merged offline cache")
    p.add_argument("--save",type=Path,help="Developer mode to generate records in a new directory")
    args=p.parse_args()
    need(not(args.records and args.save),"Conflicting options")
    pins()
    order,names=inventory()
    if not args.save:
        check_files()
        logs={n:(RECORDS/(n+".log")).read_text() for n in ["Statements","Routes","Inspect","Kernel"]}
        reports(order,names,logs)
        reject_records(order,names,logs)
    if args.records:
        print("Stored records only. No fresh Lean checks.")
    else:
        rebuild(args,order,names)


if __name__=="__main__":
    main()

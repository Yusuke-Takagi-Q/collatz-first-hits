"""Build either proof tree in an empty directory, or replay a compressed export.

Run build from the pinned collatz/marked directory under lake env.
Run replay with Lean 4.36.0 in PATH. See the repository README.
The export inspection follows B. Bobčík's verification/kernels.py (MIT).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOTS = {"ordinary": "OrdinaryResults", "shortcut": "Target060322"}
TARGETS = {
    "ordinary": """Collatz.Marked.signed Ordinary.comparison Ordinary.adj_injection Ordinary.adj_lower
    Ordinary.FixedDistance.limit Ordinary.FixedDistance.uniform_lower
    Ordinary.FixedDistance.positive_pair_limit Ordinary.FixedDistance.adjacent_lower
    Ordinary.root_limit Ordinary.ordinary_limits
    Ordinary.both_limits Ordinary.Ray.joint_limit Ordinary.gap_limit
    OEIS.A005186_ratio OEIS.A176866_ratio OMA.S_oeis_a391769.main
    OEIS.constants OEIS.normalized OEIS.ratios
    OMA.S_oeis_a176014.eq_A005186 OMA.S_oeis_a176014.main""".split(),
    "shortcut": """A060322.shift A060322.comparison A060322.full_bound
    A060322.full_limit A060322.full_ratio A060322.normalized A060322.ratio
    A060322.oeis_bound
    OMA.S_oeis_a060322.eq_integer_count OMA.S_oeis_a060322.main
    OMA.S_oeis_a131450.difference OMA.S_oeis_a131450.normalized
    OMA.S_oeis_a131450.main""".split(),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"(?m)^import ([\w.]+)")


def materialize(kind, out):
    src = HERE / kind
    for path in sorted(src.glob("*.lean")):
        dest = out / ("Ord" if path.stem in ("OrdinaryBase", "OrdinaryBias") else "")
        dest.mkdir(exist_ok=True)
        shutil.copyfile(path, dest / path.name)
    if kind == "ordinary":
        tree = out / "Ord"
        sources = json.loads((src / "sources.json").read_text())
        for name, (rel, digest) in sources.items():
            data = Path(rel).read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError("Wrong upstream version: " + rel)
            path = tree / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(data)
        print("Checked", len(sources), "upstream hashes")
        subprocess.run(["patch", "-s", "-F", "0", "-p0", "-i", src / "ordinary.patch"],
                       cwd=tree, check=True)
        files = list(tree.rglob("*.lean"))
        modules = {".".join(p.relative_to(tree).with_suffix("").parts) for p in files}
        for path in files:
            text = IMPORT.sub(lambda m: "import Ord." + m[1] if m[1] in modules else m[0],
                              path.read_text())
            path.write_text(text)


def build(kind, out, workers):
    materialize(kind, out)
    files = {".".join(p.relative_to(out).with_suffix("").parts): p
             for p in out.rglob("*.lean")}
    deps = {k: set(IMPORT.findall(p.read_text())) & files.keys() for k, p in files.items()}
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"],
               LEAN_NUM_THREADS="2")

    def compile_one(name):
        path = files[name]
        subprocess.run(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"),
                        path], env=env, cwd=out, check=True)

    done, pending, jobs = set(), set(files), {}
    with ThreadPoolExecutor(workers) as pool:
        while pending or jobs:
            for k in sorted(pending):
                if deps[k] <= done:
                    pending.remove(k)
                    jobs[pool.submit(compile_one, k)] = k
            if not jobs:
                raise ValueError("Cyclic imports")
            for future in wait(jobs, return_when=FIRST_COMPLETED).done:
                future.result()
                done.add(jobs.pop(future))
                if len(done) % 20 == 0 or len(done) == len(files):
                    print("Compiled", len(done), "of", len(files), "modules", flush=True)
    export = out / (kind + ".ndjson")
    with export.open("xb") as stream:
        subprocess.run(["leanexport", ROOTS[kind], "--", *TARGETS[kind]],
                       cwd=out, env=env, stdout=stream, check=True)
    return export


def audit(kind, export):
    names, missing, axioms = {0: ""}, set(TARGETS[kind]), set()
    with export.open("rb") as f:
        if json.loads(next(f))["meta"]["format"]["version"] != "3.1.0":
            raise ValueError("Unexpected export format")
        for line in f:
            obj = json.loads(line)
            if "in" in obj:
                part = obj.get("str", obj.get("num"))
                parent = names[part["pre"]]
                names[obj["in"]] = (parent + "." if parent else "") + part.get("str", str(part.get("i")))
            elif "thm" in obj:
                decl = obj["thm"]
                if isinstance(decl.get("value"), int) and isinstance(decl.get("type"), int):
                    missing.discard(names[decl["name"]])
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
    if missing or axioms != AXIOMS:
        raise ValueError(f"Missing {missing}, axioms {axioms}")
    print("Found proofs:", *TARGETS[kind], sep="\n  ")
    print("Axioms:", sorted(axioms), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=ROOTS)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--build", type=Path, help="new directory for sources, objects and exports")
    mode.add_argument("--replay", type=Path, help="existing .ndjson.gz export")
    parser.add_argument("--jobs", default=4, type=int)
    parser.add_argument("--extra", action="store_true", help="also run con-ron and con-leche")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.36.0," not in version:
        raise RuntimeError("Use Lean 4.36.0")
    with TemporaryDirectory() as work:
        if args.build:
            out = args.build.resolve()
            out.mkdir()
            path = build(args.kind, out, args.jobs)
        else:
            path = Path(work) / "proof.ndjson"
            with gzip.open(args.replay, "rb") as f, path.open("xb") as out:
                shutil.copyfileobj(f, out)
        audit(args.kind, path)
        subprocess.run(["leanchecker", "--from-export", path], check=True)
        if args.extra:
            for tool in ("con-ron", "con-leche"):
                subprocess.run([tool, "--verified", f"--jobs={args.jobs}", path], check=True)
        if args.build:
            with path.open("rb") as f, gzip.GzipFile(filename=str(path)+".gz", mode="xb",
                                                     mtime=0, compresslevel=6) as out:
                shutil.copyfileobj(f, out)
        print("PASS", args.kind)


if __name__ == "__main__":
    main()

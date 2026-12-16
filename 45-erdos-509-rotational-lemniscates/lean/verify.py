#!/usr/bin/env python3
"""Deterministic clean compilation and axiom checks for the #509 project."""
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import subprocess as sp
import tempfile

SRC = Path(__file__).resolve().parent
JOBS = max(1, int(os.environ.get("JOBS", "2")))
standard = {"propext", "Classical.choice", "Quot.sound"}
required = {"Split509.energyComparison_verified", "Split509.bodySplit_verified",
            "Split509.erdos_509_finite", "Split509.erdos_509",
            "Erdos509.erdos_509", "Erdos509.erdos_509_sharp"}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def setup():
    version = (SRC / "lean-toolchain").read_text().strip().split(":v")[-1]
    check("version " + version + "," in sp.check_output(["lean", "--version"], text=True),
          "Lean revision mismatch")
    pins = json.loads((SRC / "lake-manifest.json").read_text())["packages"]
    libs = []
    for pin in pins:
        path = Path(".lake/packages", pin["name"]).resolve()
        sha = sp.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        check(sha == pin["rev"], pin["name"] + " revision mismatch")
        print(pin["name"], sha, flush=True)
        libs.append(str(path / ".lake/build/lib/lean"))
    return libs


def main(tmp):
    libs = setup()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + libs))
    env.setdefault("LEAN_NUM_THREADS", "2")
    modules = {p.stem: p for p in sorted(SRC.glob("*.lean"))}
    deps = {}
    hashes = hashlib.sha256()
    for name, path in modules.items():
        src = path.read_text()
        hashes.update(path.name.encode() + b"\0" + path.read_bytes() + b"\0")
        check(not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|run_cmd|run_elab)\b", src), "Forbidden token: " + name)
        imports = re.findall(r"^import\s+(\S+)", src, re.M)
        deps[name] = {m for m in imports if not m.startswith("Mathlib.")}
        check(deps[name] <= modules.keys(), "Missing import in " + name)
    print("Source SHA256 (sorted filename, NUL, contents, NUL):", hashes.hexdigest(), flush=True)

    def build(name):
        cmd = ["lean", "-DwarningAsError=true", "-R", SRC, "-o", Path(tmp, name + ".olean"), modules[name]]
        p = sp.run(cmd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        check(p.returncode == 0, "Failed " + name + "\n" + p.stdout)
        check("sorryAx" not in p.stdout, "Unexpected axiom: " + name)
        return p.stdout

    results = {}
    order = []
    running = {}
    pending = set(modules)
    with cf.ThreadPoolExecutor(max_workers=JOBS) as pool:
        while pending or running:
            ready = sorted(m for m in pending if deps[m] <= results.keys())
            for m in ready[:JOBS - len(running)]:
                running[pool.submit(build, m)] = m
                pending.remove(m)
            check(running, "Import cycle")
            done, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for future in done:
                m = running.pop(future)
                results[m] = future.result()
                print(f"[{len(results):3d}/{len(modules)}] {m}", file=sys.stderr, flush=True)

    # Report in a stable topological order, independent of parallelism.
    seen = set()
    def visit(m):
        if m not in seen:
            for d in sorted(deps[m]):
                visit(d)
            order.append(m)
            seen.add(m)
    for m in modules:
        visit(m)
    reports = 0
    audited = set()
    for m in order:
        print("Checking", m)
        text = results[m]
        print(text, end="")
        for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            check(set(axioms.split(", ")) <= standard, "Unexpected axioms: " + name)
            reports += 1
            audited.add(name)
    check(required <= audited, "Missing final axiom reports: " + str(required-audited))
    print(f"PASS: {len(order)} modules, {reports} axiom reports; final targets present.", flush=True)
    if os.environ.get("REPLAY") == "1":
        sp.run(["leanchecker", "--fresh", "-v", "Sharp"], env=env, check=True)
        print("PASS: leanchecker replayed Sharp and its imports in a fresh environment.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        main(temp)

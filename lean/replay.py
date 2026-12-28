"""Recompile the Paper 4 proof modules and run the Lean axiom and kernel checks.

Provide a directory of built Lake dependencies matching lake-manifest.json.
Only those dependencies are reused. The proof modules are built from source.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROJECT = "KerrGaps"


def dependencies(where):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if manifest["name"] != PROJECT:
        raise ValueError("Check the project name in lake-manifest.json")
    paths = []
    for package in manifest["packages"]:
        source = where / package["name"]
        if not (source / ".git").exists():
            raise ValueError(f"Missing dependency checkout {source}. Follow lean/README.md.")
        head = subprocess.check_output(
            ["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
        if head != package["rev"]:
            raise ValueError(f"Unexpected revision of {source.name}: {head}")
        built = source / ".lake/build/lib/lean"
        if built.is_dir():
            paths.append(built)
    return paths


def modules():
    files = sorted((ROOT / PROJECT).glob("*.lean")) + [ROOT / f"{PROJECT}.lean"]
    graph = {}
    count = 0
    for source in files:
        name = ".".join(source.relative_to(ROOT).with_suffix("").parts)
        text = source.read_text()
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text):
            raise ValueError(f"Unexpected declaration or tactic in {source.name}")
        count += len(re.findall(r"^(?:private )?(?:theorem|lemma) ", text, re.M))
        graph[name] = re.findall(r"^import (KerrGaps\.\S+)$", text, re.M)
    if set(graph[PROJECT]) != set(graph) - {PROJECT}:
        raise ValueError("The root library must import every local proof module.")
    print(f"{len(graph)-1} modules, {count} named theorems and lemmas in source.", flush=True)
    return graph


def verify(options):
    graph = modules()
    pin = (ROOT / "lean-toolchain").read_text().strip()
    if options.bin is None:
        lean = Path(subprocess.check_output(
            ["elan", "which", "lean"], cwd=ROOT, text=True).strip())
    else:
        lean = options.bin.expanduser().resolve() / "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version " + pin.split(":v")[1] + "," not in version:
        raise ValueError(f"Expected {pin}. Found {version}.")
    print(version, flush=True)
    deps = dependencies(options.packages.expanduser().resolve())
    with TemporaryDirectory(prefix="kerr-gaps-lean-") as directory:
        work = Path(directory).resolve()
        (work / PROJECT).mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *deps])),
                   PATH=str(lean.parent) + os.pathsep + os.environ.get("PATH", ""),
                   LEAN_NUM_THREADS="2")
        compiler = [lean, "-j2", "-DwarningAsError=true", "-R", ROOT]

        def build(name):
            path = Path(*name.split("."))
            subprocess.run([*compiler, "-o", (work / path).with_suffix(".olean"),
                            (ROOT / path).with_suffix(".lean")], cwd=work, env=env, check=True)

        order = TopologicalSorter(graph)
        order.prepare()
        pending = {}
        with ThreadPoolExecutor(max_workers=options.jobs) as pool:
            while order.is_active():
                for module in order.get_ready():
                    pending[pool.submit(build, module)] = module
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for job in done:
                    job.result()
                    name = pending.pop(job)
                    order.done(name)
                    print(f"Compiled {name}", flush=True)

        audit = subprocess.check_output([*compiler, ROOT/"Audit.lean"], cwd=work, env=env, text=True)
        print(audit, end="", flush=True)
        if f"Audited {len(graph)-1} modules," not in audit:
            raise ValueError("The Lean audit did not cover every proof module.")
        subprocess.run([lean.parent / "leanchecker", "-v", PROJECT], cwd=work, env=env, check=True)
        print("Kernel replay completed for the local library.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT/".lake/packages",
                        help="Lake packages directory with built, trusted dependencies")
    parser.add_argument("--bin", type=Path, help="directory containing the pinned lean and leanchecker")
    parser.add_argument("--jobs", type=int, default=3, help="parallel Lean processes, default 3")
    verify(parser.parse_args())

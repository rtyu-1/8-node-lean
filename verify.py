#!/usr/bin/env python3
"""Build the paper's Lean proofs and verify the seven- and eight-node tables."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))
sys.dont_write_bytecode = True
import audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true",
                        help="download the Mathlib cache for the required imports")
    parser.add_argument("--stage", choices=["core", "gamma33", "replay", "full"], default="full",
                        help="choose the general proofs, Theorem 14, table replay, or all checks")
    parser.add_argument("--jobs", type=int, default=2, help="parallel workers for the finite checks")
    parser.add_argument("--build", type=Path, default=ROOT / "build",
                        help="dedicated output directory for the checks")
    parser.add_argument("--fresh", action="store_true", help="recheck even completed kernel groups")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("use Python with assertions enabled")
    build = args.build.resolve()
    if build == ROOT or any(build.is_relative_to(ROOT / x) for x in
                            ("data", "reports", "lean", "gamma33", "scripts", "kernel", ".lake", ".git")):
        parser.error("choose a separate output directory")
    build.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", str(args.jobs))

    def command(*argv, capture=False):
        result = subprocess.run(argv, cwd=ROOT, env=env, text=True, check=True,
                                stdout=subprocess.PIPE if capture else None)
        if capture:
            return result.stdout.strip()

    def script(file, *argv):
        print("Checking", file, *argv, flush=True)
        command(sys.executable, "-B", SCRIPTS / file, *argv)

    version = command("lean", "--version", capture=True)
    if audit.LEAN not in version:
        raise SystemExit("Expected the Lean version in lean-toolchain, got " + version)
    # Keep the selected Lean toolchain when a subprocess changes to an external build directory.
    bin_dir = Path(command("lean", "--print-prefix", capture=True)) / "bin"
    env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
    print(version, flush=True)
    audit.modules()
    if args.prepare:
        imports = {m for p in audit.CORE.rglob("*.lean") for m in audit.IMPORT.findall(p.read_text())
                   if m.startswith("Mathlib.")}
        command("lake", "exe", "cache", "get", *sorted(imports))
    paths = command("lake", "env", "printenv", "LEAN_PATH", capture=True).splitlines()[-1]
    mathlib = ROOT / ".lake" / "packages" / "mathlib"
    rev = command("git", "-C", mathlib, "rev-parse", "HEAD", capture=True)
    if rev != audit.PIN:
        raise SystemExit("Unexpected Mathlib revision " + rev)
    print("Mathlib", rev, flush=True)
    command("lake", "-q", "build")
    env["LEAN_PATH"] = os.pathsep.join(str((ROOT / p).resolve()) for p in paths.split(os.pathsep) if p)
    if args.stage in ("gamma33", "full"):
        script("gamma.py", build)
        if args.stage == "gamma33":
            return
    audit.run(build, env)
    if args.stage == "core":
        return

    data, packets = build / "data", build / "packets"
    script("certificates.py", data)
    script("check.py", data)
    for action in ("write", "run"):
        script("replay.py", action, data, packets, "--jobs", str(args.jobs))
    script("mutations.py", packets)
    if args.stage == "replay":
        return

    script("complete.py", build, "--jobs", str(args.jobs), *(["--fresh"] if args.fresh else []))
    print("PASS routing_iff_positive", flush=True)


if __name__ == "__main__":
    main()

"""Replay the proof of Theorem 14 from the JSON certificate in a fresh directory."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from audit import BAD, IMPORT, LEAN, PIN

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "gamma33"
THEOREM = "PaperTools.Net.Gamma.cost_lower_bound"
COROLLARY = "PaperTools.Net.Gamma.cost_24"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def audit_script(names):
    modules = ", ".join('"' + name + '"' for name in sorted(names))
    return f"""import Lean
import Gamma.Cost
open Lean
#check {THEOREM}
#print axioms {THEOREM}
#check {COROLLARY}
#print axioms {COROLLARY}
run_cmd do
  let env ← getEnv
  let names : List String := [{modules}]
  let mut state : CollectAxioms.State := {{}}
  let mut seen := 0
  let mut total := 0
  for mod in env.header.moduleNames, dat in env.header.moduleData do
    if names.contains mod.toString then
      seen := seen + 1
      for ci in dat.constants do
        if let .axiomInfo _ := ci then
          logError m!"Unexpected axiom {{ci.name}}"
        if let .thmInfo _ := ci then
          total := total + 1
          let (_, st) := ((CollectAxioms.collect ci.name).run env).run state
          state := st
  for dep in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
      logError m!"Unexpected axiom dependency {{dep}}"
  unless seen == names.length && total > 0 do
    logError "Missing proof modules"
  logInfo m!"Audited {{total}} theorems across {{seen}} Gamma modules"
"""


def check(build):
    obj = build / "Gamma"
    obj.mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
    witness = build / "witness.txt"
    subprocess.run([sys.executable, "-B", SOURCE / "expand.py", witness],
                   cwd=build, env=env, check=True)
    files = {}
    for src in sorted((SOURCE / "lean" / "Gamma").glob("*.lean")):
        text = src.read_text()
        bad = BAD.search(text)
        if bad:
            raise SystemExit(f"Rejected token {bad.group()} in {src.name}")
        shutil.copyfile(src, obj / src.name)
        files["Gamma." + src.stem] = set(IMPORT.findall(text))
    args = ["lean", "-j1", "-s65536", "-t0", "-DwarningAsError=true"]

    def lean(*cmd):
        p = subprocess.run(args + list(cmd), cwd=build, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode or "sorryAx" in p.stdout:
            print(p.stdout[:5000])
            raise SystemExit("Lean rejected " + str(cmd[-1]))
        return p.stdout

    done = set()
    while len(done) < len(files):
        eligible = [n for n in files if n not in done and files[n].intersection(files) <= done]
        if not eligible:
            raise SystemExit("Cycle in Gamma imports")
        for name in eligible:
            stem = name.replace(".", "/")
            print("Checking", name, flush=True)
            lean("-o", stem + ".olean", stem + ".lean")
            done.add(name)
    (build / "Audit.lean").write_text(audit_script(files))
    report = lean("Audit.lean")
    return report_text(report, witness)


def report_text(report, witness):
    if "Audited " not in report or any(
            f"'{name}' depends on axioms: {AXIOMS}" not in report
            for name in (THEOREM, COROLLARY)):
        raise SystemExit("Unexpected audit result\n" + report)
    return (f"Lean {LEAN}\nMathlib {PIN}\n"
            f"Certificate SHA-256 {digest(SOURCE / 'pair22_cost24_exact_certificate.json')}\n"
            f"Expanded witness SHA-256 {digest(witness)}\n"
            f"{report.rstrip()}\nPASS {COROLLARY}\nPASS {THEOREM}\n")


if __name__ == "__main__":
    output = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(dir=output, prefix="gamma33-") as temp:
        result = check(Path(temp))
    (output / "Gamma33.txt").write_text(result)
    print(result, end="")

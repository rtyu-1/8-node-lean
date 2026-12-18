"""Audit all theorem declarations, including private lemmas, in the proof library."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CORE = ROOT / "lean"
PIN = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
LEAN = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
TARGETS = [
    "PaperTools.communication_sequence",
    "PaperTools.Positive.contraction_entropy",
    "PaperTools.Positive.contraction_capacity",
    "PaperTools.Positive.contraction_randomized",
    "PaperTools.Positive.eight_physical",
]
BAD = re.compile(r"\b(?:axiom|sorry|admit|unsafe|native_decide|trustCompiler|ofReduceBool|"
                 r"implemented_by|extern|run_cmd|run_tac|sorryAx)\b")
IMPORT = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$", re.M)


def audit(modules):
    selected = ", ".join(f'"{name}"' for name in modules)
    return "\n".join(["import Lean"] + ["import " + m for m in modules] +
                     ["", "open Lean", ""] +
                     [cmd + name for name in TARGETS for cmd in ("#check ", "#print axioms ")]) + f"""
run_cmd do
  let env ← getEnv
  let names : List String := [{selected}]
  let mut state : CollectAxioms.State := {{}}
  let mut seen := 0
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if names.contains mod.toString then
      seen := seen + 1
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          logError m!"Axiom declaration {{ci.name}}"
        if let .thmInfo _ := ci then
          count := count + 1
          let (_, next) := ((CollectAxioms.collect ci.name).run env).run state
          state := next
  for dep in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
      logError m!"Unexpected dependency {{dep}}"
  logInfo m!"Union of transitive dependencies: {{state.axioms}}"
  unless seen == names.length && count > 0 do
    logError "Missing modules or theorems"
  logInfo m!"Audited {{count}} theorems across {{seen}} modules"
  for entry in [``PaperTools.Positive.contraction_entropy, ``PaperTools.Positive.contraction_capacity,
                ``PaperTools.Positive.contraction_randomized, ``PaperTools.Positive.eight_physical] do
    let (_, deps) := ((CollectAxioms.collect entry).run env).run {{}}
    unless deps.visited.contains ``PaperTools.Positive.LangbergEffros do
      logError m!"Missing fixed-capacity input at {{entry}}"
  logInfo "Checked the fixed-capacity input for all three contraction conclusions and eight_physical"
"""


def modules():
    """Collect the release library and guard against unexpected proof mechanisms."""
    names = []
    for path in sorted(CORE.rglob("*.lean")):
        hit = BAD.search(path.read_text())
        if hit:
            raise SystemExit(f"{path}: rejected token {hit.group()}")
        names.append(".".join(path.relative_to(CORE).with_suffix("").parts))
    return names


def run(build, env):
    names = modules()
    source = build / "Audit.lean"
    source.write_text(audit(names))
    proc = subprocess.run(["lean", "-t", "0", "-DwarningAsError=true", source.name],
                          cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True)
    text = proc.stdout
    (build / "audit.txt").write_text(text)
    if proc.returncode:
        print(text)
        raise SystemExit("Lean theorem audit failed")
    for target in TARGETS:
        if text.count(f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]") != 1:
            raise SystemExit(f"Unexpected dependencies for {target}")
    print("\n".join(text.strip().splitlines()[-3:]), flush=True)
    print("PASS theorem audit", flush=True)

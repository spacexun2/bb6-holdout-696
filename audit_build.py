"""Report axioms of the paper's cited declarations and reject added axioms."""

import csv
import json
from pathlib import Path
import re
import subprocess
import sys

from build import ROOT, sources

AUDIT = r"""
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let project := env.constants.fold (fun found name info =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := modules[idx.toNat]!.toString
      if projectModules.contains modName then found.push (modName, name, info)
      else found
    | none => found) (#[] : Array (String × Name × ConstantInfo))
  for (_, name, info) in project do
    if let .axiomInfo _ := info then
      throwError "Project axiom: {name}"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for (ledger, modName, suffix) in paperCitations do
    let found := project.filter fun (m, name, _) =>
      m == modName && (name.toString.endsWith ("." ++ suffix) || name.toString == suffix)
    unless found.size == 1 do
      throwError "{ledger}: {modName}.{suffix} resolved to {found.size} declarations"
    let (_, name, _) := found[0]!
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{ledger}: {name} depends on unexpected axiom {axiomName}"
    logInfo m!"{ledger} {name}: {axioms.toList}"
"""


def lean_string(value):
    return json.dumps(value, ensure_ascii=False)


def lean_array(values):
    return "#[" + ", ".join(values) + "]"


def citation_rows():
    with (ROOT / "paper" / "ledger-map.tsv").open(encoding="utf-8", newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            for item in row["evidence"].split("; "):
                match = re.fullmatch(r"(\w+)\.([\w.]+)", item)
                if match:
                    yield row["id"], *match.groups()


def main():
    output = Path(sys.argv[1]).resolve()
    # Audit the same project modules that the main-paper build compiled.
    modules = sorted(sources()[0])
    citations = list(citation_rows())
    if not citations:
        raise SystemExit("No paper citations were loaded")
    program = "\n".join(f"import {name}" for name in ["Lean", *modules])
    program += "\nset_option maxHeartbeats 0\n"
    program += "\ndef projectModules : Array String := "
    program += lean_array(map(lean_string, modules))
    program += "\ndef paperCitations : Array (String × String × String) := "
    program += lean_array(
        "(" + ", ".join(map(lean_string, row)) + ")" for row in citations
    )
    target = output / "AuditPaper.lean"
    target.write_text(program + "\n" + AUDIT, encoding="utf-8")
    subprocess.run([*sys.argv[2:], str(target)], cwd=output, check=True)
    print(f"Axiom audit passed for {len(citations)} cited declarations.", flush=True)


if __name__ == "__main__":
    main()

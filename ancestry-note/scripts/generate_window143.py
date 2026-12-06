"""Generate the width-143 graph proofs from a literal audit export and the width-125 framework."""

import argparse
import json
from pathlib import Path
import re

BATCH = 16
COUNT = 1139
FUEL = 512
WIDTH = 143
PREFIX = "RightWindow143"
NAMESPACE = "Holdout696.RightWindow143"
ROOT = Path(__file__).resolve().parents[1] / "lean"


def groups(values, size):
    return [values[i:i + size] for i in range(0, len(values), size)]


def lifted(name):
    original = (ROOT / f"RightWindow125{name}.lean").read_text(encoding="utf-8")
    return re.sub(r"\b(?:124|125|424|4078)\b", lambda m: {
        "124": "142", "125": "143", "424": str(FUEL), "4078": "4060",
    }[m[0]], original.replace("RightWindow125", PREFIX).replace("scan125", "scan143").replace("outside125", "outside143"))


def put(name, data):
    (ROOT / f"{PREFIX}{name}.lean").write_text(data, encoding="utf-8", newline="\n")


def lean_list(values):
    return "[" + ", ".join(str(x) for x in values) + "]"


def data_source(words, targets):
    codes = "\n".join("  " + lean_list(g) + "," for g in groups(words, 16))
    # A small outer spine and at most 16 entries per lookup. Keep the proved
    # graph independent of the generator and use only ordinary Bool reduction.
    rows = "\n".join("  [" + ", ".join(
        "(" + ", ".join(str(COUNT if x is None else x) for x in row) + ")" for row in group
    ) + "]," for group in groups(targets, 16))
    old = lifted("Data")
    core = old[old.index("def unpack"):old.index("def edges")]
    core = core.replace(
        "def windows : List (List Bool) := words.map (unpack 143)\n"
        "def badWindows : List (List Bool) := badRows.map (unpack 119)",
        "def windows : List (List Bool) :=\n"
        "  (List.range 1139).filterMap fun i => (codeAt i).map (unpack 143)",
    )
    first = core.index("def badRead")
    last = core.index("/-- The scan", first)
    core = core[:first] + """def badRead (i : Cursor) : Bool :=
  decide (i.config.state = .f ∧ i.pos + 118 = i.config.rightRecord)

""" + core[last:]
    core = core.replace(
        "142 ≤ e.rightRecord ∧ words[target]?.map (unpack 143) = some (output e)",
        "142 ≤ e.rightRecord ∧ target < 1139 ∧ (codeAt target).map (unpack 143) = some (output e)",
    ).replace("target == 86", "target == 1139")
    core = core.replace("words[i]?, targets[i]?", "codeAt i, targetAt i")
    return f"""import WideFast

namespace {NAMESPACE}

open Wide

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-! Moving 143-cell window. One bit per physical tape cell, lowest bit first.
SHA-256 of sorted, newline-joined physical words (no trailing newline):
e9c0e6ab0ffd703adabc771cbf81b3a28f53d62fdf4600845f271d45a4bc06e8. -/

def anchorWord : Nat := {words[0]}

def wordBlocks : List (List Nat) := [
{codes.rstrip(",")}
]

def targetBlocks : List (List (Nat × Nat × Nat × Nat)) := [
{rows.rstrip(",")}
]

def codeAt (i : Nat) : Option Nat :=
  (wordBlocks[i / 16]?).bind fun block => block[i % 16]?

def targetAt (i : Nat) : Option (Nat × Nat × Nat × Nat) :=
  (targetBlocks[i / 16]?).bind fun block => block[i % 16]?

{core}theorem anchor_is_in_closed_set : unpack 143 anchorWord ∈ windows := by
  refine List.mem_filterMap.mpr ⟨0, List.mem_range.mpr (by decide), ?_⟩
  decide +kernel

end {NAMESPACE}
"""


def batch_source(batch, indices):
    proofs = "\n".join(
        f"theorem row_{i} : rowOK {i} = true := by decide +kernel" for i in indices
    )
    lemmas = ", ".join(f"row_{i}" for i in indices)
    return f"""import {PREFIX}Data

namespace {NAMESPACE}

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

{proofs}

theorem batch_{batch} : ({lean_list(indices)}.all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, {lemmas}]

end {NAMESPACE}
"""


def graph_source(batches):
    imports = "\n".join(f"import {PREFIX}Batch{i:02}" for i in range(len(batches)))
    indices = " ++\n    ".join(lean_list(g) for g in batches)
    proofs = ",\n    ".join(", ".join(f"batch_{i}" for i in g)
                          for g in groups(list(range(len(batches))), 10))
    old = lifted("")
    checked = old[old.index("theorem checked_edge"):]
    checked = checked.replace(
        "obtain ⟨hrec, code, hcode, hword⟩ := h\n"
        "      have hmem : unpack 143 code ∈ windows :=\n"
        "        List.mem_map.mpr ⟨code, List.mem_of_getElem? hcode, rfl⟩",
        "obtain ⟨hrec, hbound, code, hcode, hword⟩ := h\n"
        "      have hmem : unpack 143 code ∈ windows :=\n"
        "        List.mem_filterMap.mpr ⟨target, List.mem_range.mpr hbound, by simp [hcode]⟩",
    )
    return f""" {imports}

namespace {NAMESPACE}

open Wide

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem graph_checked : ((List.range 1139).all rowOK) = true := by
  change (({indices}).all rowOK) = true
  simp only [List.all_append, {proofs}, Bool.and_self]

private theorem edge_ok_of_mem {{w : List Bool}} (hw : w ∈ windows) {{q : State}}
    (hq : q ∈ entries) : ∃ target, edgeOK w q target = true := by
  obtain ⟨i, hi, hrow⟩ := List.mem_filterMap.mp hw
  have n := List.all_eq_true.mp graph_checked i hi
  cases hc : codeAt i with
  | none => simp [hc] at hrow
  | some code =>
    simp only [hc, Option.map_some, Option.some.injEq] at hrow
    subst w
    cases ht : targetAt i with
    | none => simp [rowOK, hc, ht] at n
    | some targets =>
      obtain ⟨a, b, d, f⟩ := targets
      simp [rowOK, hc, ht] at n
      simp [entries] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨a, n.1.1.1⟩
      · exact ⟨b, n.1.1.2⟩
      · exact ⟨d, n.1.2⟩
      · exact ⟨f, n.2⟩

{checked}
""".lstrip()


def raw_source():
    raw = lifted("Raw")
    start = raw.index("/-- The word tested")
    end = raw.index("def safePrefix", start)
    raw = raw[:start] + """def forbiddenRead (c : Config) : Prop :=
  c.state = .f ∧ c.head = c.rightRecord - 118

""" + raw[end:]
    raw = raw.replace("bad.2.1", "bad.2")
    start = raw.index("  obtain ⟨hq, hp, hb, hw⟩ := bad")
    end = raw.index("\nprivate theorem local_record", start)
    raw = raw[:start] + """  obtain ⟨hq, hp⟩ := bad
  change i.config.state = .f at hq
  change cut + (i.config.passed.length : Int) = cut + (i.config.rightRecord : Int) - 118 at hp
  unfold insidePosition at hi
  have offset : i.pos + 118 = i.config.rightRecord := by omega
  simp [badRead, hq, offset] at h

""" + raw[end:]
    start = raw.index("/-- At every defined blank-run time")
    raw = raw[:start] + """private theorem blank_no_forbidden {n : Nat} {d : Config}
    (hLate : 9224817 ≤ n) (h : run n Wide.blankForSeed = some d) :
    ¬ forbiddenRead d := by
  have ht : n = 9224817 + (n - 9224817) := by omega
  rw [ht, run_add, LateAnchor.blank_run_exact, Option.bind_some] at h
  exact no_forbidden_from_outside anchor_outside h

/-- From the published anchor onward, F is impossible at the moving cut
    R - 118 at any defined time, including a configuration with an undefined
    next instruction. -/
theorem blank_no_F_at_cut {n : Nat} {d : Config}
    (hLate : 9224817 ≤ n) (h : run n Wide.blankForSeed = some d)
    (head : d.head = d.rightRecord - 118) : d.state ≠ .f :=
  fun state => blank_no_forbidden hLate h ⟨state, head⟩

#print axioms PublishedAnchorBridge
#print axioms blank_no_F_at_cut

end Holdout696.RightWindow143
"""
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    cert = json.loads(args.certificate.read_text(encoding="ascii"))
    words, targets = cert["words"], cert["targets"]
    assert len(words) == len(targets) == COUNT
    assert len(set(words)) == COUNT and all(0 <= code < (1 << WIDTH) for code in words)
    assert all(len(row) == 4 and all(x is None or 0 <= x < COUNT for x in row) for row in targets)
    batches = groups(list(range(COUNT)), BATCH)
    put("Data", data_source(words, targets))
    for i, indices in enumerate(batches):
        put(f"Batch{i:02}", batch_source(i, indices))
    put("", graph_source(batches))
    put("Raw", raw_source())
    order_path = ROOT / "BUILD-ORDER.txt"
    order = [name for name in order_path.read_text(encoding="ascii").splitlines()
             if not name.startswith(PREFIX)]
    order += [f"{PREFIX}Data", *(f"{PREFIX}Batch{i:02}" for i in range(len(batches))),
              PREFIX, f"{PREFIX}Raw"]
    order_path.write_text("\n".join(order) + "\n", encoding="ascii", newline="\n")


if __name__ == "__main__":
    main()

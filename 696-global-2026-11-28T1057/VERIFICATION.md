# Verification transcript for global segment 2

## Lean and private raw trace

Lean 4.34.0 checks both new files. No theorem uses native evaluation. The dependency `run_respects_key` connects the integer tape encoding to the ordinary implicit-blank raw stepper.

| Theorem | Axioms reported by Lean |
|---|---|
| `run_respects_key` | `propext`, `Classical.choice`, `Quot.sound` |
| `firstTwoRawRoots` | `propext` |
| `packedThenConsumed` | `propext` |
| `templateRetime` | `propext`, `Quot.sound` |
| `discrepancyMovesOrCancels` | `propext` |

The raw instruction interpreter and the exact trip transducer also agree throughout the private prefix. The deep turning delimiters in order are `4, 163, 260, 357, 1, 454, 551, 648, 745, 842, 939, 1036, -11, -84`. The first root, second root, packed input, new singleton and consumed singleton respectively occur at steps 397, 4,837, 27,303, 27,589 and 27,686. [Raw comparison](private_reset.py) · [Kernel observations](ResetWitness.lean) · [Kernel retiming](TemplateRetime.lean)

## Arithmetic census

The bounded observer uses the same cap of 240 seconds and the same stopping point as the previous segment. In the extra trace it logs every bulk right reset even when the pre-cut left gap exceeds four. The original candidate table and turn stream hash to exactly the decompressed archived digests:

| Output | SHA-256 |
|---|---|
| Candidate table | `d9666347bcbf5e1c15a51fad2877ba95ff65df6b6aaefc1328710958dbe22990` |
| Turn stream | `4b82fe64c1f96ace55d0cf326444cb739da978ac42075560be69d3bbda49d7eb` |

The replay ends at completed trip 3,873,744, with 7,875,440,774,604 raw-equivalent steps. Every one of the 12,792 old binary-schedule survivors links to a preceding bulk contact of the same tag. The preceding right tip minus three times its measured retreat equals the current right tip in every linked case.

| Packing schedule tested | Rejected with exact old valuation | Rejected with lower bound only | Remaining with exact old valuation | Remaining with lower bound only |
|---|---:|---:|---:|---:|
| No left clip | 1,309 | 159 | 722 | 0 |
| Positive first left age | 2,919 | 497 | 1,095 | 10 |
| Immediate first left clip | 4,680 | 710 | 509 | 182 |
| Total | 8,908 | 1,366 | 2,326 | 192 |

The simple dyadic cases reject 6,357. The exact coefficient-order calculation adds 3,917. The 2,518 remaining rows all have recorded protected mismatches from the previous segment. When the preceding cut had only an immediate left clip and its span exceeded 120, the analysis uses the justified lower bound. It does not infer the exact old valuation.

The model check independently forms 237,057 packing-to-bridge polynomial comparisons, covers all five simple binary branches, and compares the exact coefficient-order formula to direct finite polynomial division. [Case checks and census](bridge_check.py) · [Observer instrumentation](make_bridge_observer.py)

## Reproduction

Run `python -B private_reset.py` for the short raw witness and `python -B bridge_check.py` for the check on the included data. The [repository build](../README.md#build) checks the Lean witnesses. The optional instrumented replay uses [the observer generator](make_bridge_observer.py) and takes its C++ band table and output paths as arguments.

The raw interpreter dependencies and exact seed files are part of the earlier workspace. The base Lean imports can be regenerated using the earlier campaign instructions. The new observer changes only telemetry. [Base proof dependencies](../696-campaign-2026-11-28T0426/PROGRESS.md) · [Previous replay and root template](../696-global-2026-11-28T1030/DESIGN.md)

## Paper compilation

One Tectonic 0.17.0 invocation following `paper/BUILD.md` exited zero. Tectonic fetched the first-build bundle resources, ran TeX and BibTeX, and produced a 17-page PDF. The paper source at compile time included `sec-left.tex` with `\label{sec:left}`. The retained final TeX log contains no undefined-reference warnings. The Windows Fontconfig configuration message appeared in Tectonic's console while loading bundled fonts. PDF output completed. The four overfull boxes were:

| File and source lines | Excess width |
|---|---:|
| `main.tex:35–56` | 36.44695 pt |
| `sec-progress.tex:12–14` | 12.43602 pt |
| `sec-progress.tex:76–84` | 5.7378 pt |
| `sec-repro.tex:4–10` | 253.18796 pt |

The only outputs written to the paper tree during the segment are the requested PDF and TeX log. [PDF](../paper/build/main.pdf) · Retained TeX log

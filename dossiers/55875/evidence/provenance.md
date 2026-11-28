# Project provenance and evidence boundary

This dossier was assembled from pre-existing work in the canonical BB(6) research workspace. The source directory names below are project provenance. The dossier contains its own proofs and replay files, so the source tree is unnecessary for reproduction.

| File or material here | Project source |
| --- | --- |
| First-return and Bell derivations | `continuous-2026-11-27T190438/wave2/55875/report.md`, `synthesis/arithmetic55875.md`, `synthesis/bell_55875.md`, `synthesis/fold-even/proof.md` and `synthesis/fold-odd/proof.md` within that run |
| `checks/synthesis/` and its macro dependencies | Matching project files under `continuous-2026-11-27T190438/synthesis/` and `continuous-2026-11-27T190438/wave2/55875/` |
| Fixed-modulus proof and its archived output | `continuous-2026-11-27T190438/synthesis/arithmetic55875.md` and `no-periodic-verification.log` |
| Forward inequalities, window, and exact witness data | `55875-forward-2026-11-27T215433/RESULT.md`, `valuation-laws/proof.md`, `parent/FORWARD.md`, `parent/verification.log` and `independent-verification.log` |
| Forward scripts | `55875-forward-2026-11-27T215433/valuation-laws/verify.py` (renamed `valuation.py`), `parent/shadow.py`, and the arithmetic helpers of `parent/forward.py`. The packaged `forward.py` omits the original candidate search. |
| Progression argument for finite-profile limitations | `dual-2026-11-27T203559/route2-2026-11-27T203559/binary/route2a-result.md` |
| Local check orchestration | `checks/reproduce.py` and `checks/forward/witnesses.py` call the project algorithms and replay retained literals under fixed caps. |
| Database and equivalence audit | `goal-2026-11-27T181337/candidates/sources/manifest.md`, `triage-2026-11-27T222348/holdouts-608.csv` and `evidence-index.json` |

Public citations lead to the inspected Explorer and BusyCoq sources. Their code, proof files, output logs and textual passages are not distributed here. Mathematical statements and coordinates are described in the dossier's own notation. A finite successful replay validates the indicated inputs. The unbounded theorems are supported by the written derivations.


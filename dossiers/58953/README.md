# BB(6) holdout #58953

Shawn index **58953** is line **215** in the frozen 608-machine list. Its table is `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`. It is the E start of the Pascal main table `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` with states relabeled; the main table's A start is a different blank trajectory. [Frozen snapshot](https://wiki.bbchallenge.org/w/images/5/5e/BB6_holdouts_608.txt)

Explorer formally reduces non-halting to continued definedness of its list dynamics from the step-48 turn. The independent analysis reconstructs the output image of one growth step by inverting the two running-parity scans. Two private inputs have the same recorded near and far summaries and satisfy that growth-image condition, yet one crossing becomes undefined in the list model. No raw halt or blank reachability follows from this example. Another kernel check finds internal double zeros on the blank run at raw steps 16 and 66, ruling out the literal raw-time conjecture. A phase-sensitive invariant governing the far part remains open. [Model, exact hypotheses and pinned upstream sources](../../58953-recon-2026-11-28T0736/MODEL.md) · [Ledger](../../LEMMAS.md)

From the repository root, `python build.py` checks the formal inverse, concrete birth words and raw snapshots. A C++17 compiler can build the independently written finite replay:

```sh
c++ -O3 -std=c++17 58953-recon-2026-11-28T0736/pascal_replay.cpp -o pascal_replay
./pascal_replay --birth-pair
./pascal_replay 400000 540 events.tsv
```

The replay accepts a wall-clock cap of 1 to 540 seconds. For a shorter smoke test, use `./pascal_replay 1000 30 smoke-events.tsv`.

The 400,000 list steps and the initial comparison of 1,000 raw-to-list steps are finite evidence. [Recorded replay](../../58953-recon-2026-11-28T0736/replay.log) · [Private crossing pair](../../58953-recon-2026-11-28T0736/matched-births.log)

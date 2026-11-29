# v1.3 evidence bundle

The [v1.3 Release attachment](https://github.com/spacexun2/bb6-holdout-696/releases/download/v1.3/bb6-v1.3-evidence.zip) is named `bb6-v1.3-evidence.zip`. It contains first-party code, finite evidence and written derivations for the [research note](../../bb6-holdout-research-note.pdf). Verify the attachment before extracting it.

- Byte size: 7,788,659.
- SHA-256: `a51c6b6235d0242c59a9bcf4ab5a4155eb779622de7ac9eba41457c1f4a7b39a`.
- [File manifest](MANIFEST.sha256): 217 distributed file digests and 186 records for omitted large or full-chain R02 data. The same manifest is in the bundle.

## Run the short checks

After extracting the attachment, run from its root with CPython 3.12, tested with 3.12.10. All seven commands use the standard library. See the bundle's README for the supporting files and optional native build dependencies.

| Case | Command | Scope |
|---|---|---|
| #696 | `python -B verify.py 696` | Replays the blank prefix and checks the 119-cell anchor. |
| #38215 | `python -B verify.py 38215` | Replays the two constructed cylinders, the different call-30 endpoints and other local witnesses. |
| #130046 | `python -B verify.py 130046` | Recomputes the 40-round margin and checks eight synthetic debt cases. |
| #74449 | `python -B verify.py 74449` | Recomputes the 730 recorded D1 capacities and checks the saved census extracts and raw fixture paths. |
| #29824 | `python -B verify.py 29824` | Checks source and phase logs, replays reserved phase 20, and checks the seven extension endpoint joins and cut geometry. |
| #37401 | `python -B verify.py 37401` | Runs the corresponding checks for the second start. |
| #121010 | `python -B verify.py 121010` | Checks the archived short-pilot report and its native-time extrapolations without executing the orbit. |

The R02 extension records include the endpoint tape words, first cuts and reset states. The complete interior checkpoint files are omitted. The manifest records their original byte sizes and SHA-256 digests for comparison with separately obtained originals. Endpoint checks and selected raw replays leave the full accelerated execution outside the short audit. The F6 census extract exposes all recorded D1 inputs; it does not regenerate the 378,760-endpoint run. The H1 driver points to pinned external table inputs with SHA-256 digests. Its reported end-to-end verification remains open.

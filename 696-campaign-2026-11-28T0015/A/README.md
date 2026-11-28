# Right-suffix closure probes for #696

The ordinary branch closes into 5 windows at width 30 and 12 windows at width 100. The same finite probe sees branches outside the no-F graph at widths 31 and 101. These are illustrative widths in a bounded search over widths 20 through 180. [Probe parameters and output](replay.txt)

At width 154 the same suffix permits two distinct no-F successors under different ordinary left contexts. At width 155 a specified history reaches an input beginning with 101100. An entry in B then executes B1, D0, F1, B1 and D0 before reaching F0 at offset 5. This F episode starts inside the window. The Lean witnesses give exact claims from specified seeds. [Lean witnesses](CutWitness.lean) and [recorded check](lean-check.txt)

Run `python -B suffix_probe.py` in this directory to replay the bounded experiment. The [repository build](../../README.md#build) checks the Lean witness.

"""Independent unguarded raw-excursion certificate. All coordinates here increase right.
Run directly. Complete 11-word identification constants (first tape bit = low bit)
use the public Wide table's zero-based indexing. No auxiliary files or imports.
"""
from collections import Counter, deque
from hashlib import sha256
from itertools import product

MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
TABLE = []
for row in MACHINE.split("_"):
    for i in (0,3):
        ins = row[i:i+3]
        TABLE.append(None if ins == "---" else (int(ins[0]), 1 if ins[1]=="R" else -1, ord(ins[2])-65))
WIDE_ROWS = {
    0x7bb76efbfefbb7dbb6dfb7ffedffed: 353,
    0x7bb76efbfefbb7dbb6dfb7ffedfb6d: 354,
    0x7acf9f36dfb6cfb7fdfecdb7fb6ffb: 389,
    0x7acf9f36dfb6cfb7fdfefffefbfdfb: 398,
    0x7acf9f36dfb6fdbefdbedffedb7dbb: 406,
    0x7bb76efbfefbb7dbb6dfb7ffedff6d: 470,
    0x7acf9f36dfb6cfb7fdfefffefbfffb: 486,
    0x7acf9f36dfb6fdbefdbedffedb7ffb: 488,
    0x7acf9ffffbbfddf6ddf6fbfeffeffb: 490,
    0x7acffbfffb37d9b7f9b7db7edfedfb: 492,
    0x7acffbfffb37d9b7fffedfeefbefbb: 494,
}
BAD = {bytes(map(int, f'{word:0119b}'[::-1])): label for word,label in WIDE_ROWS.items()}


def anchor():
    """Literal blank run, one fresh-head event per crossing of a new left record."""
    origin = 5000
    cells = bytearray(origin+1000)
    q, p, t, r, h = 0, origin, 0, origin, origin
    while h > origin-4059:
        bit, direction, q = TABLE[2*q+cells[p]]
        cells[p] = bit
        p += direction
        t += 1
        if p > r:
            r = p
        if p < h:
            assert q == 0 and cells[p] == 0
            h = p
    assert (h-origin,t,r-origin) == (-4059,9224817,143)
    return bytes(cells[h:r+1])


def excursion(window, q, extension=b''):
    """Run until raw exit left of the OLD outer cut or F0. No A1 normalization."""
    size = len(window)
    tape = bytearray(window+extension)
    r, p, t = size-1, 0, 0
    seen = []
    while p >= 0:
        assert t < 2000, "edge did not terminate within the audit budget"
        if p == len(tape):
            tape.append(0)
        r = max(r,p)
        bit = tape[p]
        if q == 5:
            seen.append((p, bit, r, bytes(tape[r-118:r+1])))
        op = TABLE[q*2+bit]
        if op is None:
            return None, r, t, tuple(seen)
        value, direction, q = op
        tape[p] = value
        p += direction
        t += 1
    assert p == -1
    return bytes(tape[r-size+1:r+1]), r, t, tuple(seen)


def close(initial, suffix_controls=False):
    size = len(initial)
    seen, queue = {initial}, deque([initial])
    probes = Counter()
    bad_fixed, bad_moving = set(), set()
    f0_offsets, moving_f1_rows = Counter(), Counter()
    changes = []
    while queue:
        word = queue.popleft()
        old = BAD.get(word[-119:])
        for q in (0,1,3,5):
            result = excursion(word,q)
            out, r, t, readings = result
            probes["edges"] += 1
            probes["max growth"] = max(probes["max growth"],r-(size-1))
            probes["max instructions"] = max(probes["max instructions"],t)
            for p, bit, live_r, snapshot in readings:
                if bit and p == size-119 and old:
                    bad_fixed.add(old)
                if p == live_r-118 and bit:
                    probes["F1 at moving K"] += 1
                    moving_f1_rows[BAD.get(snapshot, "other")] += 1
                    if snapshot in BAD:
                        bad_moving.add(BAD[snapshot])
            if out is None:
                probes["F0 leaves"] += 1
                f0_offsets[readings[-1][2]-readings[-1][0]] += 1
                probes["largest F0 offset"] = max(probes["largest F0 offset"],readings[-1][0])
            elif out not in seen:
                seen.add(out)
                queue.append(out)
            if suffix_controls:
                # Every bit strictly beyond this EDGE'S read horizon is free.
                for tail in product((0,1),repeat=3):
                    assert excursion(word,q,bytes(r-size+1)+bytes(tail)) == result
                # Test the first initially unvisited cell if it is actually reached.
                if r >= size and len(changes)<3:
                    alt = excursion(word,q,b'\x01')
                    if alt != result:
                        changes.append((q,word,alt,result))
    digest = sha256(b'\n'.join(bytes(48+i for i in w) for w in sorted(seen))).hexdigest()
    return (len(seen),probes,bad_fixed,bad_moving,f0_offsets,moving_f1_rows,
            sum(w[-119:] in BAD for w in seen),digest,len(changes))


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--width", type=int, action="append", help="also exhaust a specified larger collar")
    args = cli.parse_args()
    word = anchor()
    for extra in range(7):
        n, p, old, live, stops, moving, marked, digest, challenge = close(
            word[-119-extra:], suffix_controls=extra==6)
        print(extra, n, p['edges'], sorted(old), sorted(live))
        if extra == 6:
            assert n==86 and not old and not live and marked==3
            assert p["edges"]==344 and p["F0 leaves"]==21 and p["F1 at moving K"]==5
            assert stops=={115:1,118:1,121:2,124:17}
            assert challenge > 0 and p["max growth"]==2
            print("raw (unnormalized) edges:",dict(p))
            print("live record minus F0 location:",dict(sorted(stops.items())))
            print("windows projecting to a named row:", marked)
            print("moving-K F1 categories:", dict(moving))
            print("graph word-set SHA-256:",digest)
            print("examples sensitive to a 1 at R+1:",challenge)
    for width in args.width or []:
        if not 119 <= width <= len(word):
            raise ValueError("requested width is outside the saved fresh tape")
        n,p,_,_,stops,_,_,digest,_ = close(word[-width:])
        if width == 244:
            assert (n,p["edges"],p["F0 leaves"],p["largest F0 offset"],min(stops)) == (
                515437,2061748,265246,38,205)
            assert digest == "bfe6408adfe89b3ffde80da1763fe91ca9cbc8d03c32de4fee064df102e99fd6"
        print("width, windows, edges, min live R minus F0, digest:",width,n,p["edges"],min(stops,default=None),digest)

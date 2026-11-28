# Independent check of the #696 blank-tape anchor claimed by Codex.
tm = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
rules = {}
for si, part in enumerate(tm.split("_")):
    for r in range(2):
        t = part[3*r:3*r+3]
        if t != "---":
            rules[("ABCDEF"[si], r)] = (int(t[0]), 1 if t[1] == "R" else -1, t[2])
tape = {}
pos, st, maxpos = 0, "A", 0
N = 2594120
for step in range(N):
    key = (st, tape.get(pos, 0))
    if key not in rules:
        print("HALT at", step); break
    w, d, nst = rules[key]
    tape[pos] = w
    pos += d; st = nst
    if pos > maxpos: maxpos = pos
seed = "".join(str(tape.get(i, 0)) for i in range(16, 116))
claim = "1111111111101111101110111111111110011111011011111001101101101111110110110110011111001111100110101111"
print("steps", N, "state", st, "head", pos, "max visited", maxpos)
print("window 16..115 matches claim:", seed == claim)

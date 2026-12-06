#!/usr/bin/env python3
"""Descending folds on BB(6) #696. Standalone Python 3, standard library.

The donor window is computed directly from blank, not supplied as input.
The dyadic family uses finite synthetic initial tapes. Blank-tape reachability
is unproved. Default checks cover W=4,8,16,32,64,128.
"""
from hashlib import sha256

MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
codes = [s[i:i+3] for s in MACHINE.split("_") for i in (0, 3)]
rules = tuple(None if s == "---" else
              (int(s[0]), 1 if s[1] == "R" else -1, ord(s[2])-65)
              for s in codes)


def blank_donor():
    offset = 4400
    cells = bytearray(offset + 300)
    state, pos, record, lowest = 0, offset, offset, offset
    times = {9224817: (-4059,143), 10492038: (-4334,143), 10505525: (-4335,145)}
    donors = []
    for t in range(1,10505526):
        value, delta, state = rules[2*state+cells[pos]]
        cells[pos] = value
        pos += delta
        assert 0 <= pos < len(cells)
        if pos > record:
            record = pos
        if pos < lowest:
            lowest = pos
        if t in times:
            assert (pos-offset, record-offset) == times[t]
            assert state == 0 and pos == lowest and cells[pos] == 0
            if t == 9224817:
                body = bytes(48+b for b in cells[pos:record+1])
                assert sha256(body).hexdigest() == "63c1310972f264e4edb75c5ba6c5f0473a948751a5253512cfc803ba2e9630a2"
            else:
                donors.append(bytes(cells[record-243:record+1]))
    old, new = donors
    local = bytearray(old) + bytearray(4)
    p = q = peak = 0
    n = 0
    while p >= 0:
        assert p < len(local) and n < 1000
        v, d, q = rules[2*q+local[p]]
        local[p] = v
        p += d
        peak = max(peak,p)
        n += 1
    assert (q, n, peak) == (0,793,245) and bytes(local[2:246]) == new
    assert old[0] == 0 and old[-1] == 1
    return old, new


def atoms(word, head):
    p = head + 1
    endpoints = []
    while word[p]:
        if word[p+1]:
            p += 2
            while word[p]:
                p += 1
            endpoints.append(p)
            p += 1
        elif word[p+2]:
            p += 3
        else:
            return endpoints, p+2, True
    return endpoints, p, False


def literal_trip(cells, h, barrier, cut):
    p, q, steps = h, 0, 0
    f = first = cut_entry = None
    while p >= h:
        assert 0 <= p < len(cells)
        if p == barrier and first is None:
            first = q
        if p == cut and cut_entry is None:
            cut_entry = q
        b = cells[p]
        rule = rules[2*q+b]
        if rule is None:
            return p, True, first, cut_entry, steps
        if q == 1 and b == 0 and f is None:
            f = p
        v, d, q = rule
        cells[p] = v
        p += d
        steps += 1
    assert q == 0 and p == h-1 and cells[p] == 0 and f is not None
    return f, False, first, cut_entry, steps


def check(W, u, old, new):
    assert W >= 4
    dyadic = W & (W-1) == 0
    assert u >= 0
    h0 = -W-2-u
    y = 3*W-1
    b = 6*W-3
    sites = [b]
    for gap_time in range(W-2,0,-1):
        sites.append(sites[-1]+3*gap_time+1)
    L = sites[-1] + 12
    shift = -h0 + 2*W + 8
    h, wall, cut = h0+shift, y+shift, L+shift
    old_record, record = cut+243, cut+245
    cells = bytearray(record+8)
    cells[h+1:cut] = bytes([1])*(cut-h-1)
    for x in [0,y,*sites]:
        cells[x+shift] = 0
    cells[cut:old_record+1] = old
    initial = bytes(48+i for i in cells[h+1:old_record+1])
    assert initial.endswith(b"1") and not any(x in initial for x in (b"000",b"0100",b"001110"))
    steps = 0
    for j in range(W):
        previous = h
        E, predicted, terminal = atoms(cells,h)
        if j == W-2:
            assert wall in E and wall+4 in E
            assert not any(wall < e < wall+4 for e in E)
            left_endpoints = [x-shift for x in E if x <= wall]
            runs = []
            for x in left_endpoints:
                if not runs or (x-runs[-1][-1]) % 3:
                    runs.append([])
                runs[-1].append(x)
            assert len(runs) == 2 and (runs[0][-1],runs[1][0]) == (0,5)
            assert all(v-w == 6 for w,v in zip(runs[1],runs[1][1:])) == dyadic
            if dyadic:
                assert bytes(cells[wall-3:wall+5]) == bytes(map(int,"11101110"))
            assert wall-h == 6*W-3+u
        boundary, halt, arrival, entry, n = literal_trip(cells,h,wall,cut)
        steps += n
        assert (predicted,terminal) == (boundary,halt)
        if j == 0:
            assert boundary == record and entry == 0
        else:
            assert entry is None
        assert bytes(cells[cut+2:record+1]) == new
        if j == W-1:
            assert (halt, arrival, boundary) == (dyadic, 3 if dyadic else 0, wall+1)
            break
        if j:
            assert boundary == sites[W-2-j]+1+shift
        assert not halt
        if j == W-2:
            assert cells[wall] == cells[wall+1] == 0
        h -= 1
        shallow, stop, at_wall, at_cut, n = literal_trip(cells,h,wall,cut)
        assert (shallow, stop, at_wall, at_cut, n) == (previous,False,None,None,3)
        steps += n
        h -= 1
    return (W,u,2*W-4,6*W-3+u,L+245,b+1,y+1,steps)


def main():
    old, new = blank_donor()
    print("Donor: trips 4334/4335; records 143/145; A entry, 793 instructions, peak offset 245.")
    print("W u prior_trips span attained_record producer_fold F0 completed_instructions")
    for W in (4,8,16,32,64,128):
        for u in (0,7):
            print(*check(W,u,old,new))
    for W in range(4,35):
        check(W,0,old,new)
    print("W=4..34: 4 first arrivals D/F0; 27 first arrivals A/successful fold.")
    print("The synthetic initial tapes have unproved blank-tape reachability.")


if __name__ == "__main__":
    main()

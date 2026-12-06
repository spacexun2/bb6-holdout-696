"""Rank-transport and record-time audit for the original #696 machine.

No dependencies or data files. All benchmark starts are generated from blank
before implementing any stated edits. An edited tape's blank reachability
is unproved. Clock counts completed instructions before a possible F0 read.
"""
from collections import Counter

MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
TABLE = tuple(None if row[i:i+3] == "---" else
              (int(row[i]), 1 if row[i+1] == "R" else -1, ord(row[i+2])-65)
              for row in MACHINE.split("_") for i in (0, 3))


def advance(word, endpoint_masks=None):
    """Whole fresh-to-fresh trip. Bit i is the cell i to the head's right.

    In the current scan segment we may coalesce ordinary atoms until a pair
    of zeros distance 1 or 2 is found. The artificial origin zero represents
    the parser boundary, not an actual read. In case 2, the next bit selects
    F0 or a completed token. Return the full new word, terminal offset, cost.
    """
    boundary = ordinary = tokens = 0
    while True:
        zeros = ~(word >> boundary) | 1
        near = zeros & ((zeros << 1) | (zeros << 2))
        close = (near & -near).bit_length()-1
        ordinary |= (zeros & ((1 << close)-2)) << boundary
        count = ordinary.bit_count()+tokens
        if (zeros >> (close-1)) & 1:
            fold = boundary+close
            if endpoint_masks is not None:
                endpoint_masks.append(ordinary)
            mask = (1 << (fold+1))-1
            holes = 1 ^ (1 << (fold-1)) ^ ordinary ^ (ordinary >> 3)
            after = ((word & ~mask) | (mask ^ holes)) << 1
            return after, fold, 3+4*(fold-1)-6*count
        if zeros >> (close+1) & 1:
            fatal = boundary+close+1
            return None, fatal, 3+3*(fatal-3)-6*count
        boundary += close+1
        tokens += 1


def literal_word(word):
    ones = {i for i in range(word.bit_length()) if (word >> i) & 1}
    p = q = n = maximum = 0
    while True:
        entry = TABLE[2*q+int(p in ones)]
        if entry is None:
            return None, p, n
        w, d, q = entry
        (ones.add if w else ones.discard)(p)
        p += d
        n += 1
        maximum = max(p, maximum)
        if p == -1:
            assert q == 0
            return sum(1 << (i+1) for i in ones), maximum, n


def residue_boundaries(z, stripes):
    """Mark first point of each ordered residue run of the site mask z."""
    boundaries = 0
    for stripe in stripes:
        selected = z & stripe
        # Arithmetic carry from 'selected' propagates across nonholes up
        # to the next hole. At a hole, carry-in tells its predecessor class.
        x = (~z) | selected
        carry_in = (x+selected) ^ x ^ selected
        boundaries |= selected & ~carry_in
    return boundaries


def rank(ones, width, stripes):
    """Width is the offset of physical R+2; head offset zero excluded."""
    z = ~ones & ((1 << (width+1))-2)
    boundaries = residue_boundaries(z, stripes)
    blocks = boundaries.bit_count()
    first = boundaries & -boundaries
    remaining = boundaries ^ first
    far = remaining & ~(z << 1)
    flags = 0
    for i in range(blocks-1):
        least = remaining & -remaining
        flags |= bool(far & least) << i
        remaining ^= least
    return blocks, flags


def stripes_for(width):
    stride = ((1 << (3*(width//3+2)))-1)//7
    return [stride << j for j in range(3)]


def rank_direct(word, width):
    holes = [p for p in range(1, width+1) if not (word >> p) & 1]
    flags = [int(b-a > 1) for a,b in zip(holes,holes[1:]) if (b-a)%3]
    return 1+len(flags), sum(v << i for i,v in enumerate(flags))


SNAPS = {5789,5856,6018,6020,6066,6067,6113,6114,7236,7294,7458,7459}


def run(seed, count, stripes, edits=()):
    k0, clock, record, word = seed
    for x in edits:
        word ^= 1 << (k0+x)
    previous = None
    drops, jumps, records, ranks, snaps, folds = Counter(), set(), [], {}, {}, {}
    for k in range(k0,k0+count):
        if k in SNAPS:
            snaps[k] = (k,clock,record,word)
        if word & 6 == 6:
            width = k+record+2
            b,v = rank(word, width, stripes)
            current = (record+2-b,v)
            if k in SNAPS:
                ranks[k] = current
            if previous is not None:
                assert current > previous
                delta = current[0]-previous[0]
                drops[delta] += 1
                if delta == 0:
                    jumps.add(v-previous[1])
            previous = current
        word, pos, cost = advance(word)
        pos -= k
        clock += cost
        if record < pos:
            records.append((k,pos))
            record = pos
        if k in SNAPS:
            folds[k] = pos
        if word is None:
            return (k,pos,record,clock),snaps,ranks,folds,drops,jumps,records
    return (k0+count,record,clock),snaps,ranks,folds,drops,jumps,records


def literal_bench(seed, end, edits=()):
    """A separate single-instruction interpreter for all spliced regression controls."""
    k,clock,record,word = seed
    base = end+16
    tape = bytearray(base+max(record+80,300))
    for i in range(word.bit_length()):
        tape[base-k+i] = (word >> i) & 1
    for x in edits:
        tape[base+x] ^= 1
    result = {}
    while k < end:
        head = base-k
        if k in SNAPS:
            packed = int(''.join('1' if b else '0' for b in reversed(tape[head:base+record+1])),2)
            result[k] = (k,clock,record,packed)
        p,q,peak = head,0,head
        while p >= head:
            op = TABLE[2*q+tape[p]]
            if op is None:
                return (k,p-base,max(record,peak-base),clock),result
            bit,d,q = op
            tape[p] = bit
            p += d
            if p > peak:
                peak = p
            clock += 1
        assert p == head-1 and q == 0
        record = max(record,peak-base)
        k += 1
    return (end,record,clock),result


def next_hole(frame, x):
    k,_,_,w = frame
    assert not ((w >> (k+x)) & 1)
    beyond = ~(w >> (k+x+1))
    return x+(beyond & -beyond).bit_length()


def fatal_producer_regression(seed, edits, expected):
    """Identify the last writer in the two required fatal controls and independently
    stop a raw execution of its reconstructed left output at the barrier."""
    t0, _, _, word = seed
    y = -27
    for x in edits:
        word ^= 1 << (t0+x)
    writer = None
    for t in range(t0,expected[0]+1):
        masks = []
        after, end, _ = advance(word,masks)
        if after is None:
            assert t == expected[0] and end-t == y+1
            break
        if end-t >= y:
            u = t+y
            mask = masks[0]
            assert u >= 0
            E = tuple(i for i in range(u+1) if mask >> i & 1)
            writer = (t,end-t,mask,E)
        word = after
    parent, fold, mask, E = writer
    span = parent+y
    assert E[-1] == span and (mask >> (span+4)) & 1
    r = 1+sum((b-a)%3 != 0 for a,b in zip(E,E[1:]))
    # Coordinates are relative to the producer head. The word at and beyond the
    # barrier is not supplied. A check BEFORE any read enforces first arrival.
    e_mask = sum(1 << i for i in E)
    holes = 1 ^ e_mask ^ (e_mask >> 3)
    offset = 1 + t-parent + 2
    tape = bytearray(offset + span)
    for i in range(span):
        tape[offset+i] = 1 ^ (holes >> i & 1)
    p, state = offset-1, 0
    left, returns = p, 0
    while p < offset+span:
        assert p >= 0
        op = TABLE[2*state+tape[p]]
        assert op is not None
        b,d,state = op
        tape[p] = b
        p += d
        if p < left:
            assert state == 0 and tape[p] == 0
            left = p
            returns += 1
    assert (t,parent,span,len(E),r,returns) == expected
    assert state == 3 and fold == 8
    print("fatal producer (edits, fatal trip, producer trip, span, endpoints, runs, intervening returns, first arrival)",
          edits,*expected,"D")


def main():
    max_trips = 100000
    stripes = stripes_for(max_trips+500)
    for word in range(0, 1<<12, 2):
        assert advance(word) == literal_word(word)
        width = word.bit_length()+2
        assert rank(word,width,stripes) == rank_direct(word,width)
    # Count actual producer/barrier pairs by ordinal number of y within O.
    # Counting a pair separately for each y is intentional.
    word = 0
    totals = Counter()
    all_barriers = 0
    by_runs = Counter()
    largest_m = Counter()
    trapped_two_run = 0
    for k in range(max_trips):
        ordinary = []
        word, _, _ = advance(word, ordinary)
        assert word is not None
        source = ordinary[0]
        barriers = source & (source >> 4)
        all_barriers += barriers.bit_count()
        if barriers:
            boundaries = residue_boundaries(source, stripes)
            if boundaries.bit_count() >= 2:
                second_bit = boundaries ^ (boundaries & -boundaries)
                second_bit &= -second_bit
                right_start = second_bit.bit_length()-1
                left_end = (source & (second_bit-1)).bit_length()-1
            while barriers:
                mark = barriers & -barriers
                barriers ^= mark
                prefix = (mark << 1)-1
                r = (boundaries & prefix).bit_count()
                by_runs[r] += 1
                largest_m[r] = max(largest_m[r], (source & prefix).bit_count())
                if r == 2 and right_start-left_end == 5:
                    block = (source & prefix) >> right_start
                    span = mark.bit_length()-1-right_start
                    # 1 + 2^6 + ... + 2^span for perfect spacing 6.
                    trapped_two_run += ((span%6 == 0) and
                                        block*63 == (1 << (span+6))-1)
        remaining = source
        for m in (1, 2, 3):
            if not remaining:
                break
            low = remaining & -remaining
            if (low << 4) & source:
                totals[m] += 1
            remaining ^= low
    assert all_barriers == 55484 and totals == {1:1, 2:4, 3:1}
    print("blank_producer_barriers", all_barriers, "first_three_endpoint_orders", sorted(totals.items()))
    assert (by_runs[1],by_runs[2],by_runs[3],max(by_runs)) == (11108,8875,7144,38)
    assert (largest_m[1],largest_m[2],trapped_two_run) == (5786,7934,0)
    print("blank_ordered_runs_counts_1_2_3",by_runs[1],by_runs[2],by_runs[3],
          "max_runs",max(by_runs),"max_endpoints_at_1_2",largest_m[1],largest_m[2],
          "D_two_run_cases",trapped_two_run)
    blank = (0,0,0,0)
    end,frames,brank,folds,drops,jumps,records = run(blank,max_trips,stripes)
    assert end == (100000,219,5279898138)
    assert drops == {0:55462,1:60,2:57,4:1} and len(jumps) == 3719
    assert sum(drops.values()) == 55580 and folds[7236] == -5
    print("blank_end", *end, "normalized_input_frames", sum(drops.values())+1)
    print("changes_in_U", sorted(drops.items()), "distinct_v_jumps_at_equal_U", len(jumps))
    waits = [(r,records[j+1][0]-k) for j,(k,r) in enumerate(records[:-1]) if r in (189,193,197)]
    assert waits == [(189,750),(193,969),(197,1289)]
    print("record_and_trips_to_next_record", waits)

    _, raw_frames = literal_bench(blank,7237)
    assert all(frames[k] == f for k,f in raw_frames.items())
    assert brank[5789] == (131,14680063) and brank[6018] == (134,26214399)
    assert brank[6020] == (134,27242282)
    print("blank_rank_at_5789_6018_6020", *(brank[k] for k in (5789,6018,6020)))
    fatal_producer_regression(frames[5789],(-29,),(7236,7190,7163,1174,14,45))
    fatal_producer_regression(frames[5789],(-29,-53),(7294,7281,7254,1222,14,12))
    cases = [(5789,(-29,),7237,(7236,-26,167,28675004)),
             (5789,(-29,-53),7295,(7294,-26,167,29104322)),
             (5856,(-29,-32,-35),7460,None)]
    for start,edits,stop,expected in cases:
        ending,f,r,ev,*_ = run(frames[start],stop-start,stripes,edits)
        raw_ending, raw_f = literal_bench(frames[start],stop,edits)
        assert raw_ending == ending and raw_f == f
        if not expected:
            assert ending == (7460,167,30435682)
        if expected:
            assert ending == expected
            assert [r[k] for k in (5789,6018,6020)] == [
                (131,14680063),(134,26214399),(134,27246378)]
            print("edited_rank_at_5789_6018_6020", edits, *(r[k] for k in (5789,6018,6020)))
        print("edited_control_end", edits, *ending)
        if edits == (-29,):
            first_frames=f
            assert ev[6113] == -34
        if start == 5856:
            assert ev[6113] == -34
            for anchor,data in ((-47,f),(-38,first_frames)):
                assert (next_hole(data[6114],anchor)-anchor)%3 == 2
            assert (f[6114][3] >> (6114-34)) == (first_frames[6114][3] >> (6114-34))
            for anchor,data,retreat in ((-47,f,4),(-38,first_frames,1)):
                before = data[6113][3]
                terminal_run = 0
                while not ((before >> (6113-35-3*terminal_run)) & 1):
                    terminal_run += 1
                assert terminal_run == retreat
                assert anchor == -35-3*retreat
                assert not ((data[6114][3] >> (6114+anchor)) & 1)
                assert ((data[6114][3] >> (6114-35)) & 1)
            assert (next_hole(f[7458],-47)+47)%3==2 and (next_hole(f[7459],-47)+47)%3==0
            print("deletion_retreats", (4,-47), (1,-38), "healing_trip",7458)
    print("Edited starts: blank-tape reachability is unproved.")


if __name__ == "__main__":
    main()

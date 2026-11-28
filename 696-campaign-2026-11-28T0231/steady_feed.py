"""Read the canonical left-facing input of the settled 96-cell band."""

from contextlib import redirect_stdout
from io import StringIO
from time import monotonic

from band96 import enumeration, generate_graph
from cascade_replay import first_episode, raw, transduce
from replacement_probe import affine, source
from steady_reachability import checkpoint
from trace_wall_roots import advanced_word


START = 1007


def main_move(rows, table, serial):
    i,mask,_,target,rank = table[serial]
    assert rank == 0
    pair = mask & (mask >> 1)
    if pair:
        assert pair.bit_length()+1 <= 94  # The three inward source bits are swept.
    growth = 2 if not pair and i in (6,18) else 0
    input_bits = (mask >> 93) & 7
    packet = ((affine(mask,source(rows[i][0],i),2) >> 96) & 3) if growth else 0
    return target,input_bits,growth,packet,not pair


def traverse(rows, table, guard):
    outcomes = set()
    for outside in (0,1):
        stack = [(START,0,0,0,outside,0,0)]
        while stack:
            node,count,total_growth,h,bit,edge_cuts,active = stack.pop()
            if node == START and count:
                outcomes.add((count,total_growth,h,edge_cuts,active))
                continue
            assert count < 35
            fringe = table[node][2]
            nxt,j,g,packet,is_active = main_move(rows,table,node)
            alternatives = {0,bit} if guard else {0}
            for b in alternatives:
                h1 = ((h ^ (h << 3) ^ j) << g) ^ packet
                next_bit = (packet & 1) if g else b ^ (j & 1)
                stack.append((nxt,count+1,total_growth+g,h1,next_bit,edge_cuts,active+int(is_active)))
                if fringe is not None and (b or not guard):
                    stack.append((fringe,count+1,total_growth,h ^ (h << 3) ^ 1,0,edge_cuts+1,active))
    return outcomes


def private_source_run(rows, table, initial_holes, deadline):
    original = 1033
    phase,mask,*_ = table[original]
    body = bytes(1-((mask >> (95-j)) & 1) for j in range(96))
    head,high = -100,216
    zeros = {head,*initial_holes}
    tape = (bytes(int(p not in zeros) for p in range(head,0)) + body +
            bytes(map(int,rows[phase][0])))
    words = {word:i for i,(word,*_) in enumerate(rows)}
    names = {(i,w):row for row,(i,w,*_) in enumerate(table)}
    changes = 0
    outlets = []
    steps = 0
    for _ in range(240):
        assert monotonic()<deadline and steps<500_000
        current,outside = checkpoint(tape,head,high,words,names)
        new,elapsed,f,_,stop = transduce(tape)
        assert raw(tape)==(new,elapsed,f) and new is not None
        assert not any(head+p < high-212 for p in f)
        following_high = max(high,head+stop)
        successor,_ = checkpoint(new,head-1,following_high,words,names)
        if successor != current:
            assert successor == table[current][3]
            changes += 1
            if current==1025:
                outlet = high-216
                assert outside & 7 == 0 and head+stop-1==outlet+10
                endpoint = outlet-2
                assert new[endpoint-head+1]==0
                assert all(new[p-head+1]==1 for p in range(outlet-1,outlet+14))
                assert new[outlet+14-head+1]==0
                outlets.append(endpoint)
            if changes==63:
                steps += elapsed
                break
        tape,head,high,steps = new,head-1,following_high,steps+elapsed
    assert len(outlets)==2 and outlets[1]-outlets[0]==4
    return steps,outlets


def replay_departed_companion(table):
    _, mask, *_ = table[1031]
    recorded = [p for p in range(46) if (mask >> (95-p)) & 1]
    assert recorded == [11,14,17,26,32,35,45]
    initial = sum(1 << ((35-p)//3) for p in [-1,*recorded[:-1]])
    head = -80
    for age, (packed,jump) in enumerate(((1,4),(2,4),(1,2),(5,6))):
        marker = -3-3*age
        right = 45-3*age
        word = advanced_word(initial,age)
        lane = [35-3*j for j in range(word.bit_length()-1,-1,-1) if (word >> j) & 1]
        assert lane[0] == marker+2 and (lane[packed]-lane[0])//3 == jump > 3-age
        holes = {head,marker-3,marker,right,right+9,*lane}
        tape = bytes(int(p not in holes) for p in range(head,right+30))
        result,elapsed,f,_,_ = transduce(tape)
        assert raw(tape) == (result,elapsed,f) and result is not None
        assert first_episode(tape,f[0]) == (packed,"resolves at missing hole")
    print("All four synthetic first contacts of the departed companion resolve inside its lane.")


def main():
    with redirect_stdout(StringIO()):
        table,_ = enumeration()
        rows = generate_graph()
    liberal = traverse(rows,table,False)
    strict = traverse(rows,table,True)
    assert len(liberal) == 8
    assert strict == {(31,4,0x20100804820000122cb4c02,0,14)}
    print("Settled abstract routes over one period before the physical fringe guard:",len(liberal))
    print("Permitted route after the guard: 31 visible moves, 14 active visits, growth 4.")
    print("Constant term of the uninterrupted exterior update:",hex(next(iter(strict))[2]))
    first_growth = main_move(rows,table,1033)
    second_growth = main_move(rows,table,1006)
    assert (first_growth[2:4],second_growth[2:4]) == ((2,0),(2,2))
    print("Exact canonical physical growth packets: 11 at phase 18 and 01 at phase 6.")
    deadline = monotonic()+30
    for initial in ((),(-1,),(-15,-14,-11,-8)):
        steps,outlets = private_source_run(rows,table,initial,deadline)
        print(f"Private raw start with outside holes {initial}: {steps:,} steps through two cycles, "
              f"outgoing endpoints {outlets}.")
    replay_departed_companion(table)


if __name__ == "__main__":
    main()

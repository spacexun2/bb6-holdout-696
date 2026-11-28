"""Bounded macro replay to locate the first settled #696 source cycles."""

from contextlib import redirect_stdout
from io import StringIO
from time import monotonic

from band96 import enumeration, generate_graph
from cascade_replay import transduce, raw


STEP_CEILING = 350_000_000
TRIP_CEILING = 26_000
START = 1007


def checkpoint(tape, head, high, windows, names):
    at = high-120-head
    word = "".join(map(str,(tape+b"\0"*121)[at:at+121]))
    mask = sum((1-tape[at-1-j]) << j for j in range(96))
    vertex = names[windows[word],mask]
    outside = sum((1-tape[at-97-j]) << j for j in range(12))
    return vertex,outside


def main():
    with redirect_stdout(StringIO()):
        graph = generate_graph()
        table,_ = enumeration()
    windows = {word:i for i,(word,_,_) in enumerate(graph)}
    names = {(phase,mask):i for i,(phase,mask,*_) in enumerate(table)}
    deadline = monotonic()+100
    tape,head,high,steps = b"\0",0,0,0
    mode = None
    first_settled = None
    first_guard = None
    path = []
    last = None
    checks = 0
    seen_periods = []
    external_edits = 0
    visible = active_count = 0
    last_rank = None
    for trip in range(-1,TRIP_CEILING):
        if steps > STEP_CEILING or monotonic() > deadline:
            break
        out,elapsed,f_reads,atoms,stop = transduce(tape)
        assert out is not None and stop is not None
        if steps+elapsed > STEP_CEILING:
            break
        if trip>=4058:
            assert not any(head+p < high-212 for p in f_reads)
            i,bits = checkpoint(tape,head,high,windows,names)
            phase,_,fringe,main,rank = table[i]
            last_rank = rank
            if mode is None:
                assert trip==4058 and steps==9_224_817 and i==0
                mode = i
            if i != mode:
                old = table[mode]
                assert i in (old[2],old[3])
                visible += 1
                active_count += int(old[0] != phase)
                if first_guard is not None:
                    assert i == old[3]
                    path.append(mode)
                if rank==0 and first_settled is None:
                    first_settled = (trip,steps,i)
                    print("First rank-zero row:",first_settled,flush=True)
                if first_guard is None and mode==1033:
                    assert i==1034 and bits & 1 == 0
                    first_guard = (trip,steps)
                    print("First physically guarded phase-6 entry:",first_guard,flush=True)
                elif i==START and first_guard is not None:
                    if len(path)==31:
                        seen_periods.append((trip,steps))
                        print("Finished one full physical source period:",seen_periods[-1],
                              "observed edits to the outer 12 cells so far",external_edits,flush=True)
                    path.clear()
                mode = i
            elif first_guard is not None and last is not None and bits!=last:
                external_edits += 1
            last = bits
            if ((trip+1) % 2048 == 0 or (first_guard is not None and
                                        len(path) > 0 and (trip+1) % 17 == 0)):
                assert raw(tape) == (out,elapsed,f_reads)
                checks += 1
            if len(seen_periods) == 2:
                break
        steps += elapsed
        high = max(high,head+stop)
        head -= 1
        tape = out
    else:
        trip = TRIP_CEILING
    print("Stop at",trip,steps,"raw-equivalent steps; verified cycles",
          len(seen_periods),"and independent one-trip spot checks",checks,flush=True)
    print("Visible moves:",visible,"active visits:",active_count,"last observed rank:",last_rank,flush=True)


if __name__ == "__main__":
    main()

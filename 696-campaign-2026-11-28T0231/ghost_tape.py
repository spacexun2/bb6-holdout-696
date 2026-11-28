"""Replay the padded full-row stencil with an exact moving left marker."""

from collections import Counter
from time import monotonic

from cascade_replay import checkpoints, parse


def virtual_step(tape, head, high, cut):
    """The left exterior is padded by ones up to and including its A marker."""
    first = tape.index(0,head+1,cut+1)
    assert first >= head+3
    clear_marker = first == head+3
    new_head = head-1 if clear_marker else head-2
    new_high = max(high,cut+1)
    upto = new_high+6

    def hole(p):
        return int(p>head and tape[p] == 0)

    def updated(p):
        z = (hole(p) ^ (hole(p+3) if p+3 <= cut else 0)
             ^ (p == cut) ^ (p == cut+1) ^ (clear_marker and p == head))
        return 1-z

    return new_head, new_high, upto, bytes(updated(p) for p in range(new_head+1,upto)), clear_marker


def check():
    pending = None
    deadline = monotonic()+60
    stats = Counter()

    def observe(k, steps, tape, lo, hi):
        nonlocal pending
        assert monotonic() < deadline and steps <= 35_000_000
        if tape[lo+1] == 0:
            return  # The forced three-instruction shallow normalization.
        if pending is not None:
            new_head,new_high,upto,expected,cleared = pending
            assert (lo,hi) == (new_head,new_high)
            assert tape[lo+1:upto] == expected
            stats["ordinary deep steps with leading correction" if cleared else
                  "ordinary deep steps with forced short normalization"] += 1
        pending = None
        _,atoms,stop,_,f = parse(bytes(tape[lo:hi+7]))
        assert atoms and stop is not None
        if f:
            stats["deep token trips excluded from the ordinary stencil"] += 1
            return
        q = lo+stop-1
        assert tape[q:q+2] == b"\0\0"
        pending = virtual_step(tape,lo,hi,q)

    final = None
    for final in checkpoints(8000,observe):
        pass
    print(f"Padded full rows compared independently through {final[1]:,} raw steps:")
    for kind,count in sorted(stats.items()):
        print(f"  {kind}: {count}")


if __name__ == "__main__":
    check()

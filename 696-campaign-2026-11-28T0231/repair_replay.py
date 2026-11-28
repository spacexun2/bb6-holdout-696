"""Verify the fixed-span D1 repair recurrence on explicit #696 tapes."""

from contextlib import redirect_stdout
from io import StringIO
from time import monotonic

from cascade_replay import generate_graph, raw, transduce
from trace_wall_roots import advanced_word, factor


def hole(tape, local):
    assert local >= 0
    return local >= len(tape) or tape[local] == 0


def ancestors(n, repairs):
    """Recover the exact same-span inputs, starting from a packed target."""
    targets = [(1 << n)-1]
    for m, jump in reversed(repairs):
        assert 1 <= m < jump < n
        valuation, odd_part = factor(targets[-1])
        assert jump <= valuation
        residual = advanced_word(odd_part, valuation-jump)
        assert residual.bit_length() == n-jump
        targets.append((((1 << m)-1) << (n-m)) ^ residual)
    return list(reversed(targets))


def check(n, repairs, right_tail, deadline):
    """Each listed contact repairs safely, followed by F0 on the packed target."""
    words = ancestors(n, repairs)
    clock = sum(jump for _, jump in repairs)
    q = 2
    b = q+3*(n-1)
    right_marker = b+1+3*clock
    cut = right_marker+3*(clock+11)
    left = -4*clock-45
    positions = {left,-3,0,right_marker,cut-2}
    positions.update(b-3*j for j in range(n) if (words[0] >> j) & 1)
    tape = bytes(int(p not in positions) for p in range(left,cut))+right_tail
    contacts = {0: 0}
    age = 0
    for index, (_, jump) in enumerate(repairs, start=1):
        age += jump
        contacts[age] = index
    visits = 0
    successes = 0
    while visits <= clock:
        assert monotonic()<deadline
        out,steps,f,atoms,_ = transduce(tape)
        assert (out,steps,f)==raw(tape)
        if atoms or f:
            lane = sum(hole(tape,b-3*j-left) << j for j in range(n))
            assert hole(tape,-left) and hole(tape,right_marker-3*visits-left)
            contact = contacts.get(visits)
            if visits == clock:
                assert lane == words[-1] and out is None
                assert [left+p for p in f] == list(range(q+1,b+2,3))
                print(f"Span {n}, repairs {repairs}: fatal after {successes+steps:,} raw steps.")
                return
            if contact is not None:
                m, _ = repairs[contact]
                assert lane == words[contact]
                assert [left+p for p in f[:m]] == list(range(q+1,q+3*m+1,3))
                assert out is not None
                residual = lane ^ (((1 << m)-1) << (n-m))
            else:
                assert lane == advanced_word(residual,visits-last_contact)
                assert out is not None and not any(left+p <= b+1 for p in f)
            if contact is not None:
                last_contact = visits
            visits += 1
        assert out is not None
        successes += steps
        assert successes < 100_000
        tape = out
        left -= 1
    raise AssertionError("Repair example exceeded the exact trip budget")


def check_predecessor_congruence():
    cases = 0
    for power in (4,8,16,32,64,128):
        for odd in (1,3,5,7):
            n = odd*power
            for jump in range(2,power):
                required_run = 3 if jump == power-1 else 2 if jump == power-2 else 0
                for m in range(1,jump):
                    predecessor, _ = ancestors(n, ((m,jump),))
                    valuation, _ = factor(predecessor)
                    assert (valuation >= 2) == (m%4 == required_run)
                    if valuation >= 2:
                        assert jump >= 5
                    if power == 4:
                        assert valuation < 2
                    cases += 1
    print(f"Double-repair predecessor congruences checked on {cases:,} exact words.")


def main():
    deadline = monotonic()+35
    with redirect_stdout(StringIO()):
        word = bytes(map(int,generate_graph()[5][0]))
    for n,m,jump in ((4,1,2),(8,2,3),(16,4,6),(32,7,11),(64,11,15)):
        check(n,((m,jump),),word,deadline)
    check(8,((1,2),(3,7)),word,deadline)
    check_predecessor_congruence()


if __name__ == "__main__":
    main()

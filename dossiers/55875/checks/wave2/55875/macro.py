"""Exact conditional A/D macro rules for Shawn 55875 and its representative."""
import argparse
from collections import Counter
from itertools import product
from time import monotonic

from trace import ORIGINAL, REPRESENTATIVE


class OpenCase(Exception):
    pass


def prefix(right, length):
    return right[:length].ljust(length, '0')


def word(leading, suffix=''):
    return (leading+suffix).rstrip('0')


def split_blocks(left):
    base = left.rstrip('x')
    return base, len(left)-len(base)


def macro(left, control, right, representative=False):
    """left encodes (10|1110)* before the final 1. right includes the scanned bit."""
    first, second, third, fourth = prefix(right, 4)
    next_control = 'A' if second == '1' else 'D'
    if first == '1':
        cost = 2 if control == 'A' and not representative else 4
        return left+'x', next_control, right[2:], cost, control+'1'+second
    if control == 'D':
        base, count = split_blocks(left)
        if base:
            return base[:-1]+'x'*(count+3), next_control, right[2:], 6*count+16, 'D0-y'
        return '', 'A', word('01'*(count+1), right[1:]), 2*count+5, 'D0-edge'
    if second == '1' and third == '0':
        return left+'y', 'A' if fourth=='1' else 'D', right[4:], 4, 'A01'+third+fourth
    if second == '0':
        extra, new_head, rest, kind = 0, '0010', right[2:], 'A00'
    elif fourth == '0':
        extra, new_head, rest, kind = 8, '000101', right[4:], 'A0110'
    else:
        raise OpenCase('A0111: an even run would enter the left word')
    base, count = split_blocks(left)
    if base:
        return base[:-1]+'x'*(count+1), 'A', word(new_head, rest), 6*count+10+extra, kind+'-y'
    if count:
        return '', 'A', word('01'*(count-1)+'1'+new_head, rest), 2*count+7+extra, kind+'-edge'
    raise OpenCase(kind+': left word empty, concrete C0 possible')


def decode_machine(m):
    return {q: [row[:3],row[3:]] for q,row in zip('ABCDEF',m.split('_'))}


def local_position(left, right):
    body = left.replace('x','10').replace('y','1110')+'1'
    tape = {k-len(body) for k, bit in enumerate(body) if bit=='1'}
    tape.update(k for k, bit in enumerate(right) if bit=='1')
    return tape


def exact(rules, tape, h, q, n):
    for _ in range(n):
        token = rules[q][int(h in tape)]
        if token == '---':
            raise OpenCase(f'concrete halt: {q} at {h}')
        if token[0]=='1':
            tape.add(h)
        else:
            tape.discard(h)
        h += 1 if token[1]=='R' else -1
        q = token[2]
    return q,h


def verify_prefix(steps=125_000):
    total = 0
    for rep, m in enumerate((ORIGINAL, REPRESENTATIVE)):
        rules = decode_machine(m)
        tape = set()
        q,h = exact(rules,tape,0,'A',6)
        left,right,t = '', '1',6
        assert local_position(left,right) == {k-h for k in tape} and q=='A'
        counts = Counter()
        while True:
            new_left, new_state, new_right, cost, tag = macro(left,q,right,bool(rep))
            if t+cost > steps:
                break
            q,h = exact(rules,tape,h,q,cost)
            t += cost
            counts[tag] += 1
            assert q == new_state
            assert local_position(new_left,new_right) == {k-h for k in tape}, (m,t,tag)
            left,right = new_left,new_right
        total += t
        print(f'blank-prefix exact cross-check representative={bool(rep)} instructions={t} head={h} {dict(sorted(counts.items()))}')
    return total


def verify_small_templates():
    total = checked = 0
    for rep,m in enumerate((ORIGINAL, REPRESENTATIVE)):
        rules = decode_machine(m)
        for left_length in range(5):
            for blocks in product('xy', repeat=left_length):
                left = ''.join(blocks)
                for q in 'AD':
                    for bits in product('01', repeat=6):
                        right = ''.join(bits).rstrip('0')
                        try:
                            l2,q2,r2,cost,tag = macro(left,q,right,bool(rep))
                        except OpenCase:
                            continue
                        tape = local_position(left,right)
                        new_q,h = exact(rules,tape,0,q,cost)
                        assert q2==new_q and local_position(l2,r2)=={k-h for k in tape}, (m,left,q,right,tag)
                        total += cost
                        checked += 1
    print(f'finite small-template cross-check cases={checked} instructions={total}')
    return total


def run_macros(limit):
    left,q,right = '', 'A','1'
    ticks = 6
    counts = Counter()
    edges = Counter()
    deadline = monotonic()+12
    for i in range(limit):
        if i % 512 == 0 and monotonic() >= deadline:
            print('macro wall-time cap')
            break
        try:
            l2,q2,r2,cost,tag = macro(left,q,right)
        except OpenCase as error:
            print('OPEN',i,ticks,q,'W=',left[:100], 'right=',prefix(right,40),str(error))
            return
        counts[tag]+=1
        if tag.endswith('-edge'):
            edges[tag, len(left)] += 1
            if sum(edges.values())<=36:
                print(f'edge {i=} {ticks=} {tag} left={left[:40]} ({len(left)}) {q} {prefix(right,40)} -> {q2} {prefix(r2,40)}')
        left,q,right = l2,q2,r2
        ticks += cost
    print(f'FINITE macros={sum(counts.values())} equivalent_original_instructions={ticks} left_blocks={len(left)} right_bits={len(right)}')
    print('counts',dict(sorted(counts.items())))
    print('edge count',sum(edges.values()))
    for tag in sorted({k[0] for k in edges}):
        lengths = sorted(k[1] for k in edges if k[0]==tag)
        print('edge type', tag, 'lengths', lengths[:40], 'max', max(lengths))
    return left,q,right


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--macros', type=int, default=40_000)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    if not 0 <= args.macros <= 100_000:
        parser.error('macro bound is 0..100000')
    if args.verify:
        print('raw verifier instructions', verify_prefix()+verify_small_templates())
    if args.macros:
        run_macros(args.macros)


"""Batched acceleration of the conditional macros in macro.py (no raw steps)."""
from collections import deque
from time import monotonic
import argparse

from macro import macro


class Right:
    def __init__(self, bits=''):
        self.runs = deque((bit,1) for bit in bits.rstrip('0'))

    def prepend(self, *pieces):
        for pattern, count in reversed(pieces):
            if not count:
                continue
            if self.runs and self.runs[0][0]==pattern:
                count += self.runs.popleft()[1]
            self.runs.appendleft((pattern,count))

    def push_literal(self, bits):
        self.prepend(*((bit,1) for bit in bits))

    def peek(self, count):
        result = []
        for pattern, size in self.runs:
            take = min(count, size*len(pattern))
            result.append((pattern*((take+len(pattern)-1)//len(pattern)))[:take])
            count -= take
            if not count:
                break
        return ''.join(result)+'0'*count

    def drop(self, count):
        while count and self.runs:
            pattern, size = self.runs.popleft()
            width = len(pattern)
            length = width*size
            if count >= length:
                count -= length
                continue
            complete, partial = divmod(count,width)
            self.prepend((pattern,size-complete-bool(partial)))
            if partial:
                self.push_literal(pattern[partial:])
            break

    def match_length(self, period):
        matched = 0
        for pattern, size in self.runs:
            length = len(pattern)*size
            for i in range(min(length,2)):
                if pattern[i%len(pattern)] != period[(matched+i)%len(period)]:
                    return matched+i
            matched += length
        if period=='0':
            return None
        return matched+int(period[matched%len(period)]=='0')

    def expand(self):
        return ''.join(pattern*size for pattern,size in self.runs).rstrip('0')

    def pure_alternating(self):
        length = self.match_length('01')
        if length < 2:
            return None
        total = sum(len(pattern)*n for pattern,n in self.runs)
        for pattern, n in reversed(self.runs):
            if '1' in pattern:
                total -= len(pattern)-1-pattern.rfind('1')
                break
            total -= len(pattern)*n
        if length >= total:
            return length//2
        return None


def left_push(runs, token, n=1):
    if n:
        if runs and runs[-1][0]==token:
            n += runs.pop()[1]
        runs.append((token,n))


def expand_left(left):
    return ''.join(token*count for token,count in left)


def transition(left, q, r):
    first,second,third,fourth = r.peek(4)
    if first=='1':
        if q=='D' and second=='0':
            n = r.match_length('10')//2
            left_push(left,'x',n)
            r.drop(2*n)
            return 'D',4*n,n,'D10'
        left_push(left,'x')
        r.drop(2)
        return ('A' if second=='1' else 'D'),(2 if q=='A' else 4),1,q+'1'+second

    if q=='A' and second=='1' and third=='0':
        if fourth=='1':
            n = r.match_length('01')//4
            left_push(left,'y',n)
            r.drop(4*n)
            return 'A',4*n,n,'A0101'
        left_push(left,'y')
        r.drop(4)
        return 'D',4,1,'A0100'

    if q=='A' and second==third==fourth=='1':
        raise ValueError('A0111')

    x = left.pop()[1] if left and left[-1][0]=='x' else 0
    if q=='D':
        if not left:
            r.drop(1)
            r.prepend(('01',x+1))
            return 'A',2*x+5,1,'D0-edge'
        y = left.pop()[1]
        zeros = r.match_length('0')
        repeats = y if zeros is None else min(y,max(1,zeros//2))
        left_push(left,'y',y-repeats)
        left_push(left,'x',x+3*repeats)
        r.drop(2*repeats)
        cost = repeats*(6*x+16)+9*repeats*(repeats-1)
        return ('A' if second=='1' else 'D'),cost,repeats,'D0-y'

    special = second=='1'
    if not left and not x:
        raise ValueError('concrete C0: A0110 with empty W' if special else 'concrete C0: A00 with empty W')
    r.drop(4 if special else 2)
    if not left:
        r.push_literal('1000101' if special else '10010')
        r.prepend(('01',x-1))
        return 'A',2*x+(15 if special else 7),1,('A0110' if special else 'A00')+'-edge'

    y = left.pop()[1]
    repeats = 1 if special else y
    left_push(left,'y',y-repeats)
    left_push(left,'x',x+repeats)
    if special:
        r.push_literal('000101')
    else:
        r.prepend(('0',2),('10',repeats))
    cost = repeats*(6*x+10)+3*repeats*(repeats-1)+(8 if special else 0)
    return 'A',cost,repeats,('A0110' if special else 'A00')+'-y'


def verify():
    w,q,u = '', 'A','1'
    left,r = [],Right(u)
    for call in range(130):
        next_q,cost,n,kind = transition(left,q,r)
        check_cost = 0
        for _ in range(n):
            w,q,u,part,_ = macro(w,q,u)
            check_cost += part
        assert (expand_left(left),next_q,r.expand(),cost)==(w,q,u,check_cost), (call,kind,n)
    print('batched cross-check passed: 130 groups vs individual conditional macros')


def run(limit):
    left,q,r = [],'A',Right('1')
    tick,macros = 6,0
    previous_pure = None
    bells = 0
    deadline = monotonic()+15
    for call in range(limit):
        if call % 128 == 0 and monotonic() >= deadline:
            print('time cap')
            break
        if q=='A' and not left:
            n = r.pure_alternating()
            if n is not None:
                bells += 1
                if bells<=42 or bells%100==0:
                    print(f'PURE {bells=} {call=} {n=} {tick=} from {previous_pure}')
                previous_pure = n
        before = r.peek(12)
        try:
            q,cost,n,kind = transition(left,q,r)
        except ValueError as error:
            print(f'OPEN {call=} {macros=} {tick=} {q=} left={left[-12:]} right={before} last_pure={previous_pure} {error}')
            return
        if kind.startswith('A0110') and call>=100 and (bells<=42 or bells%100==0):
            print(f'FOLD {call=} {tick=} {bells=} prefix={before} {kind=} left_suffix={left[-4:]}')
        tick += cost
        macros += n
    print(f'FINITE grouped_calls={call+1} {bells=} {macros=} {tick=}')


if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--groups',type=int,default=6000)
    args = p.parse_args()
    if not 1 <= args.groups <= 6000:
        p.error('groups must be 1..6000')
    verify()
    run(args.groups)


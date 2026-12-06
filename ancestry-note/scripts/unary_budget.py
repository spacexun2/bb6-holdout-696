"""The unary-trip-budget halting language of BB(6) #696: raw controls.

Each trajectory starts at an artificial fresh word whose blank-tape
reachability is unproved. All branches up through the stated budget are run
from the literal six-state table. No transition beyond that budget is claimed
for the non-dyadic widths. Python 3, standard library only.
"""
from collections import Counter

MACHINE = '1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB'
TABLE = []
for row in MACHINE.split('_'):
    for start in (0, 3):
        code = row[start:start+3]
        TABLE.append(None if code == '---' else
                     (int(code[0]), 1 if code[1] == 'R' else -1, ord(code[2])-65))


def genuine_donor():
    origin = 5000
    tape = bytearray(origin+300)
    pos = high = low = origin
    state = 0
    words = []
    arrivals = []
    exit_time = None
    for clock in range(1, 10505526):
        write, move, state = TABLE[2*state+tape[pos]]
        tape[pos] = write
        pos += move
        if pos > high: high = pos
        if pos < low: low = pos
        if clock > 10492038:
            if pos == origin-100 and move == 1:
                arrivals.append((clock,state))
            if arrivals and pos == origin-101 and exit_time is None:
                exit_time = clock
        if clock in (10492038,10505525):
            expected = (-4334,143) if not words else (-4335,145)
            assert state == 0 and pos == low and (pos-origin,high-origin) == expected
            words.append(bytes(tape[high-243:high+1]))
    assert len(arrivals) == 1 and arrivals[0][1] == 0 and exit_time-arrivals[0][0] == 793
    return tuple(''.join(map(str,word)) for word in words)


def run_width(width, donor=None):
    W = width
    h, y, b, c = -W-2, 3*W-1, 6*W-3, 12*W+30
    L = c+6*(W-2)
    prefix = '1'*(W+1)+'0'+'1'*(3*W-2)+'0'+'1'*(3*W-3)+'0'+'1'*(6*W+32)
    if donor is None:
        record = c+6*W+1
        word = prefix+'01'*(3*W+1)
        holes = {0, y, b} | set(range(c, c+6*W+1, 2))
        target = 21*W+32
    else:
        record = L+243
        word = prefix+'01'*(3*W-6)+donor[0]
        holes = {0,y,b} | set(range(c,L,2)) | {L+i for i,v in enumerate(donor[0]) if v=='0'}
        target = 21*W+264
    assert len(word) == record-h and word.endswith('1') and '00' not in word
    assert all((word[i-h-1]=='0') == (i in holes) for i in range(h+1, record+1))
    offset = 4*W+16
    tape = bytearray(offset+record+4)
    tape[offset+h+1:offset+record+1] = bytes(map(int, word))
    assert len(word) == 19*W+(33 if donor is None else 263)
    high = record
    head = h
    lengths = {record-head}
    for dispatch in range(1, 2*W):
        state, pos, fold = 0, head, None
        first_y = None
        arrivals_L = []
        exit_L = None
        ticks = 0
        while True:
            if pos == y and first_y is None: first_y = state
            read = tape[offset+pos]
            action = TABLE[2*state+read]
            if action is None: break
            if fold is None and state == 1 and not read: fold = pos
            write, direction, state = action
            tape[offset+pos] = write
            pos += direction
            ticks += 1
            if pos > high: high = pos
            if donor is not None and pos == L and direction == 1:
                arrivals_L.append((ticks,state))
            if arrivals_L and pos == L-1 and exit_L is None: exit_L = ticks
            assert 0 <= pos+offset < len(tape)
            if pos == head-1:
                assert state == 0
                break
        halted = action is None
        if donor is None:
            assert high == record
        else:
            changed = dispatch >= 2*W-3
            assert high == record+2*int(changed)
            assert bytes(tape[offset+high-243:offset+high+1]) == bytes(map(int,donor[int(changed)]))
            if dispatch == 2*W-3:
                assert len(arrivals_L) == 1 and arrivals_L[0][1] == 0
                assert exit_L-arrivals_L[0][0] == 793
            else: assert not arrivals_L
        if not halted:
            lengths.add(high-(head-1))
        if dispatch == 2*W-1:
            dyadic = W & (W-1) == 0
            assert halted == dyadic
            assert (pos == y+1 if halted else fold == y+1)
            assert first_y == (3 if dyadic else 0)
            assert (target in lengths) == (not dyadic)
            assert max(lengths) == target-int(dyadic)
            return 'F0' if halted else 'fold'
        assert not halted
        if dispatch%2:
            j = (dispatch-1)//2
            assert fold == (L+245 if donor is not None and j==W-2 else c+6*j+4)
        else:
            assert fold == head+1
        head -= 1
    raise AssertionError('budget not reached')


def main():
    widths = [*range(4,65), 127, 128, 129]
    answer = {w:run_width(w) for w in widths}
    counts = Counter(answer.values())
    print('widths tested: 4..64, 127, 128, 129')
    print('F0 widths on dispatch 2W-1:', ' '.join(str(w) for w in widths if answer[w]=='F0'))
    print(f'exactly {counts["F0"]} F0 and {counts["fold"]} returns on the designated dispatch')
    print('all preceding deep and shallow fold coordinates checked from the literal table')
    print('reachable complete length 21W+32 occurs exactly on the 58 nondyadic test widths')
    donor = genuine_donor()
    protected = {w:run_width(w,donor) for w in widths}
    assert protected == answer
    print('fixed genuine collar: 64 cases, same 6 F0 / 58 returns; length 21W+264 on exactly the nondyadic widths')
    print('Synthetic starts; blank-tape reachability is unproved.')

if __name__ == '__main__':
    main()

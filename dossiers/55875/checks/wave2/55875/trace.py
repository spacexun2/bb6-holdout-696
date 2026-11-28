from collections import Counter

ORIGINAL = '1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA'
REPRESENTATIVE = '1RB0LB_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA'
LIMIT = 75_000

def compact(bits):
    i = 0
    result = []
    while i < len(bits):
        if i + 1 < len(bits) and bits[i] != bits[i+1]:
            j = i + 2
            while j < len(bits) and bits[j] != bits[j-1]:
                j += 1
            pairs = (j - i) // 2
            if pairs >= 3:
                result.append(f'({bits[i:i+2]})^{pairs}')
                i += pairs * 2
                continue
        result.append(bits[i])
        i += 1
    return ''.join(result)

def trace(machine):
    tape = set()
    q = 'A'
    h = 0
    rules = {(q, b): row[b*3:b*3+3] for q, row in zip('ABCDEF',machine.split('_')) for b in (0,1)}
    counts = Counter()
    shapes = Counter()
    reach_left = reach_right = 0
    past = ''
    print('MACHINE', machine)
    for t in range(LIMIT+1):
        b = int(h in tape)
        token = rules[q, b]
        if t in (0,25,100,1000,10000,LIMIT) or (counts[q,b]<28 and q in 'AC') or token == '---':
            a = min(tape | {h, h-2})
            z = max(tape | {h, h+2})
            left = compact(''.join('1' if k in tape else '0' for k in range(a,h)))
            right = compact(''.join('1' if k in tape else '0' for k in range(h+1,z+1)))
            print(f'{t:6} h={h:4} [{a:4},{z:4}] {left:30} {q}{b} {right:30} from {past}')
        if token == '---' or t == LIMIT:
            print('total instructions', t, 'configuration', q,b, 'head extrema',reach_left,reach_right)
            print('usage', sorted(counts.items()))
            print('C contexts using two cells on each side, stem',sorted(shapes.items()))
            return
        if q=='C':
            context=''.join('1' if k in tape else '0' for k in range(h-2,h+3))
            shapes[past[:2],context]+=1
        counts[q,b]+=1
        past=f'{q}{b}>{token}'
        if token[0]=='1':
            tape.add(h)
        else:
            tape.discard(h)
        h += 1 if token[1]=='R' else -1
        reach_left = min(h,reach_left)
        reach_right = max(h,reach_right)
        q = token[2]

if __name__ == '__main__':
    for machine in (ORIGINAL, REPRESENTATIVE):
        trace(machine)


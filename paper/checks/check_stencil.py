import random
exec(open('check_transducer.py').read().split('random.seed')[0])
random.seed(4); bad=0; cells=0
for trial in range(5000):
    atoms=[random.choice([2,3,4,5,6,7]) for _ in range(random.randint(1,8))]
    body=[x for a in atoms for x in atom(a)]
    old={1+i:b for i,b in enumerate(body)}; d=1+len(body); old[d]=0
    tail=[random.randint(0,1) for _ in range(4)]
    for i,b in enumerate(tail): old[d+1+i]=b
    tape=dict(old); q,h='A',0
    while True:
        w,m,q2=T[(q,tape.get(h,0))]; tape[h]=w; h+=m; q=q2
        if h==-1 and q=='A': break
    zo=lambda x: {d:0,d+1:0,d+2:1}.get(x, 1-old.get(x,0))
    for x in range(1,d+1):
        cells+=1
        exp = zo(x)^zo(x+3) if x<d else 0
        if (1-tape.get(x,0))!=exp: bad+=1
print('cells',cells,'mismatches',bad)

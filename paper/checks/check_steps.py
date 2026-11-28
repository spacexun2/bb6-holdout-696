import random
exec(open('check_transducer.py').read().split('random.seed')[0])
random.seed(2); bad=0
for trial in range(5000):
    atoms=[random.choice([2,3,4,5,6,7]) for _ in range(random.randint(0,8))]
    body=[x for a in atoms for x in atom(a)]
    tape={1+i:b for i,b in enumerate(body)}; d=1+len(body); tape[d]=0
    q,h,steps='A',0,0
    while True:
        w,m,q2=T[(q,tape.get(h,0))]; tape[h]=w; h+=m; q=q2; steps+=1
        if h==-1 and q=='A': break
    L=d; k=len(atoms)
    if steps!=4*L-1-6*k: bad+=1; print(atoms,steps,4*L-1-6*k)
print('mismatches',bad)

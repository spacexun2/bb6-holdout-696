import random
T={('A',0):(1,1,'B'),('A',1):(1,-1,'B'),('B',0):(1,-1,'C'),('B',1):(0,1,'D'),
   ('C',0):(0,-1,'E'),('C',1):(1,-1,'A'),('D',0):(0,1,'F'),('D',1):(1,1,'A'),
   ('E',0):(1,-1,'E'),('E',1):(0,-1,'A'),('F',1):(0,1,'B')}
def atom(a): return [1]*a+[0] if a!='T' else [1,0,1]
def expect(atoms):
    out=[]; 
    for i,a in enumerate(atoms):
        nxt=atoms[i+1] if i+1<len(atoms) else None
        r=1 if (nxt is None or nxt==2) else 0
        if a=='T': out+= [1,1,1-r]
        elif a==2: out+=[1,1,r]
        else: out+=[1]*(a-3)+[0,1,1,r]
    marker=1 if (not atoms or atoms[0]==2) else 0
    return marker,out
random.seed(1); bad=0; n=0
for trial in range(20000):
    k=random.randint(0,7)
    atoms=[]
    for _ in range(k):
        atoms.append(random.choice([2,3,4,5,6,7,'T']))
    if atoms and atoms[0]=='T': atoms[0]=2   # T needs B1 so fine anyway; keep general below
    body=[x for a in atoms for x in atom(a)]
    tail=[random.randint(0,1) for _ in range(5)]
    tape={}
    for i,b in enumerate(body): tape[1+i]=b
    d=1+len(body); tape[d]=0
    for i,b in enumerate(tail): tape[d+1+i]=b
    left=[random.randint(0,1) for _ in range(4)]
    for i,b in enumerate(left): tape[-2-i]=b
    tape[-1]=0; tape[0]=0
    q,h,steps='A',0,0
    while True:
        if (q,tape.get(h,0)) not in T: break
        w,m,q2=T[(q,tape.get(h,0))]; tape[h]=w; h+=m; q=q2; steps+=1
        if h==-1 and q=='A' and steps>1: break
        if steps>10**5: break
    n+=1
    mk,out=expect(atoms)
    got=[tape.get(1+i,0) for i in range(len(body))]
    ok=(q=='A' and h==-1 and tape[0]==mk and got==out and tape[d]==1
        and [tape.get(d+1+i,0) for i in range(5)]==tail)
    if not ok:
        bad+=1
        if bad<4: print('MISMATCH',atoms,q,h,tape.get(0),mk,got,out)
print('trials',n,'mismatches',bad)

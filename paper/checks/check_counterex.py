# Independent raw replay of the reviewer's counterexample to the unrestricted template conclusion.
T={('A',0):(1,1,'B'),('A',1):(1,-1,'B'),('B',0):(1,-1,'C'),('B',1):(0,1,'D'),
   ('C',0):(0,-1,'E'),('C',1):(1,-1,'A'),('D',0):(0,1,'F'),('D',1):(1,1,'A'),
   ('E',0):(1,-1,'E'),('E',1):(0,-1,'A'),('F',1):(0,1,'B')}
holes0={8,11,18,24,30,31,34,37,44,47,50}
tape={i:(0 if i in holes0 or i==0 else 1) for i in range(57)}
q,h,s='A',0,0
def holes(lo=-30,hi=70): return [p for p in range(lo,hi) if tape.get(p,0)==0 and p>=marker()]
def marker():
    # leftmost cell of the written region: cells left of the leftmost 1 are blank
    ones=[p for p,b in tape.items() if b==1]; return min(ones)-1
snap={}
while s<=700:
    if q=='A' and s in (96,520,639): snap[s]=(h,[p for p in range(h+1,60) if tape.get(p,0)==0])
    if (q,tape.get(h,0)) not in T: print('halt',s); break
    w,m,q=T[(q,tape.get(h,0))]; tape[h]=w; h+=m; s+=1
for k,(hh,hs) in sorted(snap.items()):
    lane=[p for p in hs if p%3==0]
    print(k,'head',hh,'holes',hs)

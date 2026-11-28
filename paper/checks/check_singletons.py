T={('A',0):(1,1,'B'),('A',1):(1,-1,'B'),('B',0):(1,-1,'C'),('B',1):(0,1,'D'),
   ('C',0):(0,-1,'E'),('C',1):(1,-1,'A'),('D',0):(0,1,'F'),('D',1):(1,1,'A'),
   ('E',0):(1,-1,'E'),('E',1):(0,-1,'A'),('F',1):(0,1,'B')}
cases=[("left clip",{4,7,8,11,15,18,97,98},11,10),
       ("packed right clip behind gap seven",{4,11,14,17,18,21,97,98},8,4),
       ("first-block left-edge correction",{3,6,10,13,14,17,96,97},6,None)]
for label,old,single,gap in cases:
    tape={i:(0 if (i==0 or i in old) else 1) for i in range(100)}
    q,h,s='A',0,0
    def run_trip(start):
        global q,h,s
        while not (q=='A' and h==start-1 and s>0 and lastA!=s):
            break
    # run until state A at h=-1, then optional blip
    target=-1
    while True:
        w,m,q2=T[(q,tape.get(h,0))]; tape[h]=w; h+=m; q=q2; s+=1
        if q=='A' and h==target: break
    if tape.get(0,0)==0:
        target=-2
        while True:
            w,m,q2=T[(q,tape.get(h,0))]; tape[h]=w; h+=m; q=q2; s+=1
            if q=='A' and h==target: break
    hs=[p for p in range(h+1,100) if tape.get(p,0)==0]
    i=hs.index(single)
    prev=hs[i-1] if i>0 else None
    alone=(i==0 or (single-hs[i-1])%3!=0) and (hs[i+1]-single)%3!=0
    print(label,'steps',s,'singleton',single,'alone',alone,'preceding gap',None if prev is None else single-prev, 'holes',hs[:10])

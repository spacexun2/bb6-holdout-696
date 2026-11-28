from pathlib import Path
import sys
from collections import Counter

BASE=Path(__file__).resolve().parent.parent/"wave2"/"55875"
sys.path.insert(0,str(BASE))
from batched import Right,transition

def first_pure(n,cap=1500,trace=False):
    right=Right()
    right.prepend(('01',n))
    left=[]
    q='A'
    ticks=0
    path=[]
    for step in range(cap):
        if step and q=='A' and not left:
            m=right.pure_alternating()
            if m is not None:
                return "return",m,ticks,path
        try:
            context=(left.copy(),q,list(right.runs)) if trace else ()
            q,cost,count,kind=transition(left,q,right)
        except ValueError as err:
            return str(err),step,ticks,path
        ticks+=cost
        if trace:
            path.append((kind,count,cost,*context))
    return "cap",cap,ticks,path

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='path':
        k,n,t,p=first_pure(int(sys.argv[2]),trace=True)
        for i,row in enumerate(p): print(i,row)
        print(k,n,t)
    else:
        for v in range(2,13):
            kinds=Counter()
            print('v',v)
            for u in [*range(1,32,2),39,63,127,511,2047,8191,67207]:
                n=(1<<v)*u-4
                k,m,t,_=first_pure(n)
                kinds[k]+=1
                if k=="return":
                    print(u,m,4*m-5*n,2*m-3*n,t)
                else:
                    print(u,k,m,t)
            print(kinds)

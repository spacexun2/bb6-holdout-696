"""Symbolic BB6 #55875 macro execution, with exact affine lengths for z>=0."""
from collections import deque
from dataclasses import dataclass
import argparse
import json
from pathlib import Path
from first55875 import first_pure

class Undetermined(ValueError):
    pass

@dataclass(frozen=True)
class Affine:
    a:int=0
    b:int=0

    @staticmethod
    def cast(x):
        return x if isinstance(x,Affine) else Affine(0,x)

    def __add__(self,x):
        x=self.cast(x)
        return Affine(self.a+x.a,self.b+x.b)

    __radd__=__add__

    def __sub__(self,x):
        x=self.cast(x)
        return Affine(self.a-x.a,self.b-x.b)

    def __mul__(self,n):
        assert isinstance(n,int)
        return Affine(self.a*n,self.b*n)

    __rmul__=__mul__

    def __floordiv__(self,d):
        if self.a%d:
            raise Undetermined(("division with varying residue",self,d))
        return Affine(self.a//d,self.b//d)

    def __mod__(self,d):
        if self.a%d:
            raise Undetermined(("varying residue",self,d))
        return self.b%d

    def at(self,z):
        return self.a*z+self.b

    def ge(self,x):
        y=self-x
        if y.a>=0 and y.b>=0: return True
        if y.a<=0 and y.b<0: return False
        raise Undetermined(("varying comparison",self,x))

    def __bool__(self):
        assert self.ge(0)
        return self.ge(1)

    def pair(self):
        return self.a,self.b

ZERO=Affine()

def cost(value):
    value=Affine.cast(value)
    return 0,value.a,value.b

def product(x,y):
    x,y=Affine.cast(x),Affine.cast(y)
    return x.a*y.a,x.a*y.b+x.b*y.a,x.b*y.b

def cost_sum(*values):
    return tuple(sum(z) for z in zip(*values,strict=True))

def count_cost(n,a,b):
    return product(n,a+(n-1)*b)

def push(seq, pattern, count):
    count=Affine.cast(count)
    if count:
        if seq and seq[-1][0]==pattern:
            count+=seq.pop()[1]
        seq.append((pattern,count))

class Right:
    def __init__(self):
        self.runs=deque()

    def prepend(self,*pieces):
        for pattern,count in reversed(pieces):
            count=Affine.cast(count)
            if count:
                if self.runs and self.runs[0][0]==pattern:
                    count+=self.runs.popleft()[1]
                self.runs.appendleft((pattern,count))

    def literal(self,bits):
        self.prepend(*((b,1) for b in bits))

    def peek(self,n):
        prefix=[]
        for pattern,count in self.runs:
            take=n if (count*len(pattern)).ge(n) else (count*len(pattern)).b
            prefix.append((pattern*((take+len(pattern)-1)//len(pattern)))[:take])
            n-=take
            if n==0: break
        return ''.join(prefix)+'0'*n

    def drop(self,size):
        need=Affine.cast(size)
        while need and self.runs:
            pat,count=self.runs.popleft()
            d=len(pat)
            size=count*d
            if need.ge(size):
                need-=size
                continue
            whole=need//d
            part=need%d
            self.prepend((pat,count-whole-int(part!=0)))
            if part: self.literal(pat[part:])
            break

    def prefix(self,period):
        seen=ZERO
        d=len(period)
        for pattern,count in self.runs:
            # Both periods have length at most 2, so two matching symbols
            # imply agreement across the rest of the repeated block.
            assert d in (1,2) and len(pattern) in (1,2)
            span=count*len(pattern)
            off=seen%d
            for i in range(2 if span.ge(2) else 1):
                if pattern[i%len(pattern)]!=period[(off+i)%d]:
                    return seen+i
            seen+=span
        if period=="0":
            return None
        return seen+int(period[seen%d]=="0")

    def pure(self):
        prefix=self.prefix("01")
        if not prefix.ge(2): return None
        used=sum((n*len(pattern) for pattern,n in self.runs),ZERO)
        for pattern,n in reversed(self.runs):
            if "1" in pattern:
                used-=len(pattern)-1-pattern.rindex("1")
                break
            used-=len(pattern)*n
        return prefix//2 if prefix.ge(used) else None

def move(left,state,right):
    a,b,c,d=right.peek(4)
    if a=="1":
        if state=="D" and b=="0":
            count=right.prefix("10")//2
            push(left,"X",count)
            right.drop(2*count)
            return "D","D10",count,cost(4*count)
        push(left,"X",1)
        right.drop(2)
        return ("A" if b=="1" else "D"),state+a+b,Affine(0,1),cost(2 if state=="A" else 4)
    if state=="A" and b=="1" and c=="0":
        if d=="1":
            count=right.prefix("01")//4
            push(left,"Y",count)
            right.drop(4*count)
            return "A","A0101",count,cost(4*count)
        push(left,"Y",1)
        right.drop(4)
        return "D","A0100",Affine(0,1),cost(4)
    if state=="A" and b==c==d=="1":
        raise Undetermined("outside existing A0111 atlas")
    x=left.pop()[1] if left and left[-1][0]=="X" else ZERO
    if state=="D":
        if not left:
            right.drop(1)
            right.prepend(("01",x+1))
            return "A","D0-edge",Affine(0,1),cost(2*x+5)
        assert left[-1][0]=="Y"
        y=left.pop()[1]
        zeros=right.prefix("0")
        count=y if zeros is None else zeros//2
        if not count: count=Affine(0,1)
        if count.ge(y): count=y
        push(left,"Y",y-count)
        push(left,"X",x+3*count)
        right.drop(2*count)
        return ("A" if b=="1" else "D"),"D0-y",count,count_cost(count,6*x+16,9)

    special=b=="1"
    marker="A0110" if special else "A00"
    if not left and not x:
        return "halt",marker+"-halt",Affine(0,1),cost(13 if special else 5)
    right.drop(4 if special else 2)
    if not left:
        right.literal("1000101" if special else "10010")
        right.prepend(("01",x-1))
        return "A",marker+"-edge",Affine(0,1),cost(2*x+(15 if special else 7))
    assert left[-1][0]=="Y"
    y=left.pop()[1]
    count=Affine(0,1) if special else y
    push(left,"Y",y-count)
    push(left,"X",x+count)
    if special:
        right.literal("000101")
    else:
        right.prepend(("0",2),("10",count))
    return "A",marker+"-y",count,cost_sum(count_cost(count,6*x+10,3),cost(8 if special else 0))

def run(v,base=3,step=2,cap=7000,full=False):
    right=Right()
    n=Affine(step*(1<<v),base*(1<<v)-4)
    right.prepend(("01",n))
    left=[]
    state="A"
    log=[]
    stage=0
    time=(0,0,0)
    try:
        for stage in range(cap):
            if stage and state=="A" and not left:
                m=right.pure()
                if m is not None:
                    return dict(result="proved branch",v=v,base=base,increment=step,groups=stage,
                                input=n.pair(),output=m.pair(),time=time,log=log)
            if full:
                cfg=(state,[(p,x.pair()) for p,x in left],[(p,x.pair()) for p,x in right.runs])
            state,kind,count,spent=move(left,state,right)
            time=cost_sum(time,spent)
            if full:
                log.append((*cfg,kind,count.pair(),spent))
            if state=="halt":
                return dict(result="halt branch",v=v,base=base,increment=step,groups=stage,log=log)
    except Undetermined as error:
        return dict(result="guard splits",v=v,base=base,increment=step,groups=stage,guard=str(error),log=log)
    return dict(result="group cap",v=v,base=base,increment=step,groups=stage,log=log)

def cases(v):
    # If a small z is exceptional, certify it as a singleton by truly exact
    # arithmetic, then re-run the affine branch with a higher minimum.
    for b in (3,5,7,9,11,13,15):
        result=run(v,b,full=False)
        if result["result"]=="proved branch":
            for u in range(3,b,2):
                exact=run(v,u,0)
                assert exact["result"]=="proved branch"
                yield exact
            yield result
            break
    else:
        yield result

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--last",type=int,default=64)
    p.add_argument("--first",type=int,default=2)
    p.add_argument("--full",action="store_true")
    args=p.parse_args()
    for v in range(args.first,args.last+1):
        for result in cases(v):
            if result["result"]=="proved branch":
                base,spacing=result["base"],result["increment"]
                a,b=result["output"]
                for z in (0,1,3,49,103):
                    check=first_pure((base+z*spacing)*(1<<v)-4,cap=7000)
                    qa,qb,qc=result["time"]
                    assert check[:3]==("return",a*z+b,qa*z*z+qb*z+qc),(v,z,result,check[:3])
                if args.full:
                    witness=run(v,base,spacing,full=True)
                    Path(f"affine-{v}-{base}-{spacing}.json").write_text(json.dumps(witness),encoding="utf8")
            print(json.dumps({k:x for k,x in result.items() if k!="log"}),flush=True)

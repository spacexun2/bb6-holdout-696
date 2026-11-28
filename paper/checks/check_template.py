import random
N=200
def mulU(a): return [a[i]^(a[i-1] if i else 0) for i in range(len(a))]
# 1) f_B = U^{-(B+1)}: U^{B+1} f_B == 1 (mod X^N)
bad=0
for B in range(0,300):
    f=[1 if (i&B)==0 else 0 for i in range(N)]
    for _ in range(B+1): f=mulU(f)
    if f!=[1]+[0]*(N-1): bad+=1
print('template identity failures:',bad)
# 2) first mismatch j<deg J  =>  after B passes with arbitrary edits at exponents >= degJ, word starts 1^j 0
random.seed(5); bad=0; tested=0
for t in range(20000):
    B=random.randint(0,60); deg=random.randint(2,40)
    f=[1 if (i&B)==0 else 0 for i in range(N)]
    J=f[:deg]+[1]+[0]*(N-deg-1)            # agree with template, then perturb one low bit
    j=random.randint(0,deg-1); 
    for i in range(j): J[i]=f[i]
    J[j]=1-f[j]
    for i in range(j+1,deg): J[i]=random.randint(0,1)
    W=J[:]
    for p in range(B):
        if random.random()<0.3:            # left edit somewhere at exponent >= deg
            e=random.randint(deg,N-1); W[e]^=1
        W=mulU(W)
    tested+=1
    if W[:j]!=[1]*j or W[j]!=0: bad+=1
print('retreat lemma tests',tested,'failures',bad)

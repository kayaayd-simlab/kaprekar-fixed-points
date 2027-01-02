"""Exact cell census for even-length Kaprekar fixed points.
Rows represent linear expressions in d_1,...,d_k,b,1.
Equality rows mean expression=0; inequality rows mean expression>=0.
Only Python standard-library exact Fraction arithmetic is used.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import math
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def rref(rows,n):
    a=[list(map(F,r)) for r in rows]; p=[]
    for j in range(n):
        pos=next((i for i in range(len(p),len(a)) if a[i][j]),None)
        if pos is None:continue
        i=len(p);a[i],a[pos]=a[pos],a[i]
        v=a[i][j];a[i]=[x/v for x in a[i]]
        for k,r in enumerate(a):
            if k!=i and r[j]:
                v=r[j];a[k]=[x-v*y for x,y in zip(r,a[i])]
        p.append(j)
    if any(not any(r[:n]) and r[n] for r in a):return None
    return a[:len(p)],p
def canon(row):
    if not any(row):return tuple(row)
    u=math.lcm(*(x.denominator for x in row));z=tuple(int(x*u) for x in row);g=math.gcd(*z)
    return tuple(F(x//g) for x in z)
def project(rows,eliminate):
    rows=set(map(canon,rows))
    for j in eliminate:
        pos=[r for r in rows if r[j]>0];neg=[r for r in rows if r[j]<0];zero={r for r in rows if not r[j]}
        for p in pos:
            for n in neg:
                zero.add(canon(tuple((-n[j])*x+p[j]*y for x,y in zip(p,n))))
        rows=zero
        if any(not any(r[:-1]) and r[-1]<0 for r in rows):return None
    return rows
def exact_bounds(rows,i):
    lo,hi=None,None
    for r in rows:
        a,c=r[i],r[-1]
        if a>0:lo=max(lo,-c/a) if lo is not None else -c/a
        elif a<0:hi=min(hi,-c/a) if hi is not None else -c/a
        elif c<0:return None
    if lo is not None and hi is not None and lo>hi:return None
    return lo,hi
def classify(h):
    n=2*h;stat=Counter();fam=set();free=[]
    for k in range(1,h+1):
        m=k+2; v=[tuple(F(i==j) for i in range(m)) for j in range(m)]
        ds,b,one=v[:k],v[k],v[k+1]
        def add(a,b):return tuple(x+y for x,y in zip(a,b))
        L=ds[:-1]+[sub(ds[-1],one)]
        R=[sub(sub(b,ds[j]),one) for j in range(k-1,0,-1)]
        for t in range(k):
            RR=R[:t]+[sub(b,ds[0])]+R[t:]
            for slots in combinations(range(2*k),k):
                S=[sub(b,one)]*(n-2*k);i=j=0
                for pos in range(2*k):
                    if pos in slots:S.append(L[i]);i+=1
                    else:S.append(RR[j]);j+=1
                eq=[sub(sub(S[i],S[n-1-i]),ds[i] if i<k else tuple(F(0) for _ in range(m))) for i in range(h)]
                rr=rref(eq,k+1)
                stat['cells']+=1
                if rr is None:stat['inconsistent']+=1;continue
                a,p=rr
                inequalities=[sub(b,tuple(2*x for x in one)),sub(sub(b,one),ds[0]),sub(ds[-1],one)]+[sub(ds[i],ds[i+1]) for i in range(k-1)]+[sub(S[i],S[i+1]) for i in range(n-1)]
                for i,jp in enumerate(p):
                    inequalities=[tuple(x-r[jp]*y for x,y in zip(r,a[i])) for r in inequalities]
                if any(not any(r[:-1]) and r[-1]<0 for r in inequalities):stat['invalid']+=1;continue
                remaining=[j for j in range(k+1) if j not in p]
                if k in p:
                    # base bound even in degenerate cases: add equalities back then project all d
                    full=inequalities+[tuple(r) for r in a]+[neg(r) for r in a]
                    proj=project(full,range(k))
                else:proj=project(inequalities,[j for j in remaining if j!=k])
                if proj is None:stat['invalid']+=1;continue
                bounds=exact_bounds(proj,k)
                if bounds is None:stat['invalid']+=1;continue
                if remaining==[k]:
                    assert bounds[0] is not None
                    slope=tuple(-a[p.index(i)][k] for i in range(k))
                    intercept=tuple(-a[p.index(i)][-1] for i in range(k))
                    fam.add((k,slope,intercept,*bounds));stat['affine']+=1
                else:
                    free.append((k,tuple(map(tuple,a)),tuple(p),tuple(inequalities),bounds));stat['free']+=1
    if h==5:
        assert stat==Counter(cells=1614,invalid=1154,inconsistent=288,affine=135,free=37)
        assert len(fam)==76
    print('h',h,'stat',stat,'unique families',len(fam),'free cells',len(free))
    for k,s,i,lo,hi in sorted(fam,key=str):
        mod=math.lcm(*(x.denominator for x in s+i))
        res=[b for b in range(mod) if all((a*b+c).denominator==1 for a,c in zip(s,i))]
        if res: print('F',k,mod,res,lo,hi,'s=',s,'i=',i)
    print('FREE SUMMARY',Counter((k,len(p),bounds) for k,a,p,ineq,bounds in free))
    return fam,free
if __name__=='__main__':
    import sys
    classify(int(sys.argv[1]))

from ten_classify import *
from contextlib import redirect_stdout
from itertools import combinations_with_replacement
from pathlib import Path
import io
def digits_gap(x,b):
    s=sorted(x,reverse=True)
    return tuple(s[i]-s[-1-i] for i in range(len(x)//2))
def successor(d,b):
    # independently use signed integer subtraction, then base extraction
    h=len(d);n=2*h
    x=sum(x*(b**(n-1-i)-b**i) for i,x in enumerate(d))
    out=[0]*n
    for i in range(n-1,-1,-1):x,out[i]=divmod(x,b)
    assert x==0
    return tuple(out)
def exhaustive(b,h):
    return [d for z in combinations_with_replacement(range(b),h) if (d:=z[::-1])[0] and digits_gap(successor(d,b),b)==d]
def affine_witness(k,s,i,start,mod,h):
    # A digit expression (u,v) means u*t+v for integer t >= 0.
    D=[(a*mod,a*start+c) for a,c in zip(s,i)]
    assert all(x.denominator==1 for z in D for x in z)
    B=(F(mod), F(start))
    one=(F(0),F(1))
    digits=D[:-1]+[sub(D[-1],one)]+[sub(B,one)]*(2*h-2*k)+[sub(sub(B,z),one) for z in reversed(D[1:])]+[sub(B,D[0])]
    def nn(x):return x[0]>=0 and x[1]>=0
    assert all(nn(x) and nn(sub(sub(B,one),x)) for x in digits)
    ordered=sorted(digits,key=lambda z:(z[1],z[0]),reverse=True)
    assert all(nn(sub(x,y)) for x,y in zip(ordered,ordered[1:]))
    actual=[sub(ordered[j],ordered[-1-j]) for j in range(h)]
    assert actual==D+[(F(0),F(0))]*(h-k)
    # Check that borrow formula represents the signed integer polynomial
    def mul(p,q):
        r=[0]*(len(p)+len(q)-1)
        for j,a in enumerate(p):
            for l,b in enumerate(q):r[j+l]+=a*b
        return r
    def add_into(dst,src,sgn):
        for j,v in enumerate(src):dst[j]+=sgn*v
    base=[B[1],B[0]]
    powers=[[1]]
    for j in range(1,2*h):powers.append(mul(powers[-1],base))
    coeff=[0]*(2*h+1)
    for j,(u,v) in enumerate(digits):add_into(coeff,mul([v,u],powers[2*h-1-j]),1)
    for j,(u,v) in enumerate(D):
        add_into(coeff,mul([v,u],powers[2*h-1-j]),-1)
        add_into(coeff,mul([v,u],powers[j]),1)
    assert not any(coeff)
def result(h):
    with redirect_stdout(io.StringIO()): fam,free=classify(h)
    assert all(hi is not None and hi<=6 for _,_,_,_,(_,hi) in free)
    infinite=[]; finite=set()
    for k,s,i,lo,hi in fam:
        mod=math.lcm(*(x.denominator for x in s+i))
        rs=[r for r in range(mod) if all((x*r+y).denominator==1 for x,y in zip(s,i))]
        if hi is not None:
            for b in range(math.ceil(lo),math.floor(hi)+1):
                if b%mod in rs:
                    d=tuple(int(x*b+y) for x,y in zip(s,i))+(0,)*(h-k)
                    assert digits_gap(successor(d,b),b)==d
                    finite.add(b)
        else:
            for r in rs:
                start=math.ceil(lo)+(r-math.ceil(lo))%mod
                assert start==r or (r<2 and start==r+mod),(start,r,lo,mod)
                infinite.append((mod,r,k,s,i,start))
                affine_witness(k,s,i,start,mod,h)
                for b in [start,start+mod,start+23*mod]:
                    d=tuple(int(x*b+y) for x,y in zip(s,i))+(0,)*(h-k)
                    assert digits_gap(successor(d,b),b)==d
    for b in range(2,7):
        if exhaustive(b,h):finite.add(b)
    classes=sorted({(m,r) for m,r,*_ in infinite})
    irredundant=[(m,r) for m,r in classes if not any((m,r)!=(M,R) and m%M==0 and r%M==R for M,R in classes)]
    exceptions=sorted(b for b in finite if not any(b%m==r for m,r in irredundant))
    print('h',h,'classes',classes,'irredundant',irredundant,'exceptions',exceptions)
    for m,r,k,s,i,st in sorted(infinite,key=str):
        if (m,r) in irredundant:
            d=tuple(int(x*st+y) for x,y in zip(s,i))+(0,)*(h-k)
            print('class',m,r,'start',st,'d',d,'output',successor(d,st))
    for b in exceptions:
        d=exhaustive(b,h)[0]
        print('exception',b,'d',d, 'out',successor(d,b))
    return irredundant,exceptions
expected={
3: ([(2,0),(7,6),(9,8),(15,10)],[]),
4: ([(3,0),(15,10),(17,11),(17,14),(21,13)],[2,4,8]),
5: ([(3,0),(15,10),(21,13),(31,18),(31,19),(31,24),(33,26),(35,6),(45,26),(51,28),(51,31)],[2,4,8,16])
}
for h in (3,4,5):assert result(h)==expected[h]

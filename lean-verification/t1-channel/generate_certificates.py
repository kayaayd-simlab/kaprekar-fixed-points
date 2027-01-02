"""Generate exact, independently checkable sparse integer linear-combination certificates.
No trusted floating point, no bounded extrapolation. Lean checks the resulting equalities
and nonnegative inequality combinations over every compact order cell.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import math, json, pathlib, sys
class Row:
    __slots__=('a','e','g')
    def __init__(self,a,e=None,g=None):self.a=tuple(map(F,a));self.e=e or {};self.g=g or {}
    def scale(self,k):
        k=F(k)
        return Row(tuple(k*x for x in self.a),{i:k*v for i,v in self.e.items() if k*v},{i:k*v for i,v in self.g.items() if k*v})
    def add(self,r,k=1):
        k=F(k)
        def comb(a,b):
            c=a.copy()
            for i,v in b.items():
                c[i]=c.get(i,0)+k*v
                if not c[i]:del c[i]
            return c
        return Row(tuple(x+k*y for x,y in zip(self.a,r.a)),comb(self.e,r.e),comb(self.g,r.g))
    def canon(self):
        if not any(self.a):return self
        u=math.lcm(*(x.denominator for x in self.a));z=[int(x*u) for x in self.a];g=math.gcd(*z)
        return self.scale(F(u,g))
    def integer(self):
        u=math.lcm(*(v.denominator for v in (*self.e.values(),*self.g.values())),1)
        return self.scale(u),u
    def cert(self):
        r,u=self.integer()
        assert all(v>=0 and v.denominator==1 for v in r.g.values())
        return {'eq':[(i,int(v)) for i,v in sorted(r.e.items())],'ge':[(i,int(v)) for i,v in sorted(r.g.items())]},u

def rows(m,S):
    N=m+2
    v=[tuple(F(i==j) for i in range(N)) for j in range(N)]
    ds,b,one=v[:m],v[m],v[m+1]
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    eq=[sub(sub(S[i],S[-1-i]),ds[i] if i<m else tuple(F(0) for _ in range(N))) for i in range(m+1)]
    ge=[sub(b,tuple(2*x for x in one))]+[sub(d,one) for d in ds]+[sub(sub(b,one),d) for d in ds]
    ge += [sub(ds[i],ds[j]) for i in range(m) for j in range(i+1,m)]
    ge += [sub(S[i],S[j]) for i in range(2*m+2) for j in range(i+1,2*m+2)]
    # Only needed adjacent/endpoint rows, but provenance is their index in the full Lean Cell.
    geidx=[0,m,m+1]
    geidx += [1+2*m+sum(m-i-1 for i in range(j)) for j in range(m-1)]
    geidx += [1+2*m+m*(m-1)//2+sum(2*m+1-i for i in range(j)) for j in range(2*m+1)]
    return [Row(r,{i:F(1)}) for i,r in enumerate(eq)],[Row(ge[i],g={i:F(1)}) for i in geidx]

def rref(a,n):
    a=a[:];p=[]
    for j in range(n):
        pos=next((i for i in range(len(p),len(a)) if a[i].a[j]),None)
        if pos is None:continue
        i=len(p);a[i],a[pos]=a[pos],a[i]
        a[i]=a[i].scale(1/a[i].a[j])
        for k,r in enumerate(a):
            if k!=i and r.a[j]:a[k]=r.add(a[i],-r.a[j])
        p.append(j)
    for r in a:
        if not any(r.a[:n]) and r.a[n]:
            return None,r.scale(-1 if r.a[n]>0 else 1)
    return (a[:len(p)],p),None

def project(rows,eliminate):
    rows={r.canon().a:r.canon() for r in rows}
    for j in eliminate:
        pos=[r for r in rows.values() if r.a[j]>0];neg=[r for r in rows.values() if r.a[j]<0];zero={r.a:r for r in rows.values() if not r.a[j]}
        for p in pos:
            for n in neg:
                v=p.scale(-n.a[j]).add(n,p.a[j]).canon()
                zero.setdefault(v.a,v)
        rows=zero
        for r in rows.values():
            if not any(r.a[:-1]) and r.a[-1]<0:return None,r
    return list(rows.values()),None

def combine_target(target, rows, limit=3):
    """Solve exact conic combination, using at most limit rows."""
    for k in range(1,limit+1):
        for chosen in combinations(rows,k):
            a=[[r.a[i] for r in chosen]+[target.a[i]] for i in range(len(target.a))]
            p=[];bad=False
            for j in range(k):
                pos=next((i for i in range(len(p),len(a)) if a[i][j]),None)
                if pos is None:bad=True;break
                i=len(p);a[i],a[pos]=a[pos],a[i]
                v=a[i][j];a[i]=[x/v for x in a[i]]
                for q,r in enumerate(a):
                    if q!=i and r[j]:
                        z=r[j];a[q]=[x-z*y for x,y in zip(r,a[i])]
                p.append(j)
            if bad or any(not any(r[:k]) and r[k] for r in a):continue
            co=[a[i][k] for i in range(k)]
            if any(z<0 for z in co):continue
            rec=Row([0]*len(target.a))
            for r,z in zip(chosen,co):rec=rec.add(r,z)
            assert rec.a==target.a
            return rec
    return None

def cert_one(m,S,B,M,allowed):
    eq,ge=rows(m,S)
    rr,bad=rref(eq,m+1)
    if bad:return ('bad',bad.cert()[0])
    a,p=rr
    for i,jp in enumerate(p):
        ge=[r.add(a[i],-r.a[jp]) for r in ge]
    for r in ge:
        if not any(r.a[:-1]) and r.a[-1]<0:return ('bad',r.cert()[0])
    remaining=[j for j in range(m+1) if j not in p]
    if m in p:
        full=ge+a+[r.scale(-1) for r in a]
        proj,bad=project(full,range(m))
    else:proj,bad=project(ge,[j for j in remaining if j!=m])
    if bad:return ('bad',bad.cert()[0])
    lo=hi=None
    for r in proj:
        k,c=r.a[m],r.a[-1]
        if k>0 and (lo is None or -c/k>-lo.a[-1]/lo.a[m]):lo=r
        elif k<0 and (hi is None or -c/k< -hi.a[-1]/hi.a[m]):hi=r
    if lo is not None and hi is not None and -lo.a[-1]/lo.a[m]>-hi.a[-1]/hi.a[m]:
        bad=lo.scale(-hi.a[m]).add(hi,lo.a[m])
        assert all(v==0 for v in bad.a[:-1]) and bad.a[-1]<0
        return ('bad',bad.cert()[0])
    if hi is not None and (-hi.a[-1]/hi.a[m]<B+1 if m==6 else -hi.a[-1]/hi.a[m]<=B):return ('upper',hi.cert()[0])
    # Modular proof using one RREF equality; look for normalization with integer multipliers.
    for r in a:
        r=r.canon()
        r,_=r.integer()
        if M and all(x.denominator==1 and int(x)%M==0 for x in r.a[:m]):
            rs=[z for z in range(M) if (r.a[m]*z+r.a[-1])%M==0]
            if set(rs)<=set(allowed):
                return ('mod',r.cert()[0]['eq'])
    if m==6:
        targets=[(0,0,0,0,0,-4,1,0),(0,0,0,0,0,5,-1,-1)]
        found=[]
        for target in targets:
            red=Row(target)
            for i,jp in enumerate(p):
                red=red.add(a[i],-red.a[jp])
            eqpart=Row(tuple(x-y for x,y in zip(target,red.a)),{i:-v for i,v in red.e.items()})
            if not any(red.a):rec=eqpart
            else:
                rec0=next((r for r in ge if r.canon().a==red.canon().a),None)
                if rec0 is None:
                    rec0=combine_target(red,ge)
                    if rec0 is None:
                        print('MISSING14',target,'red',red.a,'ge',[r.a for r in ge],file=sys.stderr)
                        raise ValueError('missing14')
                    rec=rec0.add(eqpart)
                else:
                    f=next(ti/ri for ti,ri in zip(red.a,rec0.a) if ri)
                    rec=rec0.scale(f).add(eqpart)
            assert rec.a==tuple(target)
            cert,scale=rec.cert()
            found.append((cert,scale))
        return ('interval',found)
    if m==7:
        targets=[(0,0,0,0,0,0,-11,2,3),(0,0,0,0,0,0,11,-2,-1),(0,0,0,0,0,2,-3,0,1)]
        found=[]
        for target in targets:
            t=Row(target)
            search=a+[r.scale(-1) for r in a] if target==targets[-1] else ge
            rec=next((r for r in search if r.canon().a==t.canon().a),None)
            if rec is None:
                # The free coordinates leave these inequalities directly among the reduced rows.
                print('MISSING',target,'remaining',remaining,'a',[r.a for r in a],'ge',[r.a for r in ge],file=sys.stderr)
                raise ValueError('missing target')
            f=next(ti/ri for ti,ri in zip(t.a,rec.a) if ri)
            rec=rec.scale(f)
            cert,scale=rec.cert()
            assert scale>0
            found.append((cert,scale))
        return ('free',found)
    print('UNCLASSIFIED',m,'bounds',lo.a if lo else None,hi.a if hi else None,'a',[r.a for r in a],file=sys.stderr);raise ValueError

def cells(m):
    N=m+2;v=[tuple(F(i==j) for i in range(N)) for j in range(N)]
    ds,b,one=v[:m],v[m],v[m+1]
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    B=sub(b,one);L=ds[:-1]+[sub(ds[-1],one)]
    R=[sub(B,ds[j]) for j in range(m-1,0,-1)]
    for t in range(m):
        RR=R[:t]+[sub(b,ds[0])]+R[t:]
        for slots in combinations(range(2*m),m):
            S=[B,B];i=j=0
            for pos in range(2*m):
                if pos in slots:S.append(L[i]);i+=1
                else:S.append(RR[j]);j+=1
            yield S

def main():
    root=pathlib.Path(__file__).parent
    for m,B,M,allowed in [(2,2,2,[0]),(3,3,3,[0]),(4,4,3,[0]),(5,8,1,[]),(6,4,0,[]),(7,6,11,[4,5])]:
        if len(sys.argv)>1 and m!=int(sys.argv[1]):continue
        out=[];counts=Counter()
        for i,S in enumerate(cells(m)):
            r=cert_one(m,S,B,M,allowed);out.append(r);counts[r[0]]+=1
            if (i+1)%2000==0:print(m,i+1,counts,flush=True)
        (root/f'certificates{m}.json').write_text(json.dumps(out,separators=(',',':')))
        print(m,len(out),counts,flush=True)
if __name__=='__main__':main()

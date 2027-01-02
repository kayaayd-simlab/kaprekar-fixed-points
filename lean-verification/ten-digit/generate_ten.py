from generate_certificates import *
families=[(3,[0]),(15,[10]),(21,[13]),(31,[18,19,24]),(33,[26]),(35,[6]),(45,[26]),(51,[28,31])]
def allowed(b):return b<=6 or b in (8,16) or any(b%M in rs for M,rs in families)
def trows(m,S):
    N=m+2
    v=[tuple(F(i==j) for i in range(N)) for j in range(N)]
    ds,b,one=v[:m],v[m],v[m+1]
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    eq=[sub(sub(S[i],S[-1-i]),ds[i] if i<m else tuple(F(0) for _ in range(N))) for i in range(5)]
    ge=[sub(b,tuple(2*x for x in one)),sub(ds[-1],one),sub(sub(b,one),ds[0])]
    ge += [sub(ds[i],ds[i+1]) for i in range(m-1)]
    ge += [sub(S[i],S[i+1]) for i in range(9)]
    return [Row(r,{i:F(1)}) for i,r in enumerate(eq)],[Row(r,g={i:F(1)}) for i,r in enumerate(ge)]
def tcells(m):
    if m==1:pass
    N=m+2;v=[tuple(F(i==j) for i in range(N)) for j in range(N)]
    ds,b,one=v[:m],v[m],v[m+1]
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    B=sub(b,one);L=ds[:-1]+[sub(ds[-1],one)]
    R=[sub(B,ds[j]) for j in range(m-1,0,-1)]
    for t in range(m):
        RR=R[:t]+[sub(b,ds[0])]+R[t:]
        for slots in combinations(range(2*m),m):
            S=[B]*(10-2*m);i=j=0
            for pos in range(2*m):
                if pos in slots:S.append(L[i]);i+=1
                else:S.append(RR[j]);j+=1
            yield S
def cert(m,S):
    eq,ge=trows(m,S)
    rr,bad=rref(eq,m+1)
    if bad:return ('bad',bad.cert()[0])
    a,p=rr
    for i,jp in enumerate(p):ge=[r.add(a[i],-r.a[jp]) for r in ge]
    for r in ge:
        if not any(r.a[:-1]) and r.a[-1]<0:return ('bad',r.cert()[0])
    remaining=[j for j in range(m+1) if j not in p]
    proj,bad=project(ge+a+[r.scale(-1) for r in a],range(m)) if m in p else project(ge,[j for j in remaining if j!=m])
    if bad:return ('bad',bad.cert()[0])
    lo=hi=None
    for r in proj:
        k,c=r.a[m],r.a[-1]
        if k>0 and (lo is None or -c/k>-lo.a[-1]/lo.a[m]):lo=r
        elif k<0 and (hi is None or -c/k< -hi.a[-1]/hi.a[m]):hi=r
    if lo is not None and hi is not None and -lo.a[-1]/lo.a[m]>-hi.a[-1]/hi.a[m]:
        bad=lo.scale(-hi.a[m]).add(hi,lo.a[m])
        return ('bad',bad.cert()[0])
    if hi is not None and -hi.a[-1]/hi.a[m]<7:return ('upper',hi.cert()[0])
    # Determine every base congruence implied by each affine equality.
    mods=[]
    for r in a:
        r=r.canon()
        rr,_=r.integer()
        M=math.gcd(*(int(x) for x in rr.a[:m]))
        if M<=1:continue
        rs=[z for z in range(M) if (rr.a[m]*z+rr.a[-1])%M==0]
        if len(rs)==M:continue
        mods.append((M,rs,rr.cert()[0]['eq']))
    if hi is None:
        for M,rs,eqs in mods:
            for N,allowedR in families:
                if all(z%N in allowedR for z in range(math.lcm(M,N)) if z%M in rs):
                    return ('mod',(M,rs,eqs,N,allowedR))
        mod=math.lcm(*(M for M,_,_ in mods),1)
        res=[z for z in range(mod) if all(z%M in rs for M,rs,_ in mods)]
        for N,allowedR in families:
            if all(z%N in allowedR for z in range(math.lcm(mod,N)) if z%mod in res):
                return ('multimod',(mod,res,mods,N,allowedR))
        print('UNBOUNDED MISSING',m,mod,res,mods);raise ValueError
    B=math.floor(-hi.a[-1]/hi.a[m]);L=max(2,math.ceil(-lo.a[-1]/lo.a[m])) if lo else 2
    if any(not allowed(b) for b in range(L,B+1) if all(b%M in rs for M,rs,_ in mods)):
        print('FAIL RANGE',m,L,B,mods);raise ValueError
    return ('range',(L,B,lo.cert()[0] if lo else None,hi.cert()[0],mods))
if __name__=='__main__':
    for m in range(1,6):
        out=[cert(m,S) for S in tcells(m)]
        print(m,len(out),Counter(x[0] for x in out),flush=True)
        for tag,r in out:
            if tag=='multimod':print('multi',r,flush=True)
        pathlib.Path(f'tencerts{m}.json').write_text(json.dumps(out,separators=(',',':')))

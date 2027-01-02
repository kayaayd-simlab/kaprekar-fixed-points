from pathlib import Path
import math,json
root=Path(__file__).parent
def pairs(xs):return '['+','.join('('+str(i)+','+str(v)+')' for i,v in xs)+']'
def lc(c):return '⟨'+pairs(c['eq'])+','+pairs(c['ge'])+'⟩'
def mods(cs):return '['+','.join('('+str(M)+','+str(rs)+','+pairs(eq)+')' for M,rs,eq in cs)+']'
def cert(r):
    k,p=r
    if k=='bad':return '.bad '+lc(p)
    if k=='upper':return '.upper '+lc(p)
    if k=='mod':
        M,rs,eq,N,rsN=p
        return f'.modular {math.lcm(M,N)} {mods([(M,rs,eq)])} {N} {rsN}'
    if k=='multimod':
        P,res,cs,N,rs=p
        # only distinct moduli/sets are required.
        cs=list({(M,tuple(rs)):(M,rs,eq) for M,rs,eq in cs}.values())
        return f'.modular {math.lcm(P,N)} {mods(cs)} {N} {rs}'
    if k=='range':
        L,B,lo,hi,cs=p
        assert lo is not None
        cs=list({(M,tuple(rs)):(M,rs,eq) for M,rs,eq in cs}.values())
        return f'.range {L} {B} {lc(lo)} {lc(hi)} {mods(cs)}'
    raise ValueError(k)
def sizes(k,l,r):
    if k==0 or l==0 or r==0:return [math.comb(l+r,l)]
    return sizes(k-1,l-1,r)+sizes(k-1,l,r-1)
files=[]
for m,depth in [(1,0),(2,0),(3,0),(4,2),(5,4)]:
    t=5-m
    data=json.loads((root/f'tencerts{m}.json').read_text())
    ss=sizes(depth,m,m);n=len(ss);per=sum(ss);assert len(data)==m*per
    for i in range(m):
        off=i*per;chunks=[]
        for l in ss:chunks.append(data[off:off+l]);off+=l
        text='import TenChunked\nnamespace Kaprekar\nopen KaprekarProjection\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
        text+=f'def tenCerts{m}_{i} : List (List TenCert) := [\n'+',\n'.join('[\n'+',\n'.join(cert(r) for r in c)+']' for c in chunks)+']\n'
        text+=f'theorem tenLen{m}_{i} : (tenInnerChunks {m} {t} {i} {depth}).length={n} := by rfl\n'
        text+=f'theorem tenChecks{m}_{i} (j : Fin {n}) : tenCheckList {m} {t} ((tenInnerChunks {m} {t} {i} {depth}).getD j []) (tenCerts{m}_{i}.getD j [])=true := by\n  fin_cases j <;> rfl\n'
        text+=f'theorem tenChecked{m}_{i} : tenCheckList {m} {t} (tenInnerRows {m} {t} {i}) tenCerts{m}_{i}.flatten=true := by\n  rw [←tenInnerChunks_flatten {m} {t} {i} {depth}]\n  apply tenCheckFlatten\n  · rfl\n  · intro j hj; rw [tenLen{m}_{i}] at hj; exact tenChecks{m}_{i} ⟨j,hj⟩\nend Kaprekar\n#print axioms Kaprekar.tenChecked{m}_{i}\n'
        name=f'TenCensus{m}Part{i}'
        (root/(name+'.lean')).write_text(text);files.append(name)
    text=''.join(f'import TenCensus{m}Part{i}\n' for i in range(m))+'namespace Kaprekar\nopen KaprekarProjection\n'
    text+=f'theorem tenUpper{m} (b : ℕ) (hb : matchingT b {m} {t}) : tenWeak b := by\n  apply ten_upper_inner {m} {t} b (by decide) _ hb\n  intro i hi\n  have he : (outerRows {m}).length={m} := by rfl\n  rw [he] at hi\n  interval_cases i\n'
    for i in range(m):text+=f'  · exact ⟨tenCerts{m}_{i}.flatten,tenChecked{m}_{i}⟩\n'
    text+='end Kaprekar\n'+f'#print axioms Kaprekar.tenUpper{m}\n'
    (root/f'TenCensus{m}.lean').write_text(text)
(root/'tenbatches.txt').write_text('\n'.join(files)+'\n')

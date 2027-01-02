from pathlib import Path
import math,json,sys
root=Path(__file__).parent
def pairs(xs):
    return '['+','.join('('+str(i)+','+str(v)+')' for i,v in xs)+']'
def lc(c):return '⟨'+pairs(c['eq'])+','+pairs([(ge_map[i],v) for i,v in c['ge']])+'⟩'
def cert(r):
    k,p=r
    if k=='bad':return '.bad '+lc(p)
    if k=='upper':return '.upper '+lc(p)
    if k=='mod':return '.modular '+pairs(p)
    if k=='interval':return '.interval '+lc(p[0][0])+' '+lc(p[1][0])+' '+' '.join(str(x[1]) for x in p)
    if k=='free':return '.free '+lc(p[0][0])+' '+lc(p[1][0])+' '+pairs(p[2][0]['eq'])+' '+' '.join(str(x[1]) for x in p)
    raise ValueError(k)
def sizes(k,l,r):
    if k==0 or l==0 or r==0:return [math.comb(l+r,l)]
    return sizes(k-1,l-1,r)+sizes(k-1,l,r-1)
for m,B,M,allowed,depth in [(2,2,2,[0],0),(3,3,3,[0],0),(4,4,3,[0],2),(5,8,1,[],3),(6,4,0,[],4),(7,6,11,[4,5],6)]:
    if len(sys.argv)>1 and int(sys.argv[1])!=m:continue
    geidx=[0,m,m+1]
    geidx += [1+2*m+sum(m-i-1 for i in range(j)) for j in range(m-1)]
    geidx += [1+2*m+m*(m-1)//2+sum(2*m+1-i for i in range(j)) for j in range(2*m+1)]
    ge_map={i:j for j,i in enumerate(geidx)}
    data=json.loads((root/f'certificates{m}.json').read_text())
    ss=sizes(depth,m,m); n=len(ss)
    per=sum(ss); assert len(data)==m*per
    batchsize=4 if m==7 else 4
    batches=[]
    for t in range(m):
        off=t*per; chunks=[]
        for l in ss:chunks.append(data[off:off+l]);off+=l
        imports=[]
        for k in range(0,n,batchsize):
            name=f'Census{m}Part{t}Batch{k//batchsize}'
            imports.append(name);batches.append(name)
            text='import Chunked\nnamespace Kaprekar\nopen KaprekarProjection\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
            for i,c in enumerate(chunks[k:k+batchsize],start=k):
                text+=f'def certs{m}_{t}_{i} : List Cert := [\n'+',\n'.join(cert(r) for r in c)+']\n'
                text+=f'theorem check{m}_{t}_{i} : checkList {m} {B} {M} {allowed} ((innerChunks {m} {t} {depth}).getD {i} []) certs{m}_{t}_{i}=true := by rfl\n'
            text+='end Kaprekar\n'
            (root/(name+'.lean')).write_text(text)
        text=''.join('import '+x+'\n' for x in imports)+'namespace Kaprekar\nopen KaprekarProjection\n'
        text+=f'def certs{m}_{t} : List (List Cert) := ['+','.join(f'certs{m}_{t}_{i}' for i in range(n))+']\n'
        text+=f'theorem len{m}_{t} : (innerChunks {m} {t} {depth}).length={n} := by rfl\n'
        text+=f'theorem checks{m}_{t} (i : Fin {n}) : checkList {m} {B} {M} {allowed} ((innerChunks {m} {t} {depth}).getD i []) (certs{m}_{t}.getD i [])=true := by\n  fin_cases i\n'
        for i in range(n):text+=f'  · exact check{m}_{t}_{i}\n'
        text+=f'theorem checked{m}_{t} : checkList {m} {B} {M} {allowed} (innerRows {m} {t}) certs{m}_{t}.flatten=true := by\n  rw [←innerChunks_flatten {m} {t} {depth}]\n  apply checkFlatten\n  · rfl\n  · intro i hi; rw [len{m}_{t}] at hi; exact checks{m}_{t} ⟨i,hi⟩\nend Kaprekar\n#print axioms Kaprekar.checked{m}_{t}\n'
        (root/f'Census{m}Part{t}.lean').write_text(text)
    text=''.join(f'import Census{m}Part{t}\n' for t in range(m))+'namespace Kaprekar\nopen KaprekarProjection\n'
    text+=f'theorem upper{m} (b : ℕ) (hb : b∈baseSet {m}) : allowedConclusion {m} {B} {M} {allowed} b := by\n  apply upper_from_inner {m} {B} {M} (by decide) {allowed} _ b hb\n  intro i hi\n  have he : (outerRows {m}).length={m} := by rfl\n  rw [he] at hi\n  interval_cases i\n'
    for t in range(m):text+=f'  · exact ⟨certs{m}_{t}.flatten,checked{m}_{t}⟩\n'
    text+='end Kaprekar\n'+f'#print axioms Kaprekar.upper{m}\n'
    (root/f'Census{m}.lean').write_text(text)
    (root/f'batches{m}.txt').write_text('\n'.join(batches)+'\n')

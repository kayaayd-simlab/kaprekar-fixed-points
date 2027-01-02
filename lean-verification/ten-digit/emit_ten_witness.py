from generate_ten import tcells
from fractions import Fraction as F
import pathlib,math,itertools
families=[
(3,3,[2,2,1,1],[2,2,1,1]),
(15,10,[6,3,3,3,2],[9,5,5,5,3]),
(21,13,[9,5,4,4,2],[15,9,7,7,3]),
(31,18,[12,7,6,5,3],[21,13,11,9,5]),
(31,19,[15,11,10,4,2],[25,19,17,7,3]),
(31,24,[22,20,17,11,1],[29,27,23,15,1]),
(33,26,[24,22,19,13,1],[31,29,25,17,1]),
(35,6,[4,3,2,1,1],[25,21,15,7,5]),
(45,26,[20,15,14,5,3],[35,27,25,9,5]),
(51,28,[18,11,9,8,5],[33,21,17,15,9]),
(51,31,[27,23,16,10,2],[45,39,27,17,3]),
(0,2,[1],[0]),(0,4,[3,2,2,1],[0]*4),(0,8,[7,7,5,3,1],[0]*5),(0,16,[15,13,11,7,1],[0]*5)]
def expr(m,r):
    ds=r[:-2];bc=r[-2];co=r[-1]
    inds=[i for i,a in enumerate(ds) if a]
    if bc==1:
        out=f'BExpr {m}' if co==-1 else f'bExpr {m}'
        if inds:out=f'sub ({out}) (var ({inds[0]} : Fin {m+1}))'
        return f'({out})'
    assert len(inds)==1 and ds[inds[0]]==1
    out=f'var ({inds[0]} : Fin {m+1})'
    if co==-1:out=f'sub ({out}) (lit {m+1} 1)'
    return f'({out})'
s='''import TenCells
import TenAll
import ChosenCells
namespace Kaprekar
open KaprekarProjection
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def chosenT (m t : ℕ) (f g : List Bool) :=
  List.replicate (2*t) (BExpr m)++chooseShuffle g (highChain m) (chooseShuffle f [special m] (rightChain m))
theorem chosenT_perm (m t : ℕ) (hm : 1 ≤ m) (f g : List Bool) : (chosenT m t f g).Perm (rawT m t) := by
  apply compactT_perm m t hm
  exact List.mem_flatMap.mpr ⟨_,choose_mem_shuffles f _ _,List.mem_map.mpr ⟨_,choose_mem_shuffles g _ _,rfl⟩⟩
'''
for M,b0,d0,v in families:
    m=len(d0); t=5-m;name=f'w{M}_{b0}'
    aff=list(zip(v+[M],d0+[b0]));n=m+1
    def evalrow(row):return [sum(row[k]*aff[k][j] for k in range(n))+(row[-1] if j==1 else 0) for j in range(2)]
    for idx,found in enumerate(tcells(m)):
        vals=list(map(evalrow,found))
        if not all([a-b for a,b in zip(vals[k],vals[-1-k])]==(list(map(list,aff[:m]))+[[0,0]]*t)[k] for k in range(5)):continue
        if not all(all(a>=b for a,b in zip(vals[k],vals[k+1])) for k in range(9)):continue
        break
    else: raise ValueError(name)
    xx=[f'{a}*j+{c}' if a else str(c) for a,c in aff]
    s+=f'def {name} : List (Expr {m+1}) := ['+','.join(expr(m,r) for r in found)+']\n'
    u,i=divmod(idx,math.comb(2*m,m))
    slots=set(next(itertools.islice(itertools.combinations(range(2*m),m),i,i+1)))
    f='['+','.join(['false']*u+['true']+['false']*(m-1-u))+']'
    g='['+','.join('true' if j in slots else 'false' for j in range(2*m))+']'
    s+=f'theorem {name}_perm : ({name}).Perm (rawT {m} {t}) := by\n'
    s+=f'  change (chosenT {m} {t} {f} {g}).Perm (rawT {m} {t})\n  exact chosenT_perm {m} {t} (by decide) _ _\n'
    s+=f'theorem {name}_base (j : ℕ) : ({xx[-1]})∈baseTen := by\n'
    s+=f'  let x : Fin {m+1}→ℕ := !['+','.join(xx)+']\n'
    s+=f'  have hA : admissible (x (Fin.last {m})) {m} (dValues {m} x) := by\n'
    s+=f'    change admissible ({xx[-1]}) {m} ['+','.join(xx[:-1])+']\n'
    s+='    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega\n'
    def lin(v):
        return '('+(f'({int(v[0])}:ℤ)*(j:ℤ)+' if v[0] else '')+f'({int(v[1])}:ℤ)'+')'
    lvals='['+','.join(lin(v) for v in vals)+']'
    for k,e in enumerate(xx):s+=f'  have hx{k} : x ({k}:Fin {m+1})={e} := by rfl\n'
    s+=f'  have hEval : {name}.map (fun e=>eval e x)={lvals} := by\n'
    s+=f'    simp only [{name},List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last {m}=({m}:Fin {m+1}) from rfl,{",".join("hx"+str(k) for k in range(m+1))}]\n'
    s+='    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]\n    <;> omega\n'
    s+=f'  have hlen : {name}.length=2*({m}+{t}) := by decide\n'
    s+=f'  apply (baseTen_iff _).mpr\n  refine ⟨{m},by decide,by decide,?_⟩\n  change matchingT ({xx[-1]}) {m} {t}\n'
    s+=f'  rw [matchingT_iff_cells {m} {t} _ (by decide)]\n  refine ⟨{name},{name}_perm,x,(orderCellT_ok {m} {t} (by decide) _ hlen x).mpr ?_,by rfl⟩\n'
    s+='  refine ⟨hA,?_,?_⟩\n  · rw [hEval]\n    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega\n  · rw [hEval]\n'
    dcast='['+','.join('('+e+' : ℕ)' for e in xx[:-1])+']'
    s+=f'    have hD : dValues {m} x={dcast} := by rfl\n'
    s+='    rw [hD]\n    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]\n    <;> omega\n'
s+='end Kaprekar\n'
pathlib.Path('TenWitnesses.lean').write_text(s)

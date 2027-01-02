from generate_certificates import cells,rows
from fractions import Fraction as F
import pathlib,math,itertools
root=pathlib.Path(__file__).parent
families=[
(2,'two', ['j + 1','j + 1','2*j + 2'], [[1,1],[1,1],[2,2]]),
(3,'three', ['2*j+2','2*j+1','j+1','3*j+3'],[[2,2],[2,1],[1,1],[3,3]]),
(4,'four', ['2*j+2','2*j+2','j+1','j+1','3*j+3'],[[2,2],[2,2],[1,1],[1,1],[3,3]]),
(6,'six', ['4*e+3*f+3','4*e+3*f+2','3*e+2*f+2','2*e+2*f+1','2*e+f+1','e+f+1','5*e+4*f+4'],[[4,3,3],[4,3,2],[3,2,2],[2,2,1],[2,1,1],[1,1,1],[5,4,4]]),
(7,'sevenA',['9*j+3','9*j+3','7*j+2','6*j+2','5*j+1','3*j+1','2*j+1','11*j+4'],[[9,3],[9,3],[7,2],[6,2],[5,1],[3,1],[2,1],[11,4]]),
(7,'sevenB',['9*j+4','9*j+3','7*j+3','6*j+2','5*j+2','3*j+1','2*j+1','11*j+5'],[[9,4],[9,3],[7,3],[6,2],[5,2],[3,1],[2,1],[11,5]])]
def expr(m,r):
    # raw digit expression is one variable, one difference, or variable minus constant.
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
s='import ChosenCells\nnamespace Kaprekar\nopen KaprekarProjection\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n'
for m,name,xx,aff in families:
    cols=len(aff[0]); n=m+1
    def transform(r):
        return [sum(r.a[i]*aff[i][j] for i in range(n))+(r.a[-1] if j==cols-1 else 0) for j in range(cols)]
    found=None
    idx={'two':1,'three':23,'four':150,'six':3857,'sevenA':17731,'sevenB':17732}[name]
    found=next(itertools.islice(cells(m),idx,idx+1))
    vals=[[sum(row[k]*aff[k][j] for k in range(n))+(row[-1] if j==cols-1 else 0) for j in range(cols)] for row in found]
    assert all([a-b for a,b in zip(vals[k],vals[-1-k])]==(aff[:m]+[[0]*cols])[k] for k in range(m+1))
    assert all(all(a>=b for a,b in zip(vals[k],vals[k+1])) for k in range(2*m+1))
    assert found is not None
    s+=f'def witness_{name} : List (Expr {m+1}) := ['+','.join(expr(m,r) for r in found)+']\n'
    t,i=divmod(idx,math.comb(2*m,m))
    slots=set(next(itertools.islice(itertools.combinations(range(2*m),m),i,i+1)))
    f='['+','.join(['false']*t+['true']+['false']*(m-1-t))+']'
    g='['+','.join('true' if j in slots else 'false' for j in range(2*m))+']'
    s+=f'theorem witness_{name}_perm : (witness_{name}).Perm (raw {m}) := by\n'
    s+=f'  change (chosen {m} {f} {g}).Perm (raw {m})\n  exact chosen_perm {m} (by decide) _ _\n'
    param='(e f : ℕ)' if name=='six' else '(j : ℕ)'
    s+=f'theorem witness_{name}_base {param} : ({xx[-1]})∈baseSet {m} := by\n'
    s+=f'  let x : Fin {m+1}→ℕ := !['+','.join(xx)+']\n'
    s+=f'  have hA : admissible (x (Fin.last {m})) {m} (dValues {m} x) := by\n'
    s+=f'    change admissible ({xx[-1]}) {m} ['+','.join(xx[:-1])+']\n'
    s+='    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]\n    omega\n'
    vals=[[sum(row[k]*aff[k][j] for k in range(n))+(row[-1] if j==cols-1 else 0) for j in range(cols)] for row in found]
    def lin(v):
        vs=['e','f'] if name=='six' else ['j']
        parts=[f'({int(a)}:ℤ)*({k}:ℤ)' for a,k in zip(v[:-1],vs) if a]
        parts.append(f'({int(v[-1])}:ℤ)')
        return '('+'+'.join(parts)+')'
    lvals='['+','.join(lin(v) for v in vals)+']'
    for k,e in enumerate(xx):s+=f'  have hx{k} : x ({k}:Fin {m+1})={e} := by rfl\n'
    s+=f'  have hEval : witness_{name}.map (fun e=>eval e x)={lvals} := by\n'
    s+=f'    simp only [witness_{name},List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last {m}=({m}:Fin {m+1}) from rfl,{','.join('hx'+str(k) for k in range(m+1))}]\n'
    s+='    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]\n    omega\n'
    s+=f'  have hlen : witness_{name}.length=2*{m}+2 := by decide\n'
    s+=f'  rw [fixed_iff_borrow,matching_iff_cells {m} _ (by decide)]\n  refine ⟨witness_{name},witness_{name}_perm,x,(orderCell_ok {m} (by decide) _ hlen x).mpr ?_,by rfl⟩\n'
    s+='  refine ⟨hA,?_,?_⟩\n  · rw [hEval]\n    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega\n  · rw [hEval]\n'
    dcast='['+','.join('('+e+' : ℕ)' for e in xx[:-1])+']'
    s+=f'    have hD : dValues {m} x={dcast} := by rfl\n'
    s+='    rw [hD]\n    norm_num [List.zipWith_cons_cons,List.reverse_cons]\n    omega\n'
s+='end Kaprekar\n'
(root/'LowerWitnesses.lean').write_text(s)

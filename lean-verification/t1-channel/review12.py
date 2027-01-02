"""Second derivation: SymPy exact matrix elimination and simplex, not Fraction/FM."""
from itertools import combinations
from collections import Counter
import sympy as sp
from sympy.solvers.simplex import lpmax, InfeasibleLPError, UnboundedLPError
from math import lcm,ceil,floor

b=sp.Symbol("b")
def scan(h):
  n=2*h;stat=Counter();maxima=Counter();classes=set();finite=set()
  for k in [h-1]:
    d=sp.symbols(f'd0:{k}')
    # Build subtraction coefficients and perform symbolic borrow from units.
    coeff=list(d)+[0]*(n-2*k)+[-v for v in reversed(d)]
    carry=0; raw=[]
    for j in range(n-1,-1,-1):
      if j>=n-k:
        raw.append(coeff[j]-carry+b);carry=1
      elif j>=k:
        raw.append(coeff[j]-carry+b)
      elif j==k-1:
        raw.append(coeff[j]-carry);carry=0
      else:raw.append(coeff[j])
    assert carry==0
    original=list(reversed(raw))
    l=original[:k]
    r=original[n-k:-1]
    special=original[-1]
    for place in range(k):
      seq=r[:place]+[special]+r[place:]
      for left in combinations(range(2*k),k):
        left=set(left);a=iter(l);c=iter(seq)
        out=[b-1]*(n-2*k)+[next(a) if j in left else next(c) for j in range(2*k)]
        eq=[out[i]-out[-i-1]-(d[i] if i<k else 0) for i in range(h)]
        bounds=[b-2,b-1-d[0],d[-1]-1]+[d[i]-d[i+1] for i in range(k-1)]+[out[i]-out[i+1] for i in range(n-1)]
        stat['cells']+=1
        M,v=sp.linear_eq_to_matrix(eq,(*d,b))
        solution=sp.linsolve((M,v),(*d,b))
        if solution==sp.EmptySet:stat['inconsistent']+=1;continue
        sol=next(iter(solution))
        expr=[sp.expand(z.subs(dict(zip((*d,b),sol)),simultaneous=True)) for z in bounds]
        if any(z.is_number and z<0 for z in expr):stat['invalid']+=1;continue
        if sol[-1]==b and all(z.free_symbols<={b} for z in sol[:-1]):
          lo=sp.Integer(2);hi=sp.oo
          for z in expr:
            a=z.coeff(b);c=z.subs(b,0)
            if a>0:lo=max(lo,-c/a)
            if a<0:hi=min(hi,-c/a)
          if lo>hi:stat['invalid']+=1;continue
          stat['affine']+=1
          assert hi<=8, (hi,sol)
          maxima[hi]+=1
          denom=lcm(*(int(z.coeff(b).q) for z in sol[:-1]),*(int(z.subs(b,0).q) for z in sol[:-1]))
          residues=[j for j in range(denom) if all(z.subs(b,j).is_Integer for z in sol[:-1])]
          for j in residues:
            if hi==sp.oo:
              start=ceil(lo)+(j-ceil(lo))%denom
              assert start==j or (j<2 and start==j+denom)
              classes.add((denom,j))
            else:
              finite.update(q for q in range(ceil(lo),floor(hi)+1) if q%denom==j)
        else:
          cons=[sp.Ge(z,0) for z in expr if not z.is_number]
          try:
            maximum,_=lpmax(sol[-1],cons)
          except InfeasibleLPError:stat['invalid']+=1;continue
          except UnboundedLPError:raise AssertionError((k,sol,cons))
          assert maximum<=8,(k,sol,maximum)
          stat['nonaffine']+=1
          maxima[maximum]+=1
  print('Independent review:',stat,flush=True)
  print('Unbounded classes:', sorted(classes),flush=True)
  print('Finite affine bases:', sorted(finite),flush=True)
  assert stat==Counter(cells=1260,invalid=646,inconsistent=475,affine=60,nonaffine=79),stat
  assert not classes and max(maxima)==8
  print("Maximum base census:", sorted(maxima.items()))
  print("PASS: all feasible rational cells bounded by 8.")
if __name__=="__main__":scan(6)

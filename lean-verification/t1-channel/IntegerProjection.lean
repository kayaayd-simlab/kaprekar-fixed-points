import Mathlib
open scoped BigOperators
open Set
namespace KaprekarProjection

-- Nonnegative integer linear equations, including slack variables for inequalities.
def rowForm {d : ℕ} (a : Fin d→ℤ) (x : Fin d→ℕ) : ℤ :=
  ∑ i,a i*(x i:ℤ)

def solution {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (x : Fin d→ℕ) : Prop :=
  ∀ r,rowForm (A r) x=c r

def projected {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) : Set ℕ :=
  {n | ∃ x,solution A c x ∧ x b=n}

theorem row_add {d : ℕ} (a : Fin d→ℤ) (x y : Fin d→ℕ) :
    rowForm a (x+y)=rowForm a x+rowForm a y := by
  simp only [rowForm,Pi.add_apply,Int.natCast_add,mul_add,Finset.sum_add_distrib]

theorem row_diff {d : ℕ} (a : Fin d→ℤ) (x y : Fin d→ℕ) (h : x≤y) :
    rowForm a (y-x)=rowForm a y-rowForm a x := by
  simp only [rowForm,Pi.sub_apply,Int.ofNat_sub (h _),mul_sub,Finset.sum_sub_distrib]

theorem positive_period {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d)
    (hinf : (projected A c b).Infinite) :
    ∃ a : ℕ, 0<a ∧ ∀ n∈projected A c b,n+a∈projected A c b := by
  classical
  let f := Nat.nth (fun n=>n∈projected A c b)
  have he (n : ℕ) : f n∈projected A c b := Nat.nth_mem_of_infinite hinf n
  have hf : StrictMono f := Nat.nth_strictMono hinf
  choose x hx hb using he
  obtain ⟨g,hg⟩ := (Pi.isPWO (Set.univ : Set (Fin d→ℕ))).exists_monotone_subseq
    (f:=x) (fun _=>Set.mem_univ _)
  have hxy : x (g 0)≤x (g 1) := hg (by omega : (0:ℕ)≤1)
  have hgt : x (g 0) b<x (g 1) b := by rw [hb,hb]; exact hf (g.strictMono Nat.zero_lt_one)
  let w := x (g 1)-x (g 0)
  have hw : ∀ r,rowForm (A r) w=0 := by
    intro r
    rw [row_diff _ _ _ hxy,hx (g 1) r,hx (g 0) r,sub_self]
  have hwp : 0<w b := by change 0<x (g 1) b-x (g 0) b; omega
  refine ⟨w b,hwp,?_⟩
  intro n hn
  obtain ⟨v,hv,hvb⟩ := hn
  refine ⟨v+w,?_,?_⟩
  · intro r; rw [row_add,hv r,hw r,add_zero]
  · simp [Pi.add_apply,hvb]

theorem period_iterate (S : Set ℕ) (a : ℕ) (h : ∀ n∈S,n+a∈S) {n : ℕ} (hn : n∈S) (k : ℕ) :
    n+k*a∈S := by
  induction k with
  | zero => simpa using hn
  | succ k ih => simpa [Nat.succ_mul,add_assoc] using h _ ih

def progression (n a : ℕ) : Set ℕ := {b | ∃ k : ℕ,b=n+k*a}

theorem period_representation (S : Set ℕ) (a : ℕ) (ha : 0<a) (h : ∀ n∈S,n+a∈S) :
    ∃ seeds : Finset ℕ, S=⋃ n∈seeds,progression n a := by
  classical
  let R : Finset ℕ := (Finset.range a).filter (fun r=>∃ n∈S,n%a=r)
  have hex (r : R) : ∃ n,n∈S ∧ n%a=(r:ℕ) := (Finset.mem_filter.mp r.2).2
  let seed : R→ℕ := fun r=>Nat.find (hex r)
  have hseed (r : R) : seed r∈S ∧ seed r%a=(r:ℕ) := Nat.find_spec (hex r)
  have hmin (r : R) {n : ℕ} (hn : n∈S) (hr : n%a=(r:ℕ)) : seed r≤n := Nat.find_min' (hex r) ⟨hn,hr⟩
  refine ⟨R.attach.image (fun r=>seed r),?_⟩
  ext n
  simp only [mem_iUnion,Finset.mem_image,Finset.mem_attach,true_and,progression,mem_setOf_eq]
  constructor
  · intro hn
    have hr : n%a∈R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n ha),n,hn,rfl⟩
    let r : R := ⟨n%a,hr⟩
    have hm := hmin r hn rfl
    have hs := (hseed r).2
    have hd : n=seed r+((n/a)-(seed r/a))*a := by
      have hdiv : seed r/a≤n/a := Nat.div_le_div_right hm
      have h1 := Nat.mod_add_div n a
      have h2 := Nat.mod_add_div (seed r) a
      change seed r%a=n%a at hs
      rw [hs] at h2
      have he := congrArg (fun z : ℕ=>a*z) (Nat.sub_add_cancel hdiv)
      change a*((n/a)-(seed r/a)+seed r/a)=a*(n/a) at he
      rw [Nat.mul_add] at he
      rw [Nat.mul_comm ((n/a)-(seed r/a)) a]
      omega
    exact ⟨seed r,⟨r,rfl⟩,_,hd⟩
  · rintro ⟨s,⟨r,rfl⟩,k,rfl⟩
    exact period_iterate S a h (hseed r).1 k

theorem finite_or_progressions {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) :
    (projected A c b).Finite ∨ ∃ a>0, ∃ seeds : Finset ℕ,
      projected A c b=⋃ n∈seeds,progression n a := by
  classical
  by_cases hf : (projected A c b).Finite
  · exact Or.inl hf
  · obtain ⟨a,ha,hp⟩ := positive_period A c b hf
    exact Or.inr ⟨a,ha,period_representation (projected A c b) a ha hp⟩

end KaprekarProjection
#print axioms KaprekarProjection.finite_or_progressions


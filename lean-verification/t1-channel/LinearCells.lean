import ProjectionAlgorithm
namespace KaprekarProjection
open scoped BigOperators

structure Expr (d : ℕ) where
  coeff : Fin d→ℤ
  const : ℤ
deriving DecidableEq

def eval {d : ℕ} (e : Expr d) (x : Fin d→ℕ) : ℤ := rowForm e.coeff x+e.const

def lit (d : ℕ) (n : ℤ) : Expr d := ⟨0,n⟩
def var {d : ℕ} (i : Fin d) : Expr d := ⟨fun j=>if j=i then 1 else 0,0⟩
def sub {d : ℕ} (e f : Expr d) : Expr d := ⟨e.coeff-f.coeff,e.const-f.const⟩

theorem eval_lit (d : ℕ) (n : ℤ) (x : Fin d→ℕ) : eval (lit d n) x=n := by simp [eval,lit,rowForm]
theorem eval_var {d : ℕ} (i : Fin d) (x : Fin d→ℕ) : eval (var i) x=x i := by
  simp [eval,var,rowForm,ite_mul]
theorem eval_sub {d : ℕ} (e f : Expr d) (x : Fin d→ℕ) :
    eval (sub e f) x=eval e x-eval f x := by
  simp [eval,sub,rowForm,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]; ring

-- A finite cell is a list of affine equalities and weak inequalities.
structure Cell (d : ℕ) where
  eqs : List (Expr d)
  ge : List (Expr d)

def cellSat {d : ℕ} (C : Cell d) (x : Fin d→ℕ) : Prop :=
  (∀ e∈C.eqs,eval e x=0) ∧ (∀ e∈C.ge,0≤eval e x)

def cellA {d : ℕ} (C : Cell d) :
    Fin (C.eqs.length+C.ge.length)→Fin (d+C.ge.length)→ℤ :=
  Fin.addCases
    (fun r=>Fin.addCases (C.eqs.get r).coeff (fun _=>0))
    (fun r=>Fin.addCases (C.ge.get r).coeff (fun j=>if j=r then -1 else 0))

def cellC {d : ℕ} (C : Cell d) : Fin (C.eqs.length+C.ge.length)→ℤ :=
  Fin.addCases (fun r=> -(C.eqs.get r).const) (fun r=> -(C.ge.get r).const)

def restrict {d k : ℕ} (y : Fin (d+k)→ℕ) : Fin d→ℕ := fun i=>y (i.castAdd k)

theorem cell_encode {d : ℕ} (C : Cell d) (x : Fin d→ℕ) :
    cellSat C x ↔ ∃ y : Fin (d+C.ge.length)→ℕ,
      solution (cellA C) (cellC C) y ∧ restrict y=x := by
  constructor
  · intro h
    let sl : Fin C.ge.length→ℕ := fun i=>(eval (C.ge.get i) x).toNat
    let y : Fin (d+C.ge.length)→ℕ := Fin.addCases x sl
    refine ⟨y,?_,?_⟩
    · intro r
      refine Fin.addCases ?_ ?_ r
      · intro j
        have hh := h.1 (C.eqs.get j) (List.get_mem _ _)
        simp only [cellA,cellC,Fin.addCases_left,rowForm,Fin.sum_univ_add,y,Fin.addCases_right,zero_mul,Finset.sum_const_zero,add_zero]
        unfold eval rowForm at hh
        linarith
      · intro j
        have hh := h.2 (C.ge.get j) (List.get_mem _ _)
        simp only [cellA,cellC,Fin.addCases_right,rowForm,Fin.sum_univ_add,y,Fin.addCases_left,ite_mul,neg_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        -- The slack subtracts the evaluated affine inequality.
        have he : (sl j:ℤ)=eval (C.ge.get j) x := Int.toNat_of_nonneg hh
        unfold eval rowForm at he
        linarith
    · funext i; simp [restrict,y]
  · rintro ⟨y,hy,rfl⟩
    constructor
    · intro e he
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp he
      subst e
      have hh := hy (j.castAdd C.ge.length)
      simp only [cellA,cellC,Fin.addCases_left,rowForm,Fin.sum_univ_add,Fin.addCases_right,zero_mul,Finset.sum_const_zero,add_zero] at hh
      unfold eval rowForm restrict
      linarith
    · intro e he
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp he
      subst e
      have hh := hy (j.natAdd C.eqs.length)
      simp only [cellA,cellC,Fin.addCases_right,rowForm,Fin.sum_univ_add,Fin.addCases_left,ite_mul,neg_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
      unfold eval rowForm restrict
      have hs : 0≤(y (j.natAdd d):ℤ) := by positivity
      linarith

def cellDescription {d : ℕ} (C : Cell d) (b : Fin d) : Finset (ℕ×ℕ) :=
  finiteDescription (cellA C) (cellC C) (b.castAdd C.ge.length)

theorem cellDescription_iff {d : ℕ} (C : Cell d) (b : Fin d) (n : ℕ) :
    (∃ x,cellSat C x ∧ x b=n) ↔ ∃ z∈cellDescription C b,n∈progression z.1 z.2 := by
  unfold cellDescription
  rw [←description_iff]
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨y,hy,hr⟩ := (cell_encode C x).mp hx
    refine ⟨y,hy,?_⟩
    have hh := congrFun hr b
    simpa [restrict,hb] using hh
  · rintro ⟨y,hy,hn⟩
    exact ⟨restrict y,(cell_encode C _).mpr ⟨y,hy,rfl⟩,hn⟩

end KaprekarProjection
#print axioms KaprekarProjection.cellDescription_iff

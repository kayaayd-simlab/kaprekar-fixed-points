import LinearCells
import Fixed
namespace Kaprekar
open KaprekarProjection

def dExpr (m : ℕ) : List (Expr (m+1)) :=
  List.ofFn fun i : Fin m=>var i.castSucc
def bExpr (m : ℕ) : Expr (m+1) := var (Fin.last m)
def dValues (m : ℕ) (x : Fin (m+1)→ℕ) : List ℕ := List.ofFn fun i : Fin m=>x i.castSucc

def lowSym {n : ℕ} (b : Expr n) : List (Expr n)→List (Expr n)
  | [] => []
  | a::l => sub b a :: l.map (sub (sub b (lit n 1)))

def decSym {n : ℕ} : List (Expr n)→List (Expr n)
  | [] => []
  | a::l => sub a (lit n 1)::l

def raw (m : ℕ) : List (Expr (m+1)) :=
  let b := bExpr m
  let B := sub b (lit (m+1) 1)
  lowSym b (dExpr m)++[B,B]++decSym (dExpr m).reverse

theorem eval_dExpr (m : ℕ) (x : Fin (m+1)→ℕ) :
    (dExpr m).map (fun e=>eval e x)=(dValues m x).map (fun n : ℕ=>(n:ℤ)) := by
  simp [dExpr,dValues,List.map_ofFn,Function.comp_def,eval_var]

theorem eval_bExpr (m : ℕ) (x : Fin (m+1)→ℕ) :
    eval (bExpr m) x=x (Fin.last m) := eval_var _ _

def lowInt (b : ℤ) : List ℤ→List ℤ
  | [] => []
  | a::l => (b-a)::l.map (fun v=>b-1-v)
def decInt : List ℤ→List ℤ
  | [] => []
  | a::l => (a-1)::l

theorem low_eval {n : ℕ} (x : Fin n→ℕ) (b : Expr n) (l : List (Expr n)) :
    (lowSym b l).map (fun e=>eval e x)=lowInt (eval b x) (l.map (fun e=>eval e x)) := by
  cases l <;> simp [lowSym,lowInt,eval_sub,eval_lit,List.map_map,Function.comp_def]

theorem dec_eval {n : ℕ} (x : Fin n→ℕ) (l : List (Expr n)) :
    (decSym l).map (fun e=>eval e x)=decInt (l.map (fun e=>eval e x)) := by
  cases l <;> simp [decSym,decInt,eval_sub,eval_lit]

theorem low_cast (b : ℕ) (hb : 2≤b) (l : List ℕ) (hl : legal b l) :
    (low b l).map (fun n : ℕ=>(n:ℤ))=lowInt b (l.map (fun n : ℕ=>(n:ℤ))) := by
  cases l with
  | nil => rfl
  | cons a l =>
    have ha := hl a (by simp)
    have hB : 1≤b := by omega
    simp only [low,lowInt,List.map_cons,List.map_map,Int.ofNat_sub ha.le,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hh := hl v (by simp [hv])
    have hvB : v≤b-1 := by omega
    rw [Int.ofNat_sub hvB,Int.ofNat_sub hB]; norm_num

theorem dec_cast (l : List ℕ) (hp : ∀ a∈l,0<a) :
    (decHead l).map (fun n : ℕ=>(n:ℤ))=decInt (l.map (fun n : ℕ=>(n:ℤ))) := by
  cases l with
  | nil => rfl
  | cons a l => simp [decHead,decInt,Int.ofNat_sub (hp a (by simp))]

theorem raw_eval (m : ℕ) (x : Fin (m+1)→ℕ)
    (h : admissible (x (Fin.last m)) m (dValues m x)) :
    (raw m).map (fun e=>eval e x)=(borrow (x (Fin.last m)) (dValues m x)).map (fun n : ℕ=>(n:ℤ)) := by
  obtain ⟨hb,hm,hl,hd,hpos,hpair⟩ := h
  have hB : 1≤x (Fin.last m) := by omega
  simp only [raw,borrow,List.map_append,List.map_cons,List.map_nil,low_eval,dec_eval,eval_sub,eval_lit,eval_bExpr,eval_dExpr,List.map_reverse]
  rw [←low_cast _ hb _ hd,←List.map_reverse,←dec_cast (dValues m x).reverse (by simpa using hpos),Int.ofNat_sub hB]; norm_num

theorem assignment_of_values (m b : ℕ) (d : List ℕ) (h : d.length=m) :
    ∃ x : Fin (m+1)→ℕ, x (Fin.last m)=b ∧ dValues m x=d := by
  let x : Fin (m+1)→ℕ := Fin.lastCases b (fun i=>d.get (i.cast h.symm))
  refine ⟨x,by simp [x],?_⟩
  apply List.ext_get
  · simp [dValues,h]
  · intro j hj1 hj2
    simp only [dValues,List.get_ofFn,x,Fin.lastCases_castSucc,Fin.cast_mk]

end Kaprekar
#print axioms Kaprekar.raw_eval

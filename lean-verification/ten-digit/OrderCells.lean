import Symbolic
namespace Kaprekar
open KaprekarProjection

def pairRows {n : ℕ} : List (Expr n)→List (Expr n)
  | [] => []
  | a::r => r.map (sub a)++pairRows r

theorem pairRows_ok {n : ℕ} (x : Fin n→ℕ) (l : List (Expr n)) :
    (∀ e∈pairRows l,0≤eval e x) ↔ (l.map (fun e=>eval e x)).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [pairRows]
  | cons a r ih =>
    rw [pairRows,List.forall_mem_append,List.forall_mem_map,ih,List.map_cons,List.pairwise_cons,List.forall_mem_map]
    simp [eval_sub,sub_nonneg]

theorem eval_zip_sub {n : ℕ} (x : Fin n→ℕ) (l r : List (Expr n)) :
    (List.zipWith sub l r).map (fun e=>eval e x)=
      List.zipWith (· - ·) (l.map (fun e=>eval e x)) (r.map (fun e=>eval e x)) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => cases r <;> simp [eval_sub,ih]

theorem zip_zero_iff (l r : List ℤ) (hlen : l.length=r.length) :
    (∀ v∈List.zipWith (· - ·) l r,v=0) ↔ l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have hl : l.length=r.length := by simpa using hlen
      simp [List.zipWith_cons_cons,sub_eq_zero,ih r hl]

theorem zeroRows_ok {n : ℕ} (x : Fin n→ℕ) (l r : List (Expr n)) (hlen : l.length=r.length) :
    (∀ e∈List.zipWith sub l r,eval e x=0) ↔
      l.map (fun e=>eval e x)=r.map (fun e=>eval e x) := by
  rw [←zip_zero_iff _ _ (by simpa using hlen),←eval_zip_sub]
  simp

def boundRows (m : ℕ) : List (Expr (m+1)) :=
  [sub (bExpr m) (lit (m+1) 2)] ++
    (dExpr m).map (fun e=>sub e (lit (m+1) 1)) ++
    (dExpr m).map (fun e=>sub (sub (bExpr m) (lit (m+1) 1)) e) ++
    pairRows (dExpr m)

theorem boundRows_ok (m : ℕ) (hm : 1 ≤ m) (x : Fin (m+1)→ℕ) :
    (∀ e∈boundRows m,0≤eval e x) ↔
      admissible (x (Fin.last m)) m (dValues m x) := by
  have he := eval_dExpr m x
  have hbase : ∀ (k : ℤ),
      (∀ e∈dExpr m,k≤eval e x) ↔ ∀ z∈dValues m x,k≤(z:ℤ) := by
    intro k
    rw [←List.forall_mem_map,he,List.forall_mem_map]
  have hbase' : ∀ (k : ℤ),
      (∀ e∈dExpr m,eval e x≤k) ↔ ∀ z∈dValues m x,(z:ℤ)≤k := by
    intro k
    simpa only [List.forall_mem_map] using Iff.of_eq (congrArg (fun l : List ℤ=>∀ z∈l,z≤k) he)
  have hl : (dValues m x).length=m := by simp [dValues]
  simp only [boundRows,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_map,
    eval_sub,eval_lit,eval_bExpr,sub_nonneg,pairRows_ok,he,List.pairwise_map]
  rw [hbase 1,hbase' ((x (Fin.last m):ℤ)-1)]
  constructor
  · rintro ⟨⟨⟨hb,hpos⟩,hupper⟩,hpair⟩
    refine ⟨by exact_mod_cast hb,hm,hl,?_ ,?_,?_⟩
    · intro a ha
      have hh := hupper a ha
      omega
    · intro a ha
      have hh := hpos a ha
      omega
    · exact hpair.imp (by intro a b hab; exact_mod_cast hab)
  · rintro ⟨hb,_,_,hlegal,hpos,hpair⟩
    refine ⟨⟨⟨by exact_mod_cast hb,?_⟩,?_⟩,?_⟩
    · intro a ha; have hh := hpos a ha; omega
    · intro a ha; have hh := hlegal a ha; omega
    · exact hpair.imp (by intro a b hab; exact_mod_cast hab)

def gapRows (m : ℕ) (s : List (Expr (m+1))) : List (Expr (m+1)) :=
  List.zipWith sub (s.take (m+1)) (s.drop (m+1)).reverse

def orderCell (m : ℕ) (s : List (Expr (m+1))) : Cell (m+1) :=
  ⟨List.zipWith sub (gapRows m s) (dExpr m++[lit (m+1) 0]),
    boundRows m++pairRows s⟩

theorem gapRows_eval (m : ℕ) (s : List (Expr (m+1))) (x : Fin (m+1)→ℕ) :
    (gapRows m s).map (fun e=>eval e x)=
      List.zipWith (· - ·) ((s.map (fun e=>eval e x)).take (m+1))
        (((s.map (fun e=>eval e x)).drop (m+1)).reverse) := by
  simp [gapRows,eval_zip_sub,List.map_take,List.map_drop,List.map_reverse]

theorem raw_len (m : ℕ) : (raw m).length=2*m+2 := by
  have hlow {n : ℕ} (b : Expr n) (l : List (Expr n)) :
      (lowSym b l).length=l.length := by cases l <;> simp [lowSym]
  have hdec {n : ℕ} (l : List (Expr n)) :
      (decSym l).length=l.length := by cases l <;> simp [decSym]
  simp [raw,hlow,hdec,dExpr]; omega

theorem orderCell_ok (m : ℕ) (hm : 1 ≤ m) (s : List (Expr (m+1))) (hs : s.length=2*m+2)
    (x : Fin (m+1)→ℕ) :
    cellSat (orderCell m s) x ↔
      admissible (x (Fin.last m)) m (dValues m x) ∧
      (s.map (fun e=>eval e x)).Pairwise (· ≥ ·) ∧
      List.zipWith (· - ·) ((s.map (fun e=>eval e x)).take (m+1))
        (((s.map (fun e=>eval e x)).drop (m+1)).reverse)
        =(dValues m x).map (fun n : ℕ=>(n:ℤ))++[0] := by
  have hl : (gapRows m s).length=(dExpr m++[lit (m+1) 0]).length := by
    simp [gapRows,hs,dExpr]; omega
  simp only [cellSat,orderCell,zeroRows_ok x _ _ hl,gapRows_eval,List.map_append,eval_dExpr,List.map_cons,List.map_nil,eval_lit,List.forall_mem_append,boundRows_ok m hm x,pairRows_ok]
  tauto

end Kaprekar
#print axioms Kaprekar.orderCell_ok

import TenBorrow
import TinyCells
import CompactCells
namespace Kaprekar
open KaprekarProjection

def rawT (m t : ℕ) : List (Expr (m+1)) :=
  lowSym (bExpr m) (dExpr m)++List.replicate (2*t) (BExpr m)++decSym (dExpr m).reverse

theorem rawT_len (m t : ℕ) : (rawT m t).length=2*(m+t) := by
  have hlow {n : ℕ} (b : Expr n) (l : List (Expr n)) :
      (lowSym b l).length=l.length := by cases l <;> simp [lowSym]
  have hdec {n : ℕ} (l : List (Expr n)) :
      (decSym l).length=l.length := by cases l <;> simp [decSym]
  simp [rawT,hlow,hdec,dExpr]; omega

theorem rawT_eval (m t : ℕ) (x : Fin (m+1)→ℕ)
    (h : admissible (x (Fin.last m)) m (dValues m x)) :
    (rawT m t).map (fun e=>eval e x)=(borrowT (x (Fin.last m)) t (dValues m x)).map (fun n : ℕ=>(n:ℤ)) := by
  obtain ⟨hb,hm,hl,hd,hpos,hpair⟩ := h
  have hB : 1≤x (Fin.last m) := by omega
  simp only [rawT,borrowT,List.map_append,List.map_replicate,low_eval,dec_eval,eval_sub,eval_lit,eval_bExpr,eval_dExpr,List.map_reverse,BExpr]
  rw [←low_cast _ hb _ hd,←List.map_reverse,←dec_cast (dValues m x).reverse (by simpa using hpos),Int.ofNat_sub hB]; norm_num

def gapRowsT (m t : ℕ) (s : List (Expr (m+1))) : List (Expr (m+1)) :=
  List.zipWith sub (s.take (m+t)) (s.drop (m+t)).reverse

def orderCellT (m t : ℕ) (s : List (Expr (m+1))) : Cell (m+1) :=
  ⟨List.zipWith sub (gapRowsT m t s) (dExpr m++List.replicate t (lit (m+1) 0)),
    boundRows m++pairRows s⟩

theorem orderCellT_ok (m t : ℕ) (hm : 1 ≤ m) (s : List (Expr (m+1))) (hs : s.length=2*(m+t))
    (x : Fin (m+1)→ℕ) :
    cellSat (orderCellT m t s) x ↔
      admissible (x (Fin.last m)) m (dValues m x) ∧
      (s.map (fun e=>eval e x)).Pairwise (· ≥ ·) ∧
      List.zipWith (· - ·) ((s.map (fun e=>eval e x)).take (m+t))
        (((s.map (fun e=>eval e x)).drop (m+t)).reverse)
        =(dValues m x).map (fun n : ℕ=>(n:ℤ))++List.replicate t 0 := by
  have hl : (gapRowsT m t s).length=(dExpr m++List.replicate t (lit (m+1) 0)).length := by
    simp [gapRowsT,hs,dExpr]; omega
  have hgap : (gapRowsT m t s).map (fun e=>eval e x)=List.zipWith (· - ·) ((s.map (fun e=>eval e x)).take (m+t)) (((s.map (fun e=>eval e x)).drop (m+t)).reverse) := by
    simp [gapRowsT,eval_zip_sub,List.map_take,List.map_drop,List.map_reverse]
  simp only [cellSat,orderCellT,zeroRows_ok x _ _ hl,hgap,List.map_append,eval_dExpr,List.map_replicate,eval_lit,List.forall_mem_append,boundRows_ok m hm x,pairRows_ok]
  tauto

def compactT (m t : ℕ) : List (List (Expr (m+1))) :=
  (shuffles [special m] (rightChain m)).flatMap fun rr=>
    (shuffles (highChain m) rr).map fun s=>List.replicate (2*t) (BExpr m)++s

theorem compactT_perm (m t : ℕ) (hm : 1 ≤ m) (s : List (Expr (m+1))) (hs : s∈compactT m t) :
    s.Perm (rawT m t) := by
  obtain ⟨rr,hrr,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  have hp := shuffle_perm _ _ _ hv
  have hpR := shuffle_perm _ _ _ hrr
  have hD : dExpr m≠[] := by
    intro he; have hh := congrArg List.length he; simp [dExpr] at hh; omega
  obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil hD
  have hraw : rawT m t = (special m::((l.map (sub (BExpr m)))))++List.replicate (2*t) (BExpr m)++decSym (dExpr m).reverse := by
    simp [rawT,special,lowSym,BExpr,h]
  have hr : rightChain m = (l.map (sub (BExpr m))).reverse := by simp [rightChain,h,List.map_reverse]
  have hhi : (highChain m).Perm (decSym (dExpr m).reverse) := List.reverse_perm _
  rw [hraw]
  apply (hp.append_left _).trans
  apply (List.Perm.append_left _ (List.Perm.append hhi hpR)).trans
  rw [hr]
  have hR : ([special m]++(l.map (sub (BExpr m))).reverse).Perm (special m::l.map (sub (BExpr m))) :=
    (List.reverse_perm _).cons _
  apply (List.Perm.append_left _ (hR.append_left _)).trans
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=List.replicate (2*t) (BExpr m)++decSym (dExpr m).reverse) (l₂:=special m::l.map (sub (BExpr m))))

theorem compactT_sorted_exists (m t : ℕ) (x : Fin (m+1)→ℕ)
    (h : admissible (x (Fin.last m)) m (dValues m x)) :
    ∃ s∈compactT m t,(s.map (fun e=>eval e x)).Pairwise (· ≥ ·) := by
  obtain ⟨s,hs,hS⟩ := compact_sorted_exists m x h
  obtain ⟨rr,hrr,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  refine ⟨List.replicate (2*t) (BExpr m)++v,List.mem_flatMap.mpr ⟨rr,hrr,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,?_⟩
  simp only [List.map_append,List.map_replicate]
  simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.pairwise_cons] at hS
  apply List.pairwise_append.mpr
  refine ⟨?_,hS.2.2,?_⟩
  · apply List.pairwise_replicate.mpr
    simp
  · intro a ha b hb
    have he : a=eval (BExpr m) x := (List.mem_replicate.mp ha).2
    rw [he]
    exact hS.2.1 b hb

def tinyCellT (m t : ℕ) (s : List (Expr (m+1))) : Cell (m+1) :=
  ⟨(orderCellT m t s).eqs,tinyBoundRows m++adjRows s⟩

theorem tinyT_sound (m t : ℕ) (s : List (Expr (m+1))) (x : Fin (m+1)→ℕ)
    (h : cellSat (orderCellT m t s) x) : cellSat (tinyCellT m t s) x := by
  refine ⟨h.1,?_⟩
  intro e he
  change e∈tinyBoundRows m++adjRows s at he
  rcases List.mem_append.mp he with he|he
  · exact h.2 _ (List.mem_append_left _ (tinyBound_subset _ _ he))
  · exact h.2 _ (List.mem_append_right _ (adjRows_subset _ _ he))

end Kaprekar

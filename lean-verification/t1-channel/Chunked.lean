import FastCells
namespace Kaprekar
open KaprekarProjection

def prefRows {α : Type} (p l r : List α) : List (List α) :=
  (shufflesFast l r).map (fun s=>p++s)
theorem prefRows_cons {α : Type} (p l r : List α) (a b : α) :
    prefRows p (a::l) (b::r) =
      prefRows (p++[a]) l (b::r) ++ prefRows (p++[b]) (a::l) r := by
  simp [prefRows,shufflesFast_eq,shuffles,List.map_append,List.map_map,Function.comp_def,List.append_assoc]

def chunks {α : Type} : ℕ→List α→List α→List α→List (List (List α))
  | 0,p,l,r => [prefRows p l r]
  | _+1,p,[],r => [prefRows p [] r]
  | _+1,p,l,[] => [prefRows p l []]
  | k+1,p,a::l,b::r => chunks k (p++[a]) l (b::r) ++ chunks k (p++[b]) (a::l) r

theorem chunks_flatten {α : Type} (k : ℕ) (p l r : List α) :
    (chunks k p l r).flatten=prefRows p l r := by
  induction k generalizing p l r with
  | zero => simp [chunks]
  | succ k ih =>
    cases l <;> cases r <;> simp [chunks,List.flatten_append,ih,prefRows_cons]

def outerRows (m : ℕ) := shufflesFast [special m] (rightChain m)
def rightAt (m i : ℕ) := (outerRows m).getD i []
def innerRows (m i : ℕ) := prefRows [BExpr m,BExpr m] (highChain m) (rightAt m i)
def innerChunks (m i depth : ℕ) :=
  chunks depth [BExpr m,BExpr m] (highChain m) (rightAt m i)

theorem innerChunks_flatten (m i depth : ℕ) : (innerChunks m i depth).flatten=innerRows m i :=
  chunks_flatten _ _ _ _

theorem checkFlatten (m B M : ℕ) (allowed : List ℕ)
    (ls : List (List (List (Expr (m+1))))) (cs : List (List Cert))
    (hLen : ls.length=cs.length)
    (h : ∀ i<ls.length,checkList m B M allowed (ls.getD i []) (cs.getD i [])=true) :
    checkList m B M allowed ls.flatten cs.flatten=true := by
  induction ls generalizing cs with
  | nil => cases cs <;> simp_all [checkList]
  | cons l ls ih =>
    cases cs with
    | nil => simp at hLen
    | cons c cs =>
      simp only [List.flatten_cons]
      apply checkList_append
      · simpa using h 0 (by simp)
      · apply ih cs (by simpa using hLen)
        intro i hi
        have hh := h (i+1) (by simpa using Nat.succ_lt_succ hi)
        simpa [List.getD_cons_succ] using hh

theorem upper_from_inner (m B M : ℕ) (hm : 1 ≤ m) (allowed : List ℕ)
    (h : ∀ i<(outerRows m).length, ∃ cs,checkList m B M allowed (innerRows m i) cs=true)
    (b : ℕ) (hb : b∈baseSet m) : allowedConclusion m B M allowed b := by
  obtain ⟨s,hs,x,hx,he⟩ := (compact_iff m b hm).mp hb
  rw [←compactFast_eq] at hs
  obtain ⟨rr,hrr,hs⟩ := List.mem_flatMap.mp hs
  have hh : rr∈outerRows m := hrr
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
  have hr : rightAt m i=rr := by
    unfold rightAt
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  obtain ⟨certs,hcerts⟩ := h i i.isLt
  have hmem : s∈innerRows m i := by
    unfold innerRows prefRows
    rw [hr]
    exact hs
  rw [←he]
  exact checkList_sound m B M allowed _ _ hcerts _ hmem _ hx

theorem innerRows_mem_compact (m i : ℕ) (hi : i<(outerRows m).length)
    (s : List (Expr (m+1))) (hs : s∈innerRows m i) : s∈compact m := by
  rw [←compactFast_eq]
  unfold compactFast innerRows prefRows at *
  apply List.mem_flatMap.mpr
  refine ⟨rightAt m i,?_,hs⟩
  unfold rightAt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

end Kaprekar

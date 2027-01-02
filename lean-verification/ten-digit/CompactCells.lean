import CellSemantics
namespace Kaprekar
open KaprekarProjection

def shuffles {α : Type} : List α→List α→List (List α)
  | [], r => [r]
  | l, [] => [l]
  | a::l,b::r =>
    (shuffles l (b::r)).map (a::·)++(shuffles (a::l) r).map (b::·)
termination_by l r => l.length+r.length

theorem merge_mem_shuffles {α : Type} (le : α→α→Bool) (l r : List α) :
    List.merge l r le∈shuffles l r := by
  match l,r with
  | [],r => simp [shuffles,List.merge]
  | a::l,[] => simp [shuffles,List.merge]
  | a::l,b::r =>
    rw [shuffles,List.cons_merge_cons]
    split <;> rename_i h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,merge_mem_shuffles le l (b::r),rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,merge_mem_shuffles le (a::l) r,rfl⟩)
termination_by l.length+r.length

theorem shuffle_perm {α : Type} (l r s : List α) (h : s∈shuffles l r) :
    s.Perm (l++r) := by
  match l,r with
  | [],r =>
    have he : s=r := by simpa [shuffles] using h
    subst s; exact List.Perm.refl _
  | a::l,[] =>
    have he : s=a::l := by simpa [shuffles] using h
    subst s; simp
  | a::l,b::r =>
    rw [shuffles,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact (shuffle_perm l (b::r) t ht).cons a
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact ((shuffle_perm (a::l) r t ht).cons b).trans (List.perm_middle (a:=b) (l₁:=a::l) (l₂:=r)).symm
termination_by l.length+r.length

def BExpr (m : ℕ) := sub (bExpr m) (lit (m+1) 1)
def highChain (m : ℕ) := (decSym (dExpr m).reverse).reverse
def rightChain (m : ℕ) := ((dExpr m).drop 1).reverse.map (sub (BExpr m))
def special (m : ℕ) := sub (bExpr m) ((dExpr m).headD (lit (m+1) 0))

def compact (m : ℕ) : List (List (Expr (m+1))) :=
  (shuffles [special m] (rightChain m)).flatMap fun rr=>
    (shuffles (highChain m) rr).map fun s=>[BExpr m,BExpr m]++s

theorem compact_perm (m : ℕ) (hm : 1 ≤ m) (s : List (Expr (m+1))) (hs : s∈compact m) :
    s.Perm (raw m) := by
  obtain ⟨rr,hrr,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have hp := shuffle_perm _ _ _ ht
  have hpR := shuffle_perm _ _ _ hrr
  have hD : dExpr m≠[] := by
    intro he
    have hh := congrArg List.length he
    simp [dExpr] at hh
    omega
  obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil hD
  have hraw : raw m = (special m::((l.map (sub (BExpr m)))))++[BExpr m,BExpr m]++decSym (dExpr m).reverse := by
    simp [raw,special,lowSym,BExpr,h]
  have hr : rightChain m = (l.map (sub (BExpr m))).reverse := by simp [rightChain,h,List.map_reverse]
  have hhi : (highChain m).Perm (decSym (dExpr m).reverse) := List.reverse_perm _
  rw [hraw]
  apply (hp.append_left _).trans
  apply (List.Perm.append_left _ (List.Perm.append hhi hpR)).trans
  rw [hr]
  have hR : ([special m]++(l.map (sub (BExpr m))).reverse).Perm (special m::l.map (sub (BExpr m))) :=
    (List.reverse_perm _).cons _
  apply (List.Perm.append_left _ (hR.append_left _)).trans
  -- Rotate the three blocks to the raw little-endian order.
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=[BExpr m,BExpr m]++decSym (dExpr m).reverse) (l₂:=special m::l.map (sub (BExpr m))))

theorem decInt_sorted (l : List ℤ) (h : l.Pairwise (· ≤ ·)) :
    (decInt l).Pairwise (· ≤ ·) := by
  cases l with
  | nil => simp [decInt]
  | cons a r =>
    rw [decInt,List.pairwise_cons] at ⊢
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp h
    exact ⟨fun b hb=>by have := ha b hb; omega,hr⟩

theorem decInt_upper (l : List ℤ) (B : ℤ) (h : ∀ a∈l,a≤B) :
    ∀ a∈decInt l,a≤B := by
  cases l with
  | nil => simp [decInt]
  | cons a r =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · have hh := h a (by simp); omega
    · exact h b (by simp [hb])

theorem compact_sorted_exists (m : ℕ) (x : Fin (m+1)→ℕ)
    (h : admissible (x (Fin.last m)) m (dValues m x)) :
    ∃ s∈compact m,(s.map (fun e=>eval e x)).Pairwise (· ≥ ·) := by
  let f := fun e : Expr (m+1)=>eval e x
  let le := fun e g : Expr (m+1)=>decide (f e≥f g)
  let B := (x (Fin.last m):ℤ)-1
  obtain ⟨hb,hm,hl,hd,hpos,hpair⟩ := h
  have hD : (dExpr m).map f=(dValues m x).map (fun n : ℕ=>(n:ℤ)) := eval_dExpr m x
  have hdS : ((dExpr m).map f).Pairwise (· ≥ ·) := by rw [hD,cast_pairwise]; exact hpair
  have hdU : ∀ v∈(dExpr m).map f,v≤B := by
    intro v hv
    rw [hD] at hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have hh := hd a ha
    dsimp [B]
    omega
  have hdP : ∀ v∈(dExpr m).map f,1≤v := by
    intro v hv
    rw [hD] at hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have hh := hpos a ha
    omega
  have hB : f (BExpr m)=B := by simp [f,BExpr,eval_sub,eval_bExpr,eval_lit,B]
  have hhighE : (highChain m).map f=(decInt ((dExpr m).map f).reverse).reverse := by
    simp [highChain,List.map_reverse,dec_eval,f]
  have hhighS : ((highChain m).map f).Pairwise (· ≥ ·) := by
    rw [hhighE,List.pairwise_reverse]
    apply decInt_sorted
    rwa [List.pairwise_reverse]
  have hhighU : ∀ v∈(highChain m).map f,v≤B := by
    rw [hhighE]
    intro v hv
    apply decInt_upper _ B (fun z hz=>hdU z (List.mem_reverse.mp hz))
    simpa using hv
  have hrightE : (rightChain m).map f=(((dExpr m).map f).drop 1).reverse.map (fun v=>B-v) := by
    simp [rightChain,List.map_map,Function.comp_def,List.map_reverse,List.map_drop,f,eval_sub,show eval (BExpr m) x=B from hB]
  have hrightS : ((rightChain m).map f).Pairwise (· ≥ ·) := by
    rw [hrightE,List.pairwise_map,List.pairwise_reverse]
    have hh := hdS.sublist (List.drop_sublist 1 ((dExpr m).map f))
    apply hh.imp
    intro a b hab
    omega
  have hrightU : ∀ v∈(rightChain m).map f,v≤B := by
    rw [hrightE]
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have hh : a∈((dExpr m).map f).drop 1 := by simpa using ha
    have hh' := hdP a (List.mem_of_mem_drop hh)
    omega
  have hspecialU : f (special m)≤B := by
    have hne : dExpr m≠[] := by
      intro he; have hh := congrArg List.length he
      simp [dExpr] at hh; omega
    obtain ⟨a,l,hdc⟩ := List.exists_cons_of_ne_nil hne
    have ha := hdP (f a) (by simp [hdc])
    simp [special,hdc,f,eval_sub,eval_bExpr,B] at *
    omega
  have hTrans : ∀ a b c, le a b → le b c → le a c := by
    intro a b c h₁ h₂; simp [le] at *; linarith
  have hTotal : ∀ a b, le a b || le b a := by
    intro a b; simpa [le] using le_total (f b) (f a)
  have hR : (rightChain m).Pairwise (fun a b=>le a b) := by
    simpa [List.pairwise_map,le] using hrightS
  have hL : (highChain m).Pairwise (fun a b=>le a b) := by
    simpa [List.pairwise_map,le] using hhighS
  let rr := List.merge [special m] (rightChain m) le
  have hrrS : rr.Pairwise (fun a b=>le a b) := List.sorted_merge hTrans hTotal _ _ (by simp) hR
  let t := List.merge (highChain m) rr le
  have htS : t.Pairwise (fun a b=>le a b) := List.sorted_merge hTrans hTotal _ _ hL hrrS
  have htU : ∀ a∈t, f a≤B := by
    intro a ha
    have hh : a∈highChain m ∨ a∈rr := List.mem_merge.mp ha
    rcases hh with hh|hh
    · exact hhighU _ (List.mem_map.mpr ⟨a,hh,rfl⟩)
    · have hhh : a∈[special m] ∨ a∈rightChain m := List.mem_merge.mp hh
      rcases hhh with hhh|hhh
      · have : a=special m := by simpa using hhh
        rwa [this]
      · exact hrightU _ (List.mem_map.mpr ⟨a,hhh,rfl⟩)
  refine ⟨[BExpr m,BExpr m]++t,?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨rr,merge_mem_shuffles le _ _,List.mem_map.mpr ⟨t,merge_mem_shuffles le _ _,rfl⟩⟩
  · simp only [List.map_append,List.map_cons,List.map_nil,hB,List.pairwise_cons,List.mem_cons,List.mem_map]
    have hts : (t.map f).Pairwise (· ≥ ·) := by simpa [List.pairwise_map,le] using htS
    have hu : ∀ z∈t.map f,z≤B := by
      intro z hz; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact htU a ha
    change ([f (BExpr m),f (BExpr m)]++(t.map f)).Pairwise (· ≥ ·)
    rw [hB]
    simp only [List.cons_append,List.nil_append,List.pairwise_cons]
    exact ⟨by intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact le_rfl; exact hu z hz,hu,hts⟩

theorem compact_iff (m b : ℕ) (hm : 1 ≤ m) :
    b∈baseSet m ↔ ∃ s∈compact m,∃ x : Fin (m+1)→ℕ,
      cellSat (orderCell m s) x ∧ x (Fin.last m)=b := by
  rw [fixed_iff_borrow,matching_iff_cells m b hm]
  constructor
  · rintro ⟨s,hsp,x,hcell,hb⟩
    have hslen := hsp.length_eq.trans (raw_len m)
    have hh := (orderCell_ok m hm s hslen x).mp hcell
    obtain ⟨t,ht,htsort⟩ := compact_sorted_exists m x hh.1
    have htp := compact_perm m hm t ht
    have htlen := htp.length_eq.trans (raw_len m)
    have hp := (htp.trans hsp.symm).map (fun e=>eval e x)
    have he := List.Perm.eq_of_sorted (le := fun (a b : ℤ)=>a≥b)
      (fun a b _ _ h₁ h₂=>le_antisymm h₂ h₁) htsort hh.2.1 hp
    refine ⟨t,ht,x,(orderCell_ok m hm t htlen x).mpr ?_,hb⟩
    rw [he]
    exact hh
  · rintro ⟨s,hs,x,hcell,hb⟩
    exact ⟨s,compact_perm m hm s hs,x,hcell,hb⟩

end Kaprekar
#print axioms Kaprekar.compact_sorted_exists
#print axioms Kaprekar.compact_perm

#print axioms Kaprekar.compact_iff

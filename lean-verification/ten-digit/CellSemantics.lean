import OrderCells
namespace Kaprekar
open KaprekarProjection

-- A permutation of a mapped list lifts to a permutation of the original list.
theorem liftMapPerm {α β : Type} (f : α→β) (l : List α) (t : List β)
    (h : (l.map f).Perm t) :
    ∃ s : List α, s.Perm l ∧ s.map f=t := by
  induction t generalizing l with
  | nil =>
    have hz : l.length=0 := by simpa using h.length_eq
    have hl : l=[] := List.length_eq_zero_iff.mp hz
    subst l
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons b t ih =>
    have hb : b∈l.map f := h.symm.subset (by simp)
    obtain ⟨a,ha,hab⟩ := List.mem_map.mp hb
    obtain ⟨u,v,hl⟩ := List.append_of_mem ha
    subst l
    have hm : (a::(u++v)).Perm (u++a::v) := List.perm_middle.symm
    have hs := (hm.map f).trans h
    simp only [List.map_cons,hab] at hs
    obtain ⟨s,hp,he⟩ := ih (u++v) hs.cons_inv
    exact ⟨a::s,(hp.cons a).trans hm,by simp [hab,he]⟩

theorem cast_pairwise (l : List ℕ) :
    (l.map (fun n : ℕ=>(n:ℤ))).Pairwise (· ≥ ·) ↔ l.Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  constructor <;> intro h <;> apply h.imp <;> intro a b hab <;> exact_mod_cast hab

theorem zip_cast_sub (a c : List ℕ) (h : List.Forall₂ (· ≥ ·) a c) :
    List.zipWith (· - ·) (a.map (fun n : ℕ=>(n:ℤ))) (c.map (fun n : ℕ=>(n:ℤ))) =
    (List.zipWith Nat.sub a c).map (fun n : ℕ=>(n:ℤ)) := by
  induction h with
  | nil => rfl
  | cons hxy h ih =>
    simp [Int.ofNat_sub hxy,ih]

theorem matching_iff_cells (m b : ℕ) (hm : 1 ≤ m) :
    matchingBorrow b m ↔
      ∃ s : List (Expr (m+1)), s.Perm (raw m) ∧
        ∃ x : Fin (m+1)→ℕ, cellSat (orderCell m s) x ∧ x (Fin.last m)=b := by
  constructor
  · rintro ⟨d,a,c,hd,hs,hp⟩
    obtain ⟨x,hb,hx⟩ := assignment_of_values m b d hd.2.2.1
    have hadd : admissible (x (Fin.last m)) m (dValues m x) := by simpa [hb,hx] using hd
    have he := raw_eval m x hadd
    rw [hb,hx] at he
    have hmap : ((raw m).map (fun e=>eval e x)).Perm ((a++c.reverse).map (fun n : ℕ=>(n:ℤ))) := by
      rw [he]; exact hp.map _
    obtain ⟨s,hsp,hsev⟩ := liftMapPerm (fun e=>eval e x) (raw m) _ hmap
    have hlen : s.length=2*m+2 := hsp.length_eq.trans (raw_len m)
    refine ⟨s,hsp,x,(orderCell_ok m hm s hlen x).mpr ?_,hb⟩
    refine ⟨hadd,?_,?_⟩
    · rw [hsev,cast_pairwise]
      exact hs.2.2.1
    · have ha : a.length=m+1 := by rw [hs.1,hd.2.2.1]
      have hc : c.length=m+1 := by rw [hs.2.1,hd.2.2.1]
      have hge : List.Forall₂ (· ≥ ·) a c := by
        apply forall₂_of_cross a c (ha.trans hc.symm)
        intro u hu v hv
        exact (List.pairwise_append.mp hs.2.2.1).2.2 u hu v (by simpa using hv)
      rw [hsev,List.map_append,List.map_reverse]
      have ht : (((a.map (fun n : ℕ=>(n:ℤ)))++(c.map (fun n : ℕ=>(n:ℤ))).reverse).take (m+1))=a.map (fun n : ℕ=>(n:ℤ)) := by
        have hla : (a.map (fun n : ℕ=>(n:ℤ))).length=m+1 := by simpa using ha
        rw [←hla]
        simp
      have hdrop : (((a.map (fun n : ℕ=>(n:ℤ)))++(c.map (fun n : ℕ=>(n:ℤ))).reverse).drop (m+1))=(c.map (fun n : ℕ=>(n:ℤ))).reverse := by
        have hla : (a.map (fun n : ℕ=>(n:ℤ))).length=m+1 := by simpa using ha
        rw [←hla]
        simp
      rw [ht,hdrop,List.reverse_reverse,zip_cast_sub a c hge,hs.2.2.2,hx]
      simp
  · rintro ⟨s,hsp,x,hcell,hb⟩
    have hlen : s.length=2*m+2 := hsp.length_eq.trans (raw_len m)
    obtain ⟨hadd,hord,hgap⟩ := (orderCell_ok m hm s hlen x).mp hcell
    let l := s.map (fun e=>eval e x)
    let w := l.map Int.toNat
    have hpermInt : l.Perm ((borrow (x (Fin.last m)) (dValues m x)).map (fun n : ℕ=>(n:ℤ))) := by
      unfold l
      rw [←raw_eval m x hadd]
      exact hsp.map _
    have hnn : ∀ z∈l,0≤z := by
      intro z hz
      have hmemb := hpermInt.subset hz
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hmemb
      positivity
    have hwcast : w.map (fun n : ℕ=>(n:ℤ))=l := by
      unfold w
      rw [List.map_map]
      calc
        _ = l.map id := by
          apply List.map_congr_left
          intro z hz
          exact Int.toNat_of_nonneg (hnn z hz)
        _ = l := List.map_id l
    have hwperm : w.Perm (borrow (x (Fin.last m)) (dValues m x)) := by
      have hh := hpermInt.map Int.toNat
      simpa [w,List.map_map,Function.comp_def] using hh
    let a := w.take (m+1)
    let c := (w.drop (m+1)).reverse
    have hwlen : w.length=2*m+2 := by simp [w,l,hlen]
    have ha : a.length=m+1 := by simp [a,hwlen]; omega
    have hc : c.length=m+1 := by simp [c,hwlen]; omega
    have hw : a++c.reverse=w := by simp [a,c,List.take_append_drop]
    have hpair : w.Pairwise (· ≥ ·) := by
      apply (cast_pairwise w).mp
      rw [hwcast]
      exact hord
    have hge : List.Forall₂ (· ≥ ·) a c := by
      apply forall₂_of_cross a c (ha.trans hc.symm)
      intro u hu v hv
      have hh : (a++c.reverse).Pairwise (· ≥ ·) := hw ▸ hpair
      exact (List.pairwise_append.mp hh).2.2 u hu v (by simpa using hv)
    have hag : a.map (fun n : ℕ=>(n:ℤ))=l.take (m+1) := by simp [a,List.map_take,hwcast]
    have hcg : c.map (fun n : ℕ=>(n:ℤ))=(l.drop (m+1)).reverse := by simp [c,List.map_drop,List.map_reverse,hwcast]
    have hgap' := zip_cast_sub a c hge
    rw [hag,hcg] at hgap'
    change List.zipWith (· - ·) (l.take (m+1)) (l.drop (m+1)).reverse=_ at hgap
    rw [hgap] at hgap'
    have hgapNat : List.zipWith Nat.sub a c=dValues m x++[0] := by
      have hh := congrArg (List.map Int.toNat) hgap'.symm
      simpa [List.map_map,List.map_append,Function.comp_def] using hh
    refine ⟨dValues m x,a,c,by simpa [hb] using hadd,?_,?_⟩
    · refine ⟨?_,?_,?_,hgapNat⟩
      · simpa [dValues] using ha
      · simpa [dValues] using hc
      · rw [hw]; exact hpair
    · rw [hw,←hb]
      exact hwperm.symm

def allDescriptions (m : ℕ) : Finset (ℕ×ℕ) :=
  ((raw m).permutations.toFinset).biUnion (fun s=>cellDescription (orderCell m s) (Fin.last m))

theorem allDescriptions_iff (m b : ℕ) (hm : 1 ≤ m) :
    b∈baseSet m ↔ ∃ z∈allDescriptions m,b∈progression z.1 z.2 := by
  rw [fixed_iff_borrow,matching_iff_cells m b hm]
  unfold allDescriptions
  simp only [Finset.mem_biUnion,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨s,hs,x,hx,hb⟩
    obtain ⟨z,hz,hprog⟩ := (cellDescription_iff (orderCell m s) (Fin.last m) b).mp ⟨x,hx,hb⟩
    exact ⟨z,⟨s,hs,hz⟩,hprog⟩
  · rintro ⟨z,⟨s,hs,hz⟩,hprog⟩
    obtain ⟨x,hx,hb⟩ := (cellDescription_iff (orderCell m s) (Fin.last m) b).mpr ⟨z,hz,hprog⟩
    exact ⟨s,hs,x,hx,hb⟩

end Kaprekar
#print axioms Kaprekar.allDescriptions_iff

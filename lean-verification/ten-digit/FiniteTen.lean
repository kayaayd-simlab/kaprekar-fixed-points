import FiniteBases
import TenAll
namespace Kaprekar
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def computeGapT (m t b : ℕ) (d : List ℕ) : List ℕ :=
  let s := sortDesc (borrowT b t d)
  List.zipWith Nat.sub (s.take (m+t)) (s.drop (m+t)).reverse

theorem gapMatchT_iff (m t b : ℕ) (d : List ℕ) (hd : admissible b m d) :
    computeGapT m t b d=d++List.replicate t 0 ↔ ∃ a c,sortedHalvesT d t a c ∧ (borrowT b t d).Perm (a++c.reverse) := by
  let s := sortDesc (borrowT b t d)
  have hp := sortDesc_perm (borrowT b t d)
  have hs := sortDesc_sorted (borrowT b t d)
  have hlen : s.length=2*(m+t) := by rw [show s.length=(borrowT b t d).length from hp.length_eq,borrowT_length,hd.2.2.1]
  constructor
  · intro h
    let a := s.take (m+t)
    let c := (s.drop (m+t)).reverse
    have hcat : a++c.reverse=s := by simp [a,c,List.take_append_drop]
    refine ⟨a,c,⟨?_,?_,?_,h⟩,?_⟩
    · simp [a,hlen,hd.2.2.1]; omega
    · simp [c,hlen,hd.2.2.1]; omega
    · rwa [hcat]
    · rw [hcat]; exact hp.symm
  · rintro ⟨a,c,ha,hperm⟩
    have he := List.Perm.eq_of_sorted (le := fun (a b : ℕ)=>a≥b)
      (fun a b _ _ h₁ h₂=>le_antisymm h₂ h₁) hs ha.2.2.1 (hp.trans hperm)
    have hla : a.length=m+t := by rw [ha.1,hd.2.2.1]
    have htake : (a++c.reverse).take (m+t)=a := by rw [←hla]; simp
    have hdrop : (a++c.reverse).drop (m+t)=c.reverse := by rw [←hla]; simp
    unfold computeGapT
    change List.zipWith Nat.sub (s.take (m+t)) (s.drop (m+t)).reverse=_
    change s=a++c.reverse at he
    rw [he,htake,hdrop,List.reverse_reverse]
    exact ha.2.2.2

def baseBoolT (m t b : ℕ) : Bool :=
  if 2≤b then (gapLists m (b-1)).any fun d=>decide (computeGapT m t b d=d++List.replicate t 0) else false

theorem baseBoolT_iff (m t b : ℕ) (hm : 1 ≤ m) : baseBoolT m t b=true ↔ matchingT b m t := by
  unfold baseBoolT
  by_cases hb : 2≤b
  · rw [if_pos hb,List.any_eq_true]
    constructor
    · rintro ⟨d,hd,h⟩
      obtain ⟨hlen,hall,hpair⟩ := (gapLists_iff _ _ _).mp hd
      have hA : admissible b m d :=
        ⟨hb,hm,hlen,fun z hz=>by have := (hall z hz).2; omega,
         fun z hz=>(hall z hz).1,hpair⟩
      obtain ⟨a,c,hS,hp⟩ := (gapMatchT_iff m t b d hA).mp (of_decide_eq_true h)
      exact ⟨d,a,c,hA,hS,hp⟩
    · rintro ⟨d,a,c,hA,hS,hp⟩
      refine ⟨d,(gapLists_iff _ _ _).mpr ⟨hA.2.2.1,?_,hA.2.2.2.2.2⟩,?_⟩
      · intro z hz
        exact ⟨hA.2.2.2.2.1 z hz,by have := hA.2.2.2.1 z hz; omega⟩
      · exact decide_eq_true ((gapMatchT_iff m t b d hA).mpr ⟨a,c,hS,hp⟩)
  · rw [if_neg hb]
    constructor
    · intro h; contradiction
    · rintro ⟨d,a,c,hA,_,_⟩
      exact False.elim (hb hA.1)


theorem five_no : ¬ 5∈baseTen := by
  intro h
  obtain ⟨m,hm,hm5,h⟩ := (baseTen_iff 5).mp h
  have hh := (baseBoolT_iff m (5-m) 5 hm).mpr h
  interval_cases m
  · have he : baseBoolT 1 4 5=false := by rfl
    change baseBoolT 1 4 5=true at hh
    rw [he] at hh
    contradiction
  · have he : baseBoolT 2 3 5=false := by rfl
    change baseBoolT 2 3 5=true at hh
    rw [he] at hh
    contradiction
  · have he : baseBoolT 3 2 5=false := by rfl
    change baseBoolT 3 2 5=true at hh
    rw [he] at hh
    contradiction
  · have he : baseBoolT 4 1 5=false := by rfl
    change baseBoolT 4 1 5=true at hh
    rw [he] at hh
    contradiction
  · have he : baseBoolT 5 0 5=false := by rfl
    change baseBoolT 5 0 5=true at hh
    rw [he] at hh
    contradiction


end Kaprekar
#print axioms Kaprekar.five_no

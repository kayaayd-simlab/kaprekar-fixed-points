import CompactCells
namespace Kaprekar

def gapLists : ℕ→ℕ→List (List ℕ)
  | 0,_ => [[]]
  | m+1,B => (List.range B).flatMap fun i=>(gapLists m (i+1)).map ((i+1)::·)

theorem gapLists_iff (m B : ℕ) (d : List ℕ) :
    d∈gapLists m B ↔ d.length=m ∧ (∀ a∈d,0<a ∧ a≤B) ∧ d.Pairwise (· ≥ ·) := by
  induction m generalizing B d with
  | zero => cases d <;> simp [gapLists]
  | succ m ih =>
    cases d with
    | nil => simp [gapLists]
    | cons a r =>
      constructor
      · intro h
        rw [gapLists,List.mem_flatMap] at h
        obtain ⟨i,hi,h⟩ := h
        obtain ⟨l,hl,hEq⟩ := List.mem_map.mp h
        simp only [List.cons.injEq] at hEq
        obtain ⟨rfl,rfl⟩ := hEq
        obtain ⟨hlen,hall,hpair⟩ := (ih _ _).mp hl
        have hI := List.mem_range.mp hi
        refine ⟨by simp [hlen],?_,List.pairwise_cons.mpr ⟨fun z hz=>(hall z hz).2,hpair⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · omega
        · have hh := hall z hz
          exact ⟨hh.1,by omega⟩
      · rintro ⟨hlen,hall,hpair⟩
        have ha := hall a (by simp)
        have hlen' : r.length=m := by simpa using hlen
        obtain ⟨hupper,hpair'⟩ := List.pairwise_cons.mp hpair
        have hr : r∈gapLists m a := (ih _ _).mpr ⟨hlen',fun z hz=>⟨(hall z (by simp [hz])).1,hupper z hz⟩,hpair'⟩
        rw [gapLists,List.mem_flatMap]
        refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
        apply List.mem_map.mpr
        exact ⟨r,by rwa [Nat.sub_add_cancel ha.1],by rw [Nat.sub_add_cancel ha.1]⟩

def insertDesc (a : ℕ) : List ℕ→List ℕ
  | [] => [a]
  | b::r => if a≥b then a::b::r else b::insertDesc a r

theorem insertDesc_perm (a : ℕ) (s : List ℕ) : (insertDesc a s).Perm (a::s) := by
  induction s with
  | nil => simp [insertDesc]
  | cons b r ih =>
    rw [insertDesc]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b r)

theorem insertDesc_sorted (a : ℕ) (s : List ℕ) (h : s.Pairwise (· ≥ ·)) :
    (insertDesc a s).Pairwise (· ≥ ·) := by
  induction s with
  | nil => simp [insertDesc]
  | cons b r ih =>
    rw [insertDesc]
    obtain ⟨hb,hr⟩ := List.pairwise_cons.mp h
    split <;> rename_i hab
    · apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact hab
      · exact (hb c hc).trans hab
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih hr⟩
      intro c hc
      have hh := (insertDesc_perm a r).subset hc
      rcases List.mem_cons.mp hh with rfl|hh
      · omega
      · exact hb c hh

def sortDesc : List ℕ→List ℕ
  | [] => []
  | a::r => insertDesc a (sortDesc r)

theorem sortDesc_perm (s : List ℕ) : (sortDesc s).Perm s := by
  induction s with
  | nil => simp [sortDesc]
  | cons a r ih => exact (insertDesc_perm a _).trans (ih.cons a)

theorem sortDesc_sorted (s : List ℕ) : (sortDesc s).Pairwise (· ≥ ·) := by
  induction s with
  | nil => simp [sortDesc]
  | cons a r ih => exact insertDesc_sorted a _ ih

def computeGap (m b : ℕ) (d : List ℕ) : List ℕ :=
  let s := sortDesc (borrow b d)
  List.zipWith Nat.sub (s.take (m+1)) (s.drop (m+1)).reverse

theorem gapMatch_iff (m b : ℕ) (d : List ℕ) (hd : admissible b m d) :
    computeGap m b d=d++[0] ↔ ∃ a c,sortedHalves d a c ∧ (borrow b d).Perm (a++c.reverse) := by
  let s := sortDesc (borrow b d)
  have hp := sortDesc_perm (borrow b d)
  have hs := sortDesc_sorted (borrow b d)
  have hlen : s.length=2*m+2 := by rw [show s.length=(borrow b d).length from hp.length_eq,borrow_length,hd.2.2.1]
  constructor
  · intro h
    let a := s.take (m+1)
    let c := (s.drop (m+1)).reverse
    have hcat : a++c.reverse=s := by simp [a,c,List.take_append_drop]
    refine ⟨a,c,⟨?_,?_,?_,h⟩,?_⟩
    · simp [a,hlen,hd.2.2.1]; omega
    · simp [c,hlen,hd.2.2.1]; omega
    · rwa [hcat]
    · rw [hcat]; exact hp.symm
  · rintro ⟨a,c,ha,hperm⟩
    have he := List.Perm.eq_of_sorted (le := fun (a b : ℕ)=>a≥b)
      (fun a b _ _ h₁ h₂=>le_antisymm h₂ h₁) hs ha.2.2.1 (hp.trans hperm)
    have hla : a.length=m+1 := by rw [ha.1,hd.2.2.1]
    have htake : (a++c.reverse).take (m+1)=a := by rw [←hla]; simp
    have hdrop : (a++c.reverse).drop (m+1)=c.reverse := by rw [←hla]; simp
    unfold computeGap
    change List.zipWith Nat.sub (s.take (m+1)) (s.drop (m+1)).reverse=_
    change s=a++c.reverse at he
    rw [he,htake,hdrop,List.reverse_reverse]
    exact ha.2.2.2

def baseBool (m b : ℕ) : Bool :=
  if 2≤b then (gapLists m (b-1)).any fun d=>decide (computeGap m b d=d++[0]) else false

theorem baseBool_iff (m b : ℕ) (hm : 1 ≤ m) : baseBool m b=true ↔ b∈baseSet m := by
  rw [fixed_iff_borrow]
  unfold baseBool
  by_cases hb : 2≤b
  · rw [if_pos hb,List.any_eq_true]
    constructor
    · rintro ⟨d,hd,h⟩
      obtain ⟨hlen,hall,hpair⟩ := (gapLists_iff _ _ _).mp hd
      have hA : admissible b m d :=
        ⟨hb,hm,hlen,fun z hz=>by have := (hall z hz).2; omega,
         fun z hz=>(hall z hz).1,hpair⟩
      obtain ⟨a,c,hS,hp⟩ := (gapMatch_iff m b d hA).mp (of_decide_eq_true h)
      exact ⟨d,a,c,hA,hS,hp⟩
    · rintro ⟨d,a,c,hA,hS,hp⟩
      refine ⟨d,(gapLists_iff _ _ _).mpr ⟨hA.2.2.1,?_,hA.2.2.2.2.2⟩,?_⟩
      · intro z hz
        exact ⟨hA.2.2.2.2.1 z hz,by have := hA.2.2.2.1 z hz; omega⟩
      · exact decide_eq_true ((gapMatch_iff m b d hA).mpr ⟨a,c,hS,hp⟩)
  · rw [if_neg hb]
    constructor
    · intro h; contradiction
    · rintro ⟨d,a,c,hA,_,_⟩
      exact False.elim (hb hA.1)

end Kaprekar
#print axioms Kaprekar.baseBool_iff

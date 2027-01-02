import Borrow
namespace Kaprekar

def admissible (b m : ℕ) (d : List ℕ) : Prop :=
  2≤b ∧ 1 ≤ m ∧ d.length=m ∧ legal b d ∧ (∀ a∈d,0<a) ∧ d.Pairwise (· ≥ ·)

def sortedHalves (d a c : List ℕ) : Prop :=
  a.length=d.length+1 ∧ c.length=d.length+1 ∧
  (a++c.reverse).Pairwise (· ≥ ·) ∧
  List.zipWith Nat.sub a c=d++[0]

def fixedPoint (b m : ℕ) (digits : List ℕ) : Prop :=
  legal b digits ∧ ∃ d a c,
    admissible b m d ∧ sortedHalves d a c ∧
    digits.Perm (a++c.reverse) ∧
    value b digits=value b (a++c.reverse).reverse-value b (a++c.reverse)

def baseSet (m : ℕ) : Set ℕ := {b | ∃ digits,fixedPoint b m digits}

def matchingBorrow (b m : ℕ) : Prop := ∃ d a c,
  admissible b m d ∧ sortedHalves d a c ∧ (borrow b d).Perm (a++c.reverse)

theorem forall₂_of_cross (a c : List ℕ) (h : a.length=c.length)
    (hc : ∀ x∈a,∀ y∈c,y≤x) : List.Forall₂ (· ≥ ·) a c := by
  induction a generalizing c with
  | nil => cases c <;> simp_all
  | cons x a ih =>
    cases c with
    | nil => simp at h
    | cons y c =>
      constructor
      · exact hc x (by simp) y (by simp)
      · exact ih c (by simpa using h) (fun u hu v hv=>hc u (by simp [hu]) v (by simp [hv]))

theorem sorted_difference (b : ℕ) (d a c : List ℕ) (hs : sortedHalves d a c) :
    value b (a++c.reverse).reverse-value b (a++c.reverse)=
    (b:ℤ)^(d.length+2)*value b d.reverse-value b d := by
  obtain ⟨ha,hc,hs,hzip⟩ := hs
  have hlen : a.length=c.length := ha.trans hc.symm
  have hge : List.Forall₂ (· ≥ ·) a c := by
    apply forall₂_of_cross a c hlen
    intro x hx y hy
    exact (List.pairwise_append.mp hs).2.2 x hx y (by simpa using hy)
  have he := value_zip_sub b a c hlen hge
  have heR := value_zip_sub b a.reverse c.reverse (by simpa using hlen) (List.rel_reverse hge)
  rw [hzip,value_append] at he
  rw [←List.reverse_zipWith hlen,hzip,List.reverse_append] at heR
  simp [value] at he heR
  rw [List.reverse_append,List.reverse_reverse,value_append,value_append,ha,hc]
  have hh := congrArg (fun z : ℤ=>(b:ℤ)^(d.length+1)*z) heR
  simp only [show d.length+2=(d.length+1)+1 by omega,pow_succ] at hh ⊢
  nlinarith only [hh,he]

theorem fixed_iff_borrow (b m : ℕ) : b∈baseSet m ↔ matchingBorrow b m := by
  constructor
  · rintro ⟨digits,hdig,d,a,c,⟨hb,hm,hl,hd,hpos,hpair⟩,hS,hPerm,hVal⟩
    have hne : d≠[] := by intro hh; subst d; simp at hl; omega
    have hbor := borrow_value b hb d hne hd hpos
    have hdiff := sorted_difference b d a c hS
    rw [hdiff,←hbor] at hVal
    have hlen : digits.length=(borrow b d).length := by
      rw [hPerm.length_eq,List.length_append,List.length_reverse,hS.1,hS.2.1,borrow_length]; omega
    have he := value_unique b hb digits (borrow b d) hdig (borrow_legal b hb d hd hpos) hlen hVal
    exact ⟨d,a,c,⟨hb,hm,hl,hd,hpos,hpair⟩,hS,he ▸ hPerm⟩
  · rintro ⟨d,a,c,hA,hS,hPerm⟩
    obtain ⟨hb,hm,hl,hd,hpos,hpair⟩ := hA
    refine ⟨borrow b d,borrow_legal b hb d hd hpos,d,a,c,⟨hb,hm,hl,hd,hpos,hpair⟩,hS,hPerm,?_⟩
    have hne : d≠[] := by intro hh; subst d; simp at hl; omega
    rw [borrow_value b hb d hne hd hpos,sorted_difference b d a c hS]

end Kaprekar
#print axioms Kaprekar.fixed_iff_borrow

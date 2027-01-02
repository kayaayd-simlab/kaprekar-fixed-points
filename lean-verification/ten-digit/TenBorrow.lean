import Fixed
namespace Kaprekar

def borrowT (b t : ℕ) (d : List ℕ) : List ℕ :=
  low b d++List.replicate (2*t) (b-1)++decHead d.reverse

theorem replicateB_value (b k : ℕ) (hb : 2≤b) :
    value b (List.replicate k (b-1))=(b:ℤ)^k-1 := by
  induction k with
  | zero => norm_num [value]
  | succ k ih =>
    rw [List.replicate_succ,value,ih,pow_succ,Int.ofNat_sub (by omega : 1≤b)]
    ring

theorem replicate0_value (b k : ℕ) : value b (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,value,ih]; simp

theorem borrowT_length (b t : ℕ) (d : List ℕ) :
    (borrowT b t d).length=2*(d.length+t) := by
  simp [borrowT,low_length,dec_length]; omega

theorem borrowT_legal (b t : ℕ) (hb : 2≤b) (d : List ℕ) (hd : legal b d) (hp : ∀ a∈d,0<a) :
    legal b (borrowT b t d) := by
  intro x hx
  simp only [borrowT,List.mem_append,List.mem_replicate] at hx
  rcases hx with (hx|hx)|hx
  · exact low_legal b hb d hd hp x hx
  · omega
  · apply dec_legal b d.reverse (by simpa [legal] using hd) x hx

theorem borrowT_value (b t : ℕ) (hb : 2≤b) (d : List ℕ) (hne : d≠[]) (hd : legal b d)
    (hpos : ∀ a∈d,0<a) :
    value b (borrowT b t d)=(b:ℤ)^(d.length+2*t)*value b d.reverse-value b d := by
  have hn : d.reverse≠[] := by simpa using hne
  have hp : ∀ a∈d.reverse,0<a := by simpa using hpos
  unfold borrowT
  rw [value_append,value_append,List.length_append,low_length,List.length_replicate]
  rw [low_value b hb d hne hd,replicateB_value b (2*t) hb,dec_value b d.reverse hn hp]
  rw [pow_add]
  ring

def sortedHalvesT (d : List ℕ) (t : ℕ) (a c : List ℕ) : Prop :=
  a.length=d.length+t ∧ c.length=d.length+t ∧
  (a++c.reverse).Pairwise (· ≥ ·) ∧ List.zipWith Nat.sub a c=d++List.replicate t 0

def matchingT (b m t : ℕ) : Prop := ∃ d a c,
  admissible b m d ∧ sortedHalvesT d t a c ∧ (borrowT b t d).Perm (a++c.reverse)

def baseT (m t : ℕ) : Set ℕ := {b | matchingT b m t}

theorem sorted_differenceT (b t : ℕ) (d a c : List ℕ) (hs : sortedHalvesT d t a c) :
    value b (a++c.reverse).reverse-value b (a++c.reverse)=
    (b:ℤ)^(d.length+2*t)*value b d.reverse-value b d := by
  obtain ⟨ha,hc,hs,hzip⟩ := hs
  have hlen : a.length=c.length := ha.trans hc.symm
  have hge : List.Forall₂ (· ≥ ·) a c := by
    apply forall₂_of_cross a c hlen
    intro x hx y hy
    exact (List.pairwise_append.mp hs).2.2 x hx y (by simpa using hy)
  have he := value_zip_sub b a c hlen hge
  have heR := value_zip_sub b a.reverse c.reverse (by simpa using hlen) (List.rel_reverse hge)
  rw [hzip,value_append,replicate0_value,mul_zero,add_zero] at he
  rw [←List.reverse_zipWith hlen,hzip,List.reverse_append,List.reverse_replicate,value_append,
    replicate0_value,List.length_replicate,zero_add] at heR
  rw [List.reverse_append,List.reverse_reverse,value_append,value_append,ha,hc]
  have hh := congrArg (fun z : ℤ=>(b:ℤ)^(d.length+t)*z) heR
  rw [show d.length+2*t=(d.length+t)+t by omega]
  simp only [pow_add] at hh ⊢
  nlinarith only [hh,he]

theorem matchingT_iff_digits (b m t : ℕ) :
    matchingT b m t ↔ ∃ digits d a c,
      legal b digits ∧ admissible b m d ∧ sortedHalvesT d t a c ∧
      digits.Perm (a++c.reverse) ∧
      value b digits=value b (a++c.reverse).reverse-value b (a++c.reverse) := by
  constructor
  · rintro ⟨d,a,c,hA,hS,hPerm⟩
    obtain ⟨hb,hm,hl,hd,hpos,hpair⟩ := hA
    have hne : d≠[] := by intro hh; subst d; simp at hl; omega
    refine ⟨borrowT b t d,d,a,c,borrowT_legal b t hb d hd hpos,⟨hb,hm,hl,hd,hpos,hpair⟩,hS,hPerm,?_⟩
    rw [borrowT_value b t hb d hne hd hpos,sorted_differenceT b t d a c hS]
  · rintro ⟨digits,d,a,c,hdig,⟨hb,hm,hl,hd,hpos,hpair⟩,hS,hPerm,hVal⟩
    have hne : d≠[] := by intro hh; subst d; simp at hl; omega
    have hlen : digits.length=(borrowT b t d).length := by
      rw [hPerm.length_eq,List.length_append,List.length_reverse,hS.1,hS.2.1,borrowT_length]; omega
    have hbor := borrowT_value b t hb d hne hd hpos
    rw [sorted_differenceT b t d a c hS,←hbor] at hVal
    have he := value_unique b hb digits (borrowT b t d) hdig (borrowT_legal b t hb d hd hpos) hlen hVal
    exact ⟨d,a,c,⟨hb,hm,hl,hd,hpos,hpair⟩,hS,he ▸ hPerm⟩

end Kaprekar
#print axioms Kaprekar.matchingT_iff_digits

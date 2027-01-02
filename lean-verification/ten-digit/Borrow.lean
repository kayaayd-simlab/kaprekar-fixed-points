import Mathlib
namespace Kaprekar

def value (b : ℕ) : List ℕ→ℤ
  | [] => 0
  | a::l => (a:ℤ)+(b:ℤ)*value b l

def legal (b : ℕ) (l : List ℕ) : Prop := ∀ d∈l,d<b

theorem value_append (b : ℕ) (l r : List ℕ) :
    value b (l++r)=value b l+(b:ℤ)^l.length*value b r := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp [value,ih,pow_succ]; ring

theorem value_cons_zero (b : ℕ) (l : List ℕ) : value b (0::l)=(b:ℤ)*value b l := by simp [value]

theorem value_zip_sub (b : ℕ) (a c : List ℕ)
    (hlen : a.length=c.length) (h : List.Forall₂ (· ≥ ·) a c) :
    value b (List.zipWith Nat.sub a c)=value b a-value b c := by
  induction h with
  | nil => rfl
  | @cons x y a c hy h' ih =>
    simp only [List.zipWith_cons_cons,value,Int.ofNat_sub hy] 
    have hh := hlen
    simp at hh
    rw [ih hh]
    change ((x-y:ℕ):ℤ)+(b:ℤ)*(value b a-value b c)=(x:ℤ)+(b:ℤ)*value b a-((y:ℤ)+(b:ℤ)*value b c)
    rw [Int.ofNat_sub hy]; ring

theorem value_complement (b : ℕ) (hb : 2≤b) (l : List ℕ) (hl : legal b l) :
    value b (l.map (fun d=>b-1-d))=(b:ℤ)^l.length-1-value b l := by
  induction l with
  | nil => norm_num [value]
  | cons d l ih =>
    have hd := hl d (by simp)
    have hl' : legal b l := fun x hx=>hl x (by simp [hx])
    have hd1 : d≤b-1 := by omega
    have hB : 1≤b := by omega
    simp only [List.map_cons,value,List.length_cons,pow_succ,Int.ofNat_sub hd1,Int.ofNat_sub hB]
    rw [ih hl']; ring

def low (b : ℕ) : List ℕ→List ℕ
  | [] => []
  | d::l => (b-d)::l.map (fun a=>b-1-a)

def decHead : List ℕ→List ℕ
  | [] => []
  | d::l => (d-1)::l

def borrow (b : ℕ) (d : List ℕ) : List ℕ := low b d++[b-1,b-1]++decHead d.reverse

theorem low_length (b : ℕ) (d : List ℕ) : (low b d).length=d.length := by cases d <;> simp [low]

theorem dec_length (d : List ℕ) : (decHead d).length=d.length := by cases d <;> simp [decHead]

theorem borrow_length (b : ℕ) (d : List ℕ) : (borrow b d).length=2*d.length+2 := by
  simp [borrow,low_length,dec_length]; omega

theorem low_value (b : ℕ) (hb : 2≤b) (d : List ℕ) (hne : d≠[]) (hd : legal b d) :
    value b (low b d)=(b:ℤ)^d.length-value b d := by
  cases d with
  | nil => contradiction
  | cons a l =>
    have ha := hd a (by simp)
    have hl : legal b l := fun x hx=>hd x (by simp [hx])
    simp only [low,value,List.length_cons,pow_succ,Int.ofNat_sub ha.le]
    rw [value_complement b hb l hl]
    ring

theorem dec_value (b : ℕ) (d : List ℕ) (hne : d≠[]) (hpos : ∀ a∈d,0<a) :
    value b (decHead d)=value b d-1 := by
  cases d with
  | nil => contradiction
  | cons a l =>
    have ha : 1≤a := hpos a (by simp)
    simp [decHead,value,Int.ofNat_sub ha]
    ring

theorem borrow_value (b : ℕ) (hb : 2≤b) (d : List ℕ) (hne : d≠[]) (hd : legal b d)
    (hpos : ∀ a∈d,0<a) :
    value b (borrow b d)=(b:ℤ)^(d.length+2)*value b d.reverse-value b d := by
  have hn : d.reverse≠[] := by simpa using hne
  have hp : ∀ a∈d.reverse,0<a := by simpa using hpos
  have hB : 1≤b := by omega
  unfold borrow
  rw [value_append,value_append,low_length,List.length_append,low_length]
  norm_num [value,Int.ofNat_sub hB]
  rw [low_value b hb d hne hd,dec_value b d.reverse hn hp]
  rw [pow_add]
  norm_num
  ring

theorem low_legal (b : ℕ) (hb : 2≤b) (d : List ℕ) (hd : legal b d) (hp : ∀ a∈d,0<a) :
    legal b (low b d) := by
  cases d with
  | nil => simp [legal,low]
  | cons a l =>
    intro x hx
    simp [low] at hx
    rcases hx with rfl|⟨v,hv,rfl⟩
    · have h := hp a (by simp)
      omega
    · omega

theorem dec_legal (b : ℕ) (d : List ℕ) (hd : legal b d) : legal b (decHead d) := by
  cases d with
  | nil => simp [legal,decHead]
  | cons a l =>
    intro x hx
    simp [decHead] at hx
    rcases hx with rfl|hx
    · have h := hd a (by simp); omega
    · exact hd x (by simp [hx])

theorem borrow_legal (b : ℕ) (hb : 2≤b) (d : List ℕ) (hd : legal b d) (hp : ∀ a∈d,0<a) :
    legal b (borrow b d) := by
  intro x hx
  simp only [borrow,List.mem_append,List.mem_cons,List.mem_nil_iff,false_or] at hx
  rcases hx with (hx|hx)|hx
  · exact low_legal b hb d hd hp x hx
  · simp at hx; omega
  · apply dec_legal b d.reverse (by simpa [legal] using hd) x hx

-- Positional uniqueness including leading zeroes, i.e. fixed list length.
theorem value_unique (b : ℕ) (hb : 2≤b) (a c : List ℕ) (ha : legal b a) (hc : legal b c)
    (hlen : a.length=c.length) (he : value b a=value b c) : a=c := by
  induction a generalizing c with
  | nil => cases c <;> simp_all
  | cons x a ih =>
    cases c with
    | nil => simp at hlen
    | cons y c =>
      have hx := ha x (by simp)
      have hy := hc y (by simp)
      have hB : (0:ℤ)<b := by exact_mod_cast (show 0<b by omega)
      have hmod := congrArg (fun z : ℤ=>z%(b:ℤ)) he
      simp only [value,Int.add_mul_emod_self_left] at hmod
      have hxe : (x:ℤ)%(b:ℤ)=x := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx)
      have hye : (y:ℤ)%(b:ℤ)=y := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy)
      rw [hxe,hye] at hmod
      have hxy : x=y := by exact_mod_cast hmod
      subst y
      have hh : value b a=value b c := by simp only [value] at he; exact mul_left_cancel₀ hB.ne' (add_left_cancel he)
      congr
      exact ih c (fun d hd=>ha d (by simp [hd])) (fun d hd=>hc d (by simp [hd])) (by simpa using hlen) hh

end Kaprekar
#print axioms Kaprekar.borrow_value
#print axioms Kaprekar.value_unique

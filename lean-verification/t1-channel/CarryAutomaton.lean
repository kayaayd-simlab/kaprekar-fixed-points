import IntegerProjection
open scoped BigOperators
namespace KaprekarProjection

def bits {d : ℕ} (x : Fin d→ℕ) : Fin d→ℕ := fun i=>x i%2
def half {d : ℕ} (x : Fin d→ℕ) : Fin d→ℕ := fun i=>x i/2
def bitLegal {d : ℕ} (e : Fin d→ℕ) : Prop := ∀ i,e i≤1

theorem bits_legal {d : ℕ} (x : Fin d→ℕ) : bitLegal (bits x) := by
  intro i
  have hh := Nat.mod_lt (x i) (by decide : 0<2)
  unfold bits; omega

theorem row_split {d : ℕ} (a : Fin d→ℤ) (x : Fin d→ℕ) :
    rowForm a x=rowForm a (bits x)+2*rowForm a (half x) := by
  unfold rowForm
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Nat.mod_add_div (x i) 2
  have hh := congrArg (fun n : ℕ=>(n:ℤ)) he
  simp only [Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat] at hh
  unfold bits half
  nlinarith only [congrArg (fun z : ℤ=>a i*z) hh]

theorem bit_row_bound {d : ℕ} (a : Fin d→ℤ) (e : Fin d→ℕ) (he : bitLegal e) :
    |rowForm a e|≤∑ i,|a i| := by
  unfold rowForm
  calc
    _ ≤ ∑ i,|a i*(e i:ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(e i:ℤ))]
      have h : (e i:ℤ)≤1 := by exact_mod_cast he i
      simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (a i))

def bound {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (r : Fin m) :=
  |c r|+∑ i,|A r i|

def bounded {d m : ℕ} (A : Fin m→Fin d→ℤ) (c s : Fin m→ℤ) : Prop :=
  ∀ r, |s r|≤bound A c r

def step {d m : ℕ} (A : Fin m→Fin d→ℤ) (s t : Fin m→ℤ) : Prop :=
  ∃ e : Fin d→ℕ,bitLegal e ∧ ∀ r,s r=rowForm (A r) e+2*t r

theorem bound_start {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) :
    bounded A c c := by
  intro r; unfold bound
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>abs_nonneg _)

theorem bound_step {d m : ℕ} (A : Fin m→Fin d→ℤ) (c s t : Fin m→ℤ)
    (hs : bounded A c s) (h : step A s t) : bounded A c t := by
  obtain ⟨e,he,hEq⟩ := h
  intro r
  have h1 := bit_row_bound (A r) e he
  have hs' := hs r
  have h2 : 2*|t r|≤|s r|+|rowForm (A r) e| := by
    have hh : 2*t r=s r-rowForm (A r) e := by linarith [hEq r]
    have h' := abs_sub (s r) (rowForm (A r) e)
    rw [←hh,abs_mul,show |(2:ℤ)|=2 by norm_num] at h'
    exact h'
  unfold bound at hs' ⊢
  have h3 := abs_nonneg (c r)
  linarith

def rows {d m : ℕ} (A : Fin m→Fin d→ℤ) (x : Fin d→ℕ) : Fin m→ℤ := fun r=>rowForm (A r) x

theorem halve_step {d m : ℕ} (A : Fin m→Fin d→ℤ) (x : Fin d→ℕ) :
    step A (rows A x) (rows A (half x)) :=
  ⟨bits x,bits_legal x,fun r=>row_split (A r) x⟩

-- A bounded number of LSB-to-MSB transitions means a solution with that many bits.
inductive Run {d m : ℕ} (A : Fin m→Fin d→ℤ) : ℕ→(Fin m→ℤ)→Prop
  | stop : Run A 0 0
  | next {n s t} : step A s t → Run A n t → Run A (n+1) s

theorem run_sound {d m : ℕ} (A : Fin m→Fin d→ℤ) (n : ℕ) (s : Fin m→ℤ) (h : Run A n s) :
    ∃ x : Fin d→ℕ, solution A s x ∧ ∀ i,x i<2^n := by
  induction h with
  | stop =>
    refine ⟨0,?_,?_⟩
    · intro r; simp [rowForm]
    · intro i; simp
  | @next n s t hs ht ih =>
    obtain ⟨e,he,heq⟩ := hs
    obtain ⟨v,hv,hbound⟩ := ih
    let x := fun i=>e i+2*v i
    refine ⟨x,?_,?_⟩
    · intro r
      change rowForm (A r) x=s r
      rw [heq r,←hv r]
      unfold rowForm x
      simp only [Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat,mul_add,Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    · intro i
      have hh := he i
      have h' := hbound i
      rw [pow_succ]
      change e i+2*v i<2^n*2
      omega

theorem run_complete_bounded {d m : ℕ} (A : Fin m→Fin d→ℤ) (n : ℕ)
    (x : Fin d→ℕ) (hx : ∀ i,x i<2^n) : Run A n (rows A x) := by
  induction n generalizing x with
  | zero =>
    have h : x=0 := by
      funext i
      have hh := hx i
      simp at hh
      exact hh
    subst x
    have he : rows A 0=0 := by funext r; simp [rows,rowForm]
    rw [he]
    exact .stop
  | succ n ih =>
    apply Run.next (halve_step A x)
    apply ih
    intro i
    have hh := hx i
    rw [pow_succ] at hh
    unfold half
    omega

theorem has_run_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) :
    (∃ x,solution A c x) ↔ ∃ n,Run A n c := by
  constructor
  · rintro ⟨x,hx⟩
    let n := 1+∑ i,x i
    have hh : ∀ i,x i<2^n := by
      intro i
      have h1 : x i≤∑ j,x j := Finset.single_le_sum (fun j hj=>Nat.zero_le _) (Finset.mem_univ _)
      have h2 : n<2^n := Nat.lt_two_pow_self
      dsimp [n] at h2
      exact lt_of_le_of_lt (by omega) h2
    have he : rows A x=c := by funext r; exact hx r
    exact ⟨n,he ▸ run_complete_bounded A n x hh⟩
  · rintro ⟨n,hn⟩
    obtain ⟨x,hx,_⟩ := run_sound A n c hn
    exact ⟨x,hx⟩

end KaprekarProjection
#print axioms KaprekarProjection.has_run_iff
#print axioms KaprekarProjection.bound_step

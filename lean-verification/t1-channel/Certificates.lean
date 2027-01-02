import CompactCells
namespace KaprekarProjection
open scoped BigOperators

def add {d : ℕ} (a b : Expr d) : Expr d := ⟨a.coeff+b.coeff,a.const+b.const⟩
def scale {d : ℕ} (z : ℤ) (e : Expr d) : Expr d := ⟨fun i=>z*e.coeff i,z*e.const⟩

theorem eval_add {d : ℕ} (a b : Expr d) (x : Fin d→ℕ) :
    eval (add a b) x=eval a x+eval b x := by
  simp [eval,add,rowForm,Pi.add_apply,add_mul,Finset.sum_add_distrib]; ring

theorem eval_scale {d : ℕ} (z : ℤ) (e : Expr d) (x : Fin d→ℕ) :
    eval (scale z e) x=z*eval e x := by
  simp [eval,scale,rowForm,mul_assoc,Finset.mul_sum,mul_add]

def sumExpr {d : ℕ} (l : List (Expr d)) : Expr d := l.foldr add (lit d 0)
theorem eval_sumExpr {d : ℕ} (l : List (Expr d)) (x : Fin d→ℕ) :
    eval (sumExpr l) x=(l.map (fun e=>eval e x)).sum := by
  induction l with
  | nil => simp [sumExpr,eval_lit]
  | cons a r ih => simp only [sumExpr,List.foldr_cons,eval_add,List.map_cons,List.sum_cons]; rw [←ih]; rfl

structure LinCert where
  eq : List (Nat×ℤ)
  ge : List (Nat×ℕ)
deriving Repr, DecidableEq

def eqExpr {d : ℕ} (C : Cell d) (l : List (Nat×ℤ)) : Expr d :=
  sumExpr (l.map fun (i,z)=>scale z (C.eqs.getD i (lit d 0)))

def geExpr {d : ℕ} (C : Cell d) (l : List (Nat×ℕ)) : Expr d :=
  sumExpr (l.map fun (i,z)=>scale (z:ℤ) (C.ge.getD i (lit d 0)))

def derive {d : ℕ} (C : Cell d) (c : LinCert) : Expr d :=
  add (eqExpr C c.eq) (geExpr C c.ge)

theorem eq_getD {d : ℕ} (C : Cell d) (x : Fin d→ℕ) (h : cellSat C x) (i : ℕ) :
    eval (C.eqs.getD i (lit d 0)) x=0 := by
  by_cases hi : i<C.eqs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.1 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact eval_lit _ _ _

theorem ge_getD {d : ℕ} (C : Cell d) (x : Fin d→ℕ) (h : cellSat C x) (i : ℕ) :
    0≤eval (C.ge.getD i (lit d 0)) x := by
  by_cases hi : i<C.ge.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega),eval_lit]

theorem eq_sound {d : ℕ} (C : Cell d) (x : Fin d→ℕ) (h : cellSat C x) (l : List (Nat×ℤ)) :
    eval (eqExpr C l) x=0 := by
  simp only [eqExpr,eval_sumExpr,List.map_map,Function.comp_def]
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [eval_scale,eq_getD C x h,ih]; simp

theorem ge_sound {d : ℕ} (C : Cell d) (x : Fin d→ℕ) (h : cellSat C x) (l : List (Nat×ℕ)) :
    0≤eval (geExpr C l) x := by
  simp only [geExpr,eval_sumExpr,List.map_map,Function.comp_def]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [eval_scale]
    exact add_nonneg (mul_nonneg (by positivity) (ge_getD C x h _)) ih

theorem derive_sound {d : ℕ} (C : Cell d) (x : Fin d→ℕ) (h : cellSat C x) (c : LinCert) :
    0≤eval (derive C c) x := by
  rw [derive,eval_add,eq_sound C x h,zero_add]
  exact ge_sound C x h _

theorem rowForm_single {d : ℕ} (e : Expr d) (x : Fin d→ℕ) (b : Fin d)
    (h : ∀ i, i ≠ b → e.coeff i=0) :
    eval e x=e.coeff b*(x b:ℤ)+e.const := by
  unfold eval rowForm
  congr 1
  apply Finset.sum_eq_single b
  · intro j hj hne
    rw [h j hne,zero_mul]
  · simp

def impossibleCheck {d : ℕ} (C : Cell d) (c : LinCert) : Bool :=
  let e:=derive C c
  decide ((∀ i,e.coeff i=0) ∧ e.const<0)

theorem impossible_sound {d : ℕ} (C : Cell d) (c : LinCert)
    (h : impossibleCheck C c=true) (x : Fin d→ℕ) : ¬cellSat C x := by
  intro hs
  have hh := of_decide_eq_true h
  change (∀ i,(derive C c).coeff i=0) ∧ (derive C c).const<0 at hh
  have h0 := derive_sound C x hs c
  unfold eval rowForm at h0
  simp [hh.1] at h0
  linarith [hh.2]

def upperCheck {d : ℕ} (C : Cell d) (c : LinCert) (b : Fin d) (B : ℕ) : Bool :=
  let e:=derive C c
  decide ((∀ i,i ≠ b → e.coeff i=0) ∧ e.coeff b<0 ∧ e.const < -(e.coeff b)*((B:ℤ)+1))

theorem upper_sound {d : ℕ} (C : Cell d) (c : LinCert) (b : Fin d) (B : ℕ)
    (h : upperCheck C c b B=true) (x : Fin d→ℕ) (hs : cellSat C x) : x b≤B := by
  have hh := of_decide_eq_true h
  change (∀ i,i ≠ b → (derive C c).coeff i=0) ∧ (derive C c).coeff b<0 ∧ (derive C c).const < -((derive C c).coeff b)*((B:ℤ)+1) at hh
  have h0 := derive_sound C x hs c
  rw [rowForm_single _ _ _ hh.1] at h0
  by_contra hn
  have hgt : (B:ℤ)+1≤x b := by omega
  have hc : 0< -((derive C c).coeff b) := by linarith [hh.2.1]
  have hmul := mul_le_mul_of_nonneg_left hgt hc.le
  linarith [hh.2.2,h0]

-- A modular conclusion from a single equality whose other variable coefficients vanish mod M.
def modCheck {d : ℕ} (C : Cell d) (l : List (Nat×ℤ)) (b : Fin d) (M : ℕ) (allowed : List ℕ) : Bool :=
  let e := eqExpr C l
  decide ((∀ i,i ≠ b → e.coeff i % (M:ℤ)=0) ∧
    ∀ r : Fin M, (e.coeff b*(r.1 : ℤ)+e.const) % (M:ℤ)= 0 → r.1 ∈ allowed)

theorem row_mod {d : ℕ} (e : Expr d) (x : Fin d→ℕ) (b : Fin d) (M : ℕ)
    (h : ∀ i,i ≠ b → e.coeff i % (M:ℤ)=0) :
    eval e x ≡ e.coeff b*(x b:ℤ)+e.const [ZMOD (M:ℤ)] := by
  unfold eval rowForm
  apply Int.ModEq.add_right
  have hg : ∀ i : Fin d,e.coeff i*(x i:ℤ) ≡ (if i=b then e.coeff b*(x b:ℤ) else 0) [ZMOD (M:ℤ)] := by
    intro i
    by_cases hi : i=b
    · subst i; simp
    · rw [if_neg hi]
      have hh : e.coeff i ≡ 0 [ZMOD (M:ℤ)] := by
        unfold Int.ModEq; simp [h i hi]
      simpa using hh.mul_right (x i:ℤ)
  have hsum : ∀ s : Finset (Fin d),
      (∑ i∈s,e.coeff i*(x i:ℤ)) ≡
      (∑ i∈s,if i=b then e.coeff b*(x b:ℤ) else 0) [ZMOD (M:ℤ)] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (hg a).add ih
  simpa using hsum Finset.univ

theorem mod_sound {d : ℕ} (C : Cell d) (l : List (Nat×ℤ)) (b : Fin d) (M : ℕ) (allowed : List ℕ)
    (hM : 0 < M) (h : modCheck C l b M allowed=true) (x : Fin d→ℕ) (hs : cellSat C x) :
    x b % M ∈ allowed := by
  have hh := of_decide_eq_true h
  change (∀ i,i ≠ b → (eqExpr C l).coeff i % (M:ℤ)=0) ∧ ∀ r : Fin M, ((eqExpr C l).coeff b*(r.1 : ℤ)+(eqExpr C l).const) % (M:ℤ)= 0 → r.1 ∈ allowed at hh
  have h0 := row_mod (eqExpr C l) x b M hh.1
  rw [eq_sound C x hs l] at h0
  let r : Fin M:=⟨x b % M,Nat.mod_lt _ hM⟩
  have hr : (x b:ℤ) ≡ (r.1 : ℤ) [ZMOD (M:ℤ)] := by
    change (x b:ℤ) ≡ ((x b % M:ℕ):ℤ) [ZMOD (M:ℤ)]
    simp [Int.ModEq,Int.ofNat_emod]
  have h1 := (hr.mul_left ((eqExpr C l).coeff b)).add_right (eqExpr C l).const
  have h2 := h0.trans h1
  apply hh.2 r
  exact h2.symm

-- The two inequalities sandwich 2b between 11q−3 and 11q−1, while the
-- equality forces q odd. This is the special free (non-affine) channel at m=7.
def exprEq {d : ℕ} (a b : Expr d) : Bool :=
  (a.const == b.const) && (List.ofFn a.coeff == List.ofFn b.coeff)

theorem exprEq_iff {d : ℕ} (a b : Expr d) : exprEq a b=true ↔ a=b := by
  cases a with | mk ac ak =>
    cases b with | mk bc bk =>
      simp [exprEq,List.ofFn_inj,and_comm]

def freeCheck {d : ℕ} (C : Cell d) (b q p : Fin d) (lo hi : LinCert) (odd : List (Nat×ℤ)) (u v w : ℕ) : Bool :=
  (decide (0 < u ∧ 0 < v ∧ 0 < w)) &&
  exprEq (derive C lo) (scale u (add (sub (scale 2 (var b)) (scale 11 (var q))) (lit d 3))) &&
  exprEq (derive C hi) (scale v (add (sub (scale 11 (var q)) (scale 2 (var b))) (lit d (-1)))) &&
  exprEq (eqExpr C odd) (scale w (add (sub (scale 2 (var p)) (scale 3 (var q))) (lit d 1)))

theorem free_sound {d : ℕ} (C : Cell d) (b q p : Fin d) (lo hi : LinCert) (odd : List (Nat×ℤ)) (u v w : ℕ)
    (h : freeCheck C b q p lo hi odd u v w=true) (x : Fin d→ℕ) (hs : cellSat C x) :
    x b%11∈[4,5] := by
  simp only [freeCheck,Bool.and_eq_true,decide_eq_true_eq,exprEq_iff] at h
  obtain ⟨⟨⟨⟨hp0,hq0,hr0⟩,hlo⟩,hhi⟩,heq⟩ := h
  have hl := derive_sound C x hs lo
  have hu := derive_sound C x hs hi
  have he := eq_sound C x hs odd
  rw [hlo] at hl
  rw [hhi] at hu
  rw [heq] at he
  simp only [eval_add,eval_sub,eval_scale,eval_var,eval_lit] at hl hu he
  have hp : (0:ℤ)<u := by exact_mod_cast hp0
  have hq : (0:ℤ)<v := by exact_mod_cast hq0
  have hr : (0:ℤ)<w := by exact_mod_cast hr0
  have h₁ := nonneg_of_mul_nonneg_right hl hp
  have h₂ := nonneg_of_mul_nonneg_right hu hq
  have h₃ := (mul_eq_zero.mp he).resolve_left hr.ne'
  simp
  omega

def intervalCheck {d : ℕ} (C : Cell d) (b q : Fin d) (lo hi : LinCert) (u v : ℕ) : Bool :=
  decide (0 < u ∧ 0 < v) &&
  exprEq (derive C lo) (scale u (sub (var b) (scale 4 (var q)))) &&
  exprEq (derive C hi) (scale v (sub (sub (scale 5 (var q)) (var b)) (lit d 1)))

theorem interval_sound {d : ℕ} (C : Cell d) (b q : Fin d) (lo hi : LinCert) (u v : ℕ)
    (h : intervalCheck C b q lo hi u v=true) (x : Fin d→ℕ) (hs : cellSat C x) :
    4*x q≤x b ∧ x b≤5*x q-1 := by
  simp only [intervalCheck,Bool.and_eq_true,decide_eq_true_eq,exprEq_iff] at h
  obtain ⟨⟨⟨hp0,hq0⟩,hlo⟩,hhi⟩ := h
  have hl := derive_sound C x hs lo
  have hu := derive_sound C x hs hi
  rw [hlo] at hl
  rw [hhi] at hu
  simp only [eval_sub,eval_scale,eval_var,eval_lit] at hl hu
  have hp : (0:ℤ)<u := by exact_mod_cast hp0
  have hq : (0:ℤ)<v := by exact_mod_cast hq0
  have h₁ := nonneg_of_mul_nonneg_right hl hp
  have h₂ := nonneg_of_mul_nonneg_right hu hq
  omega

end KaprekarProjection
#print axioms KaprekarProjection.impossible_sound
#print axioms KaprekarProjection.upper_sound
#print axioms KaprekarProjection.mod_sound
#print axioms KaprekarProjection.free_sound

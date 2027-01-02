import Certificates
import TinyCells
namespace Kaprekar
open KaprekarProjection

inductive Cert where
  | bad (c : LinCert)
  | upper (c : LinCert)
  | modular (c : List (Nat×ℤ))
  | interval (lo hi : LinCert) (u v : ℕ)
  | free (lo hi : LinCert) (eq : List (Nat×ℤ)) (u v w : ℕ)
deriving Repr, DecidableEq

def checkProof (m B M : ℕ) (allowed : List ℕ) (s : List (Expr (m+1))) : Cert→Bool
  | .bad c => impossibleCheck (tinyCell m s) c
  | .upper c => upperCheck (tinyCell m s) c (Fin.last m) B
  | .modular c => decide (0 < M) && modCheck (tinyCell m s) c (Fin.last m) M allowed
  | .interval lo hi u v => decide (m=6) && intervalCheck (tinyCell m s) (Fin.last m) (Fin.ofNat 5) lo hi u v
  | .free lo hi eq u v w => decide (M=11 ∧ allowed=[4,5]) &&
      freeCheck (tinyCell m s) (Fin.last m) (Fin.ofNat 6) (Fin.ofNat 5) lo hi eq u v w

def allowedConclusion (m B M : ℕ) (allowed : List ℕ) (b : ℕ) : Prop :=
  b≤B ∨ b%M∈allowed ∨ (m=6 ∧ ∃ q : ℕ,4*q≤b ∧ b≤5*q-1)

theorem checkProof_sound (m B M : ℕ) (allowed : List ℕ) (s : List (Expr (m+1))) (c : Cert)
    (hc : checkProof m B M allowed s c=true) (x : Fin (m+1)→ℕ) (hx : cellSat (orderCell m s) x) :
    allowedConclusion m B M allowed (x (Fin.last m)) := by
  have hxt := tiny_sound m s x hx
  cases c with
  | bad c => exact False.elim (impossible_sound _ _ hc _ hxt)
  | upper c => exact Or.inl (upper_sound _ _ _ _ hc _ hxt)
  | modular c =>
    simp only [checkProof,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact Or.inr (Or.inl (mod_sound _ _ _ _ _ hc.1 hc.2 _ hxt))
  | interval lo hi u v =>
    simp only [checkProof,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact Or.inr (Or.inr ⟨hc.1,_,interval_sound _ _ _ _ _ _ _ hc.2 _ hxt⟩)
  | free lo hi eq u v w =>
    simp only [checkProof,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc.1
    exact Or.inr (Or.inl (free_sound _ _ _ _ _ _ _ _ _ _ hc.2 _ hxt))

def checkList (m B M : ℕ) (allowed : List ℕ) :
    List (List (Expr (m+1)))→List Cert→Bool
  | [],[] => true
  | s::r,c::cs => checkProof m B M allowed s c && checkList m B M allowed r cs
  | _,_ => false

theorem checkList_sound (m B M : ℕ) (allowed : List ℕ) (cells : List (List (Expr (m+1)))) (cs : List Cert)
    (hc : checkList m B M allowed cells cs=true) (s : List (Expr (m+1))) (hs : s∈cells) (x : Fin (m+1)→ℕ)
    (hx : cellSat (orderCell m s) x) :
    allowedConclusion m B M allowed (x (Fin.last m)) := by
  induction cells generalizing cs with
  | nil => simp at hs
  | cons a r ih =>
    cases cs with
    | nil => simp [checkList] at hc
    | cons c cs =>
      simp only [checkList,Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hs with rfl|hs
      · exact checkProof_sound _ _ _ _ _ _ hc.1 _ hx
      · exact ih cs hc.2 hs

theorem checkList_append (m B M : ℕ) (allowed : List ℕ)
    (l₁ l₂ : List (List (Expr (m+1)))) (c₁ c₂ : List Cert)
    (h₁ : checkList m B M allowed l₁ c₁=true) (h₂ : checkList m B M allowed l₂ c₂=true) :
    checkList m B M allowed (l₁++l₂) (c₁++c₂)=true := by
  induction l₁ generalizing c₁ with
  | nil =>
    cases c₁ <;> simp_all [checkList]
  | cons a l ih =>
    cases c₁ with
    | nil => simp [checkList] at h₁
    | cons c cs =>
      simp only [checkList,Bool.and_eq_true] at h₁
      simp only [List.cons_append,checkList,Bool.and_eq_true]
      exact ⟨h₁.1,ih _ h₁.2⟩

theorem upper_from_certificates (m B M : ℕ) (hm : 1 ≤ m) (allowed : List ℕ) (cs : List Cert)
    (hc : checkList m B M allowed (compact m) cs=true) (b : ℕ) (hb : b∈baseSet m) :
    allowedConclusion m B M allowed b := by
  obtain ⟨s,hs,x,hx,he⟩ := (compact_iff m b hm).mp hb
  rw [←he]
  exact checkList_sound m B M allowed _ _ hc s hs x hx

end Kaprekar
#print axioms Kaprekar.upper_from_certificates

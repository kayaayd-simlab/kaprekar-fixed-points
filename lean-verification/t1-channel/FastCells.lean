import CertificateLists
namespace Kaprekar
open KaprekarProjection

def shufflesFuel {α : Type} : ℕ→List α→List α→List (List α)
  | _,[],r => [r]
  | _,l,[] => [l]
  | 0,_::_,_::_ => []
  | k+1,a::l,b::r =>
    (shufflesFuel k l (b::r)).map (a::·)++(shufflesFuel k (a::l) r).map (b::·)

theorem shufflesFuel_eq {α : Type} (k : ℕ) (l r : List α) (hk : l.length+r.length≤k) :
    shufflesFuel k l r=shuffles l r := by
  induction k generalizing l r with
  | zero =>
    cases l <;> cases r <;> simp_all [shufflesFuel,shuffles]
  | succ k ih =>
    cases l <;> cases r <;> simp_all [shufflesFuel,shuffles]
    rename_i a l b r
    rw [ih l (b::r) (by simp_all; omega),ih (a::l) r (by simp_all; omega)]

def shufflesFast {α : Type} (l r : List α) := shufflesFuel (l.length+r.length) l r

theorem shufflesFast_eq {α : Type} (l r : List α) : shufflesFast l r=shuffles l r :=
  shufflesFuel_eq _ _ _ (by omega)

def compactFast (m : ℕ) : List (List (Expr (m+1))) :=
  (shufflesFast [special m] (rightChain m)).flatMap fun rr=>
    (shufflesFast (highChain m) rr).map fun s=>[BExpr m,BExpr m]++s

theorem compactFast_eq (m : ℕ) : compactFast m=compact m := by
  simp [compactFast,compact,shufflesFast_eq]

end Kaprekar

import TenCells
import Certificates
import FastCells
namespace Kaprekar
open KaprekarProjection

def tenFamilies : List (ℕ × List ℕ) :=
  [(3,[0]),(15,[10]),(21,[13]),(31,[18,19,24]),(33,[26]),(35,[6]),(45,[26]),(51,[28,31])]

def tenWeak (b : ℕ) : Prop :=
  b≤6 ∨ b=8 ∨ b=16 ∨ ∃ p∈tenFamilies,b%p.1∈p.2

instance (b : ℕ) : Decidable (tenWeak b) := by unfold tenWeak; infer_instance

abbrev ModCert := ℕ × List ℕ × List (Nat×ℤ)
def modsCheck {d : ℕ} (C : Cell d) (i : Fin d) (cs : List ModCert) : Bool :=
  cs.all (fun c=>decide (0<c.1) && modCheck C c.2.2 i c.1 c.2.1)

def modsHold (cs : List ModCert) (b : ℕ) : Prop := ∀ c∈cs,b%c.1∈c.2.1
instance (cs : List ModCert) (b : ℕ) : Decidable (modsHold cs b) := by unfold modsHold; infer_instance

theorem mods_sound {d : ℕ} (C : Cell d) (i : Fin d) (cs : List ModCert)
    (h : modsCheck C i cs=true) (x : Fin d→ℕ) (hx : cellSat C x) : modsHold cs (x i) := by
  intro c hc
  have hh := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  exact mod_sound C c.2.2 i c.1 c.2.1 hh.1 hh.2 x hx

def lowerCheck {d : ℕ} (C : Cell d) (c : LinCert) (b : Fin d) (L : ℕ) : Bool :=
  let e:=derive C c
  decide ((∀ i,i ≠ b → e.coeff i=0) ∧ 0<e.coeff b ∧ e.const < e.coeff b*(1-(L:ℤ)))

theorem lower_sound {d : ℕ} (C : Cell d) (c : LinCert) (b : Fin d) (L : ℕ)
    (h : lowerCheck C c b L=true) (x : Fin d→ℕ) (hs : cellSat C x) : L≤x b := by
  have hh := of_decide_eq_true h
  change (∀ i,i ≠ b → (derive C c).coeff i=0) ∧ 0<(derive C c).coeff b ∧ (derive C c).const < (derive C c).coeff b*(1-(L:ℤ)) at hh
  have h0 := derive_sound C x hs c
  rw [rowForm_single _ _ _ hh.1] at h0
  by_contra hn
  have hlt : (x b:ℤ)≤(L:ℤ)-1 := by omega
  have hmul := mul_le_mul_of_nonneg_left hlt hh.2.1.le
  linarith [hh.2.2,h0]

inductive TenCert where
  | bad (c : LinCert)
  | upper (c : LinCert)
  | modular (P : ℕ) (cs : List ModCert) (N : ℕ) (rs : List ℕ)
  | range (L B : ℕ) (lo hi : LinCert) (cs : List ModCert)
deriving Repr

def tenCheck (m t : ℕ) (s : List (Expr (m+1))) : TenCert→Bool
  | .bad c => impossibleCheck (tinyCellT m t s) c
  | .upper c => upperCheck (tinyCellT m t s) c (Fin.last m) 6
  | .modular P cs N rs =>
    modsCheck (tinyCellT m t s) (Fin.last m) cs &&
    decide (0<P ∧ (N,rs)∈tenFamilies ∧ N∣P ∧ (∀ c∈cs,c.1∣P) ∧
      ∀ r : Fin P,modsHold cs r.1 → r.1%N∈rs)
  | .range L B lo hi cs =>
    lowerCheck (tinyCellT m t s) lo (Fin.last m) L &&
    upperCheck (tinyCellT m t s) hi (Fin.last m) B &&
    modsCheck (tinyCellT m t s) (Fin.last m) cs &&
    decide (∀ r : Fin (B+1),L≤r.1 → modsHold cs r.1 → tenWeak r.1)

theorem tenCheck_sound (m t : ℕ) (s : List (Expr (m+1))) (c : TenCert)
    (hc : tenCheck m t s c=true) (x : Fin (m+1)→ℕ)
    (hx : cellSat (orderCellT m t s) x) : tenWeak (x (Fin.last m)) := by
  have hs := tinyT_sound m t s x hx
  cases c with
  | bad c => exact False.elim (impossible_sound _ _ hc _ hs)
  | upper c => exact Or.inl (upper_sound _ _ _ _ hc _ hs)
  | modular P cs N rs =>
    simp only [tenCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨hm,hP,hF,hN,hD,hR⟩ := hc
    let b := x (Fin.last m)
    have hmods := mods_sound _ _ _ hm x hs
    let r : Fin P := ⟨b%P,Nat.mod_lt _ hP⟩
    have hr : modsHold cs r.1 := by
      intro c hc
      change (b%P)%c.1∈c.2.1
      rw [Nat.mod_mod_of_dvd _ (hD c hc)]
      exact hmods c hc
    have hR' := hR r hr
    change (b%P)%N∈rs at hR'
    rw [Nat.mod_mod_of_dvd _ hN] at hR'
    exact Or.inr (Or.inr (Or.inr ⟨(N,rs),hF,hR'⟩))
  | range L B lo hi cs =>
    simp only [tenCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hl,hu⟩,hm⟩,hR⟩ := hc
    have hlo := lower_sound _ _ _ _ hl x hs
    have hhi := upper_sound _ _ _ _ hu x hs
    exact hR ⟨_,by omega⟩ hlo (mods_sound _ _ _ hm x hs)

def tenCheckList (m t : ℕ) : List (List (Expr (m+1)))→List TenCert→Bool
  | [],[] => true
  | s::r,c::cs => tenCheck m t s c && tenCheckList m t r cs
  | _,_ => false

theorem tenCheckList_sound (m t : ℕ) (cells : List (List (Expr (m+1)))) (cs : List TenCert)
    (hc : tenCheckList m t cells cs=true) (s : List (Expr (m+1))) (hs : s∈cells)
    (x : Fin (m+1)→ℕ) (hx : cellSat (orderCellT m t s) x) : tenWeak (x (Fin.last m)) := by
  induction cells generalizing cs with
  | nil => simp at hs
  | cons a r ih =>
    cases cs with
    | nil => simp [tenCheckList] at hc
    | cons c cs =>
      simp only [tenCheckList,Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hs with rfl|hs
      · exact tenCheck_sound _ _ _ _ hc.1 _ hx
      · exact ih cs hc.2 hs

def compactTFast (m t : ℕ) : List (List (Expr (m+1))) :=
  (shufflesFast [special m] (rightChain m)).flatMap fun rr=>
    (shufflesFast (highChain m) rr).map fun s=>List.replicate (2*t) (BExpr m)++s

theorem compactTFast_eq (m t : ℕ) : compactTFast m t=compactT m t := by simp [compactTFast,compactT,shufflesFast_eq]

theorem ten_upper (m t b : ℕ) (hm : 1 ≤ m)
    (cs : List TenCert) (hc : tenCheckList m t (compactTFast m t) cs=true)
    (hb : matchingT b m t) : tenWeak b := by
  obtain ⟨s,hs,x,hx,he⟩ := (compactT_iff m t b hm).mp hb
  rw [←compactTFast_eq] at hs
  rw [←he]
  exact tenCheckList_sound m t _ _ hc s hs x hx

end Kaprekar
#print axioms Kaprekar.ten_upper

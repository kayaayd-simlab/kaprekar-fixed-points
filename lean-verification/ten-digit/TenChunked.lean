import TenCertificates
import Chunked
namespace Kaprekar
open KaprekarProjection

def tenInnerRows (m t i : ℕ) := prefRows (List.replicate (2*t) (BExpr m)) (highChain m) (rightAt m i)
def tenInnerChunks (m t i depth : ℕ) := chunks depth (List.replicate (2*t) (BExpr m)) (highChain m) (rightAt m i)

theorem tenCheckList_append (m t : ℕ)
    (l₁ l₂ : List (List (Expr (m+1)))) (c₁ c₂ : List TenCert)
    (h₁ : tenCheckList m t l₁ c₁=true) (h₂ : tenCheckList m t l₂ c₂=true) :
    tenCheckList m t (l₁++l₂) (c₁++c₂)=true := by
  induction l₁ generalizing c₁ with
  | nil => cases c₁ <;> simp_all [tenCheckList]
  | cons a l ih =>
    cases c₁ with
    | nil => simp [tenCheckList] at h₁
    | cons c cs =>
      simp only [tenCheckList,Bool.and_eq_true] at h₁
      simp only [List.cons_append,tenCheckList,Bool.and_eq_true]
      exact ⟨h₁.1,ih _ h₁.2⟩

theorem tenCheckFlatten (m t : ℕ)
    (ls : List (List (List (Expr (m+1))))) (cs : List (List TenCert))
    (hLen : ls.length=cs.length)
    (h : ∀ i<ls.length,tenCheckList m t (ls.getD i []) (cs.getD i [])=true) :
    tenCheckList m t ls.flatten cs.flatten=true := by
  induction ls generalizing cs with
  | nil => cases cs <;> simp_all [tenCheckList]
  | cons l ls ih =>
    cases cs with
    | nil => simp at hLen
    | cons c cs =>
      simp only [List.flatten_cons]
      apply tenCheckList_append
      · simpa using h 0 (by simp)
      · apply ih cs (by simpa using hLen)
        intro i hi
        have hh := h (i+1) (by simpa using Nat.succ_lt_succ hi)
        simpa [List.getD_cons_succ] using hh

theorem tenInnerChunks_flatten (m t i depth : ℕ) : (tenInnerChunks m t i depth).flatten=tenInnerRows m t i :=
  chunks_flatten _ _ _ _

theorem ten_upper_inner (m t b : ℕ) (hm : 1 ≤ m)
    (h : ∀ i<(outerRows m).length, ∃ cs,tenCheckList m t (tenInnerRows m t i) cs=true)
    (hb : matchingT b m t) : tenWeak b := by
  obtain ⟨s,hs,x,hx,he⟩ := (compactT_iff m t b hm).mp hb
  rw [←compactTFast_eq] at hs
  obtain ⟨rr,hrr,hs⟩ := List.mem_flatMap.mp hs
  have hh : rr∈outerRows m := hrr
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh
  have hr : rightAt m i=rr := by
    unfold rightAt
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  obtain ⟨certs,hcerts⟩ := h i i.isLt
  have hmem : s∈tenInnerRows m t i := by
    unfold tenInnerRows prefRows
    rw [hr]
    exact hs
  rw [←he]
  exact tenCheckList_sound m t _ _ hcerts _ hmem _ hx
end Kaprekar
#print axioms Kaprekar.ten_upper_inner

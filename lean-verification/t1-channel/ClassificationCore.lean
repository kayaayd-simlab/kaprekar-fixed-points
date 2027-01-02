import CertificateLists
import FiniteCensus
import LowerWitnesses
import Family
namespace Kaprekar
open KaprekarProjection

theorem base_ge_two (m b : ℕ) (hb : b∈baseSet m) : 2≤b := by
  obtain ⟨d,a,c,h,_,_⟩ := (fixed_iff_borrow b m).mp hb
  exact h.1

theorem bounded_iff (m N b : ℕ) (allowed : List ℕ) (hm : 1 ≤ m) (hb : b<N)
    (h : ∀ i : Fin N,baseBool m i=decide ((i:ℕ)∈allowed)) :
    b∈baseSet m ↔ b∈allowed := by
  rw [←baseBool_iff m b hm]
  have he := h ⟨b,hb⟩
  change baseBool m b=decide (b∈allowed) at he
  rw [he,decide_eq_true_eq]

theorem class2 (H : ∀ b∈baseSet 2,allowedConclusion 2 2 2 [0] b) (b : ℕ) :
    b∈baseSet 2 ↔ 2≤b ∧ b%2=0 := by
  constructor
  · intro hb
    have hg := base_ge_two 2 b hb
    have hh := H b hb
    unfold allowedConclusion at hh
    simp at hh
    exact ⟨hg,by omega⟩
  · rintro ⟨hb,hm⟩
    have he : b=2*(b/2-1)+2 := by omega
    rw [he]
    exact witness_two_base _

theorem class3 (H : ∀ b∈baseSet 3,allowedConclusion 3 3 3 [0] b) (b : ℕ) :
    b∈baseSet 3 ↔ 2≤b ∧ (b=2 ∨ b%3=0) := by
  constructor
  · intro hb
    have hg := base_ge_two 3 b hb
    have hh := H b hb
    unfold allowedConclusion at hh
    simp at hh
    exact ⟨hg,by omega⟩
  · rintro ⟨hb,h2|hm⟩
    · subst b; exact (bounded_iff 3 4 2 [2,3] (by decide) (by decide) finite3).mpr (by simp)
    · have he : b=3*(b/3-1)+3 := by omega
      rw [he]; exact witness_three_base _

theorem class4 (H : ∀ b∈baseSet 4,allowedConclusion 4 4 3 [0] b) (b : ℕ) :
    b∈baseSet 4 ↔ 2≤b ∧ (b=2 ∨ b=4 ∨ b%3=0) := by
  constructor
  · intro hb
    have hg := base_ge_two 4 b hb
    have hh := H b hb
    unfold allowedConclusion at hh
    simp at hh
    exact ⟨hg,by omega⟩
  · rintro ⟨hb,h2|h4|hm⟩
    · subst b; exact (bounded_iff 4 5 2 [2,3,4] (by decide) (by decide) finite4).mpr (by simp)
    · subst b; exact (bounded_iff 4 5 4 [2,3,4] (by decide) (by decide) finite4).mpr (by simp)
    · have he : b=3*(b/3-1)+3 := by omega
      rw [he]; exact witness_four_base _

theorem class5 (H : ∀ b∈baseSet 5,allowedConclusion 5 8 1 [] b) (b : ℕ) :
    b∈baseSet 5 ↔ b∈([2,3,4,8] : List ℕ) := by
  constructor
  · intro hb
    have hh := H b hb
    unfold allowedConclusion at hh
    simp at hh
    exact (bounded_iff 5 9 b [2,3,4,8] (by decide) (by omega) finite5).mp hb
  · intro hb
    have hlt : b<9 := by simp at hb; omega
    exact (bounded_iff 5 9 b [2,3,4,8] (by decide) hlt finite5).mpr hb

theorem interval14_lower (b q : ℕ) (hq : 0 < q) (h₁ : 4*q≤b) (h₂ : b≤5*q-1) :
    b∈baseSet 6 := by
  let e := b-4*q
  let f := q-e-1
  have he : b=4*(e+f+1)+e := by dsimp [e,f]; omega
  rw [he]
  convert witness_six_base e f using 1 <;> omega

theorem class6 (H : ∀ b∈baseSet 6,allowedConclusion 6 4 0 [] b) (b : ℕ) :
    b∈baseSet 6 ↔ b∈([2,3,4,8,9,12,13,14] : List ℕ) ∨ 16≤b := by
  constructor
  · intro hb
    have hg := base_ge_two 6 b hb
    have hh := H b hb
    unfold allowedConclusion at hh
    simp only [List.not_mem_nil,false_or,true_and] at hh
    rcases hh with hh|⟨q,h₁,h₂⟩
    · have hf := (bounded_iff 6 5 b [2,3,4] (by decide) (by omega) finite6).mp hb
      simp at hf ⊢
      omega
    · simp
      omega
  · rintro (hb|hg)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (bounded_iff 6 5 2 [2,3,4] (by decide) (by decide) finite6).mpr (by simp)
      · exact (bounded_iff 6 5 3 [2,3,4] (by decide) (by decide) finite6).mpr (by simp)
      · exact (bounded_iff 6 5 4 [2,3,4] (by decide) (by decide) finite6).mpr (by simp)
      · exact interval14_lower 8 2 (by decide) (by decide) (by decide)
      · exact interval14_lower 9 2 (by decide) (by decide) (by decide)
      · exact interval14_lower 12 3 (by decide) (by decide) (by decide)
      · exact interval14_lower 13 3 (by decide) (by decide) (by decide)
      · exact interval14_lower 14 3 (by decide) (by decide) (by decide)
    · exact interval14_lower b (b/4) (by omega) (by omega) (by omega)

theorem class7 (H : ∀ b∈baseSet 7,allowedConclusion 7 6 11 [4,5] b) (b : ℕ) :
    b∈baseSet 7 ↔ b∈([2,3,6] : List ℕ) ∨ b%11∈([4,5] : List ℕ) := by
  constructor
  · intro hb
    have hg := base_ge_two 7 b hb
    have hh := H b hb
    unfold allowedConclusion at hh
    simp at hh ⊢
    omega
  · rintro (hb|hm)
    · have hlt : b<7 := by simp at hb; omega
      exact (bounded_iff 7 7 b [2,3,4,5,6] (by decide) hlt finite7).mpr (by simp at hb ⊢; omega)
    · simp at hm
      rcases hm with hm|hm
      · have he : b=11*(b/11)+4 := by omega
        rw [he]; exact witness_sevenA_base _
      · have he : b=11*(b/11)+5 := by omega
        rw [he]; exact witness_sevenB_base _

end Kaprekar
#print axioms Kaprekar.class6

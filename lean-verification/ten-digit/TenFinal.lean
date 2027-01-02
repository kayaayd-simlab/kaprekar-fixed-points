import FiniteTen
import TenWitnesses
import TenCensus1
import TenCensus2
import TenCensus3
import TenCensus4
import TenCensus5
namespace Kaprekar

theorem ten_classification (b : ℕ) :
    b∈baseTen ↔ 2≤b ∧
      (b∈([2,4,8,16] : List ℕ) ∨ ∃ p∈tenFamilies,b%p.1∈p.2) := by
  constructor
  · intro hb
    obtain ⟨m,hm,hm5,h⟩ := (baseTen_iff b).mp hb
    obtain ⟨d,a,c,hA,hS,hp⟩ := h
    have hg := hA.1
    have hu : tenWeak b := by
      interval_cases m
      · exact tenUpper1 b ⟨d,a,c,hA,hS,hp⟩
      · exact tenUpper2 b ⟨d,a,c,hA,hS,hp⟩
      · exact tenUpper3 b ⟨d,a,c,hA,hS,hp⟩
      · exact tenUpper4 b ⟨d,a,c,hA,hS,hp⟩
      · exact tenUpper5 b ⟨d,a,c,hA,hS,hp⟩
    refine ⟨hg,?_⟩
    rcases hu with hu|rfl|rfl|hu
    · have h5 : b≠5 := by intro he; subst b; exact five_no hb
      by_cases h3 : b%3=0
      · exact Or.inr ⟨(3,[0]),by simp [tenFamilies],by simp [h3]⟩
      · left; simp; omega
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr hu
  · rintro ⟨hb,he|⟨p,hp,hr⟩⟩
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact w0_2_base 0
      · exact w0_4_base 0
      · exact w0_8_base 0
      · exact w0_16_base 0
    · simp only [tenFamilies,List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simp at hr
        have h : b=3*(b/3-1)+3 := by omega
        rw [h]; exact w3_3_base _
      · simp at hr
        have h : b=15*(b/15)+10 := by omega
        rw [h]; exact w15_10_base _
      · simp at hr
        have h : b=21*(b/21)+13 := by omega
        rw [h]; exact w21_13_base _
      · simp at hr
        rcases hr with hr|hr|hr
        · have h : b=31*(b/31)+18 := by omega
          rw [h]; exact w31_18_base _
        · have h : b=31*(b/31)+19 := by omega
          rw [h]; exact w31_19_base _
        · have h : b=31*(b/31)+24 := by omega
          rw [h]; exact w31_24_base _
      · simp at hr
        have h : b=33*(b/33)+26 := by omega
        rw [h]; exact w33_26_base _
      · simp at hr
        have h : b=35*(b/35)+6 := by omega
        rw [h]; exact w35_6_base _
      · simp at hr
        have h : b=45*(b/45)+26 := by omega
        rw [h]; exact w45_26_base _
      · simp at hr
        rcases hr with hr|hr
        · have h : b=51*(b/51)+28 := by omega
          rw [h]; exact w51_28_base _
        · have h : b=51*(b/51)+31 := by omega
          rw [h]; exact w51_31_base _

end Kaprekar
#print axioms Kaprekar.ten_classification
#print axioms Kaprekar.baseTen_iff
#print axioms Kaprekar.compactT_iff
#print axioms Kaprekar.tenUpper1
#print axioms Kaprekar.tenUpper2
#print axioms Kaprekar.tenUpper3
#print axioms Kaprekar.tenUpper4
#print axioms Kaprekar.tenUpper5
#print axioms Kaprekar.five_no
#print axioms Kaprekar.w3_3_base
#print axioms Kaprekar.w15_10_base
#print axioms Kaprekar.w21_13_base
#print axioms Kaprekar.w31_18_base
#print axioms Kaprekar.w31_19_base
#print axioms Kaprekar.w31_24_base
#print axioms Kaprekar.w33_26_base
#print axioms Kaprekar.w35_6_base
#print axioms Kaprekar.w45_26_base
#print axioms Kaprekar.w51_28_base
#print axioms Kaprekar.w51_31_base
#print axioms Kaprekar.w0_2_base
#print axioms Kaprekar.w0_4_base
#print axioms Kaprekar.w0_8_base
#print axioms Kaprekar.w0_16_base

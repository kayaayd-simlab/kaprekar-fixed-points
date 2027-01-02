import ClassificationCore
import Census2
import Census3
import Census4
import Census5
import Census6
import Census7

namespace Kaprekar
theorem t1_6 (b : ℕ) : b∈baseSet 2 ↔ 2≤b ∧ b%2=0 := class2 upper2 b
theorem t1_8 (b : ℕ) : b∈baseSet 3 ↔ 2≤b ∧ (b=2 ∨ b%3=0) := class3 upper3 b
theorem t1_10 (b : ℕ) : b∈baseSet 4 ↔ 2≤b ∧ (b=2 ∨ b=4 ∨ b%3=0) := class4 upper4 b
theorem t1_12 (b : ℕ) : b∈baseSet 5 ↔ b∈([2,3,4,8] : List ℕ) := class5 upper5 b
theorem t1_14 (b : ℕ) : b∈baseSet 6 ↔ b∈([2,3,4,8,9,12,13,14] : List ℕ) ∨ 16≤b := class6 upper6 b
theorem t1_16 (b : ℕ) : b∈baseSet 7 ↔ b∈([2,3,6] : List ℕ) ∨ b%11∈([4,5] : List ℕ) := class7 upper7 b

theorem no_eventual_divisor12 (D N : ℕ) (hD : 0<D) :
    ¬ ∀ b≥N, (b∈baseSet 5 ↔ D∣b) := by
  intro h
  let b := D*(N+9)
  have hbig : N+9≤b := by
    have hh := Nat.mul_le_mul_right (N+9) hD
    simpa [b] using hh
  have hd : D∣b := ⟨N+9,rfl⟩
  have hb := (t1_12 b).mp ((h b (by omega)).mpr hd)
  simp at hb
  omega

theorem no_eventual_single_divisor (D N : ℕ) :
    ¬ ∀ b≥N, (b∈baseSet 7 ↔ D∣b) := by
  intro h
  let u := 11*(N+1)+4
  let v := u+1
  have hu : u∈baseSet 7 := (t1_16 u).mpr (Or.inr (by simp [u] <;> omega))
  have hv : v∈baseSet 7 := (t1_16 v).mpr (Or.inr (by simp [v,u] <;> omega))
  have hdu := (h u (by dsimp [u]; omega)).mp hu
  have hdv := (h v (by dsimp [v,u]; omega)).mp hv
  have hd1 : D∣1 := by
    have hh := Nat.dvd_sub hdv hdu
    simpa [v] using hh
  have hD : D=1 := Nat.dvd_one.mp hd1
  have hbad : 11*(N+1)∈baseSet 7 := (h (11*(N+1)) (by omega)).mpr (by simp [hD])
  have hh := (t1_16 _).mp hbad
  simp at hh
  omega

end Kaprekar
#print axioms Kaprekar.t1_6
#print axioms Kaprekar.t1_8
#print axioms Kaprekar.t1_10
#print axioms Kaprekar.t1_12
#print axioms Kaprekar.t1_14
#print axioms Kaprekar.t1_16
#print axioms Kaprekar.no_eventual_divisor12
#print axioms Kaprekar.no_eventual_single_divisor
#print axioms Kaprekar.allDescriptions_iff
#print axioms Kaprekar.elementary_family

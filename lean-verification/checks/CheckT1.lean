import T1Final
import Family
/-! Restates elsianAI's `t = 1` theorems. `baseSet m` is the set of bases with a fixed
point of length `n = 2m + 2` having exactly one zero gap. -/
namespace Check
open Kaprekar

theorem n6 (b : ℕ) : b ∈ baseSet 2 ↔ 2 ≤ b ∧ b % 2 = 0 := t1_6 b
theorem n8 (b : ℕ) : b ∈ baseSet 3 ↔ 2 ≤ b ∧ (b = 2 ∨ b % 3 = 0) := t1_8 b
theorem n10 (b : ℕ) : b ∈ baseSet 4 ↔ 2 ≤ b ∧ (b = 2 ∨ b = 4 ∨ b % 3 = 0) := t1_10 b
theorem n12 (b : ℕ) : b ∈ baseSet 5 ↔ b ∈ ([2,3,4,8] : List ℕ) := t1_12 b
theorem n14 (b : ℕ) : b ∈ baseSet 6 ↔ b ∈ ([2,3,4,8,9,12,13,14] : List ℕ) ∨ 16 ≤ b := t1_14 b
theorem n16 (b : ℕ) : b ∈ baseSet 7 ↔ b ∈ ([2,3,6] : List ℕ) ∨ b % 11 ∈ ([4,5] : List ℕ) := t1_16 b
theorem no_law_12 (D N : ℕ) (hD : 0 < D) : ¬ ∀ b ≥ N, (b ∈ baseSet 5 ↔ D ∣ b) :=
  no_eventual_divisor12 D N hD
theorem no_law_16 (D N : ℕ) : ¬ ∀ b ≥ N, (b ∈ baseSet 7 ↔ D ∣ b) :=
  no_eventual_single_divisor D N
theorem general (m b : ℕ) (hm : 1 ≤ m) :
    b ∈ baseSet m ↔ ∃ z ∈ allDescriptions m, ∃ k : ℕ, b = z.1 + k * z.2 :=
  allDescriptions_iff m b hm
theorem family (r c : ℕ) (hr : 0 < r) (hc : 0 < c) : (r + 1) * c ∈ baseSet (r * 2) :=
  elementary_family r c hr hc

end Check
#print axioms Check.n6
#print axioms Check.n8
#print axioms Check.n10
#print axioms Check.n12
#print axioms Check.n14
#print axioms Check.n16
#print axioms Check.no_law_12
#print axioms Check.no_law_16
#print axioms Check.general
#print axioms Check.family

import TenFinal
/-! Restates elsianAI's theorem with the definitions written out, so the statement can be
read without looking up `baseTen`, `fixedTen` or `tenFamilies`. Digit lists are least
significant digit first. Only `Kaprekar.value` (positional value) is left as a name. -/
namespace Check

theorem rhs (b : ℕ) : (2 ≤ b ∧ (b ∈ ([2,4,8,16] : List ℕ) ∨ ∃ p ∈ Kaprekar.tenFamilies, b % p.1 ∈ p.2)) ↔
    2 ≤ b ∧ (b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16 ∨ b % 3 = 0 ∨ b % 15 = 10 ∨ b % 21 = 13 ∨
      b % 31 = 18 ∨ b % 31 = 19 ∨ b % 31 = 24 ∨ b % 33 = 26 ∨ b % 35 = 6 ∨ b % 45 = 26 ∨
      b % 51 = 28 ∨ b % 51 = 31) := by
  simp only [Kaprekar.tenFamilies, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]

theorem ten_digit (b : ℕ) :
    (∃ digits : List ℕ, 2 ≤ b ∧ (∀ d ∈ digits, d < b) ∧ digits.length = 10 ∧
      0 < Kaprekar.value b digits ∧
      ∃ s : List ℕ, s.Pairwise (· ≥ ·) ∧ digits.Perm s ∧
        Kaprekar.value b digits = Kaprekar.value b s.reverse - Kaprekar.value b s) ↔
    2 ≤ b ∧ (b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16 ∨ b % 3 = 0 ∨ b % 15 = 10 ∨ b % 21 = 13 ∨
      b % 31 = 18 ∨ b % 31 = 19 ∨ b % 31 = 24 ∨ b % 33 = 26 ∨ b % 35 = 6 ∨ b % 45 = 26 ∨
      b % 51 = 28 ∨ b % 51 = 31) :=
  (Kaprekar.ten_classification b).trans (rhs b)

end Check
#print axioms Check.ten_digit

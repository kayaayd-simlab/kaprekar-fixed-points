import FiniteBases
namespace Kaprekar
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem finite2 : ∀ b : Fin 3,baseBool 2 b = decide ((b:ℕ)=2) := by
  intro b; fin_cases b <;> decide
theorem finite3 : ∀ b : Fin 4,baseBool 3 b = decide ((b:ℕ)∈[2,3]) := by
  intro b; fin_cases b <;> decide
theorem finite4 : ∀ b : Fin 5,baseBool 4 b = decide ((b:ℕ)∈[2,3,4]) := by
  intro b; fin_cases b <;> decide
theorem finite5 : ∀ b : Fin 9,baseBool 5 b = decide ((b:ℕ)∈[2,3,4,8]) := by
  intro b; fin_cases b <;> decide
theorem finite6 : ∀ b : Fin 5,baseBool 6 b = decide ((b:ℕ)∈[2,3,4]) := by
  intro b; fin_cases b <;> decide
theorem finite7 : ∀ b : Fin 7,baseBool 7 b = decide ((b:ℕ)∈[2,3,4,5,6]) := by
  intro b; fin_cases b <;> decide
end Kaprekar
#print axioms Kaprekar.finite6

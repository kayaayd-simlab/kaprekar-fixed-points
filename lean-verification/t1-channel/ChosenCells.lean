import CompactCells
namespace Kaprekar

def chooseShuffle {α : Type} : List Bool→List α→List α→List α
  | [],l,r => l++r
  | true::fs,a::l,r=>a::chooseShuffle fs l r
  | false::fs,l,b::r=>b::chooseShuffle fs l r
  | _::_,l,r=>l++r

theorem append_mem_shuffles {α : Type} (l r : List α) : l++r∈shuffles l r := by
  induction l with
  | nil => simp [shuffles]
  | cons a l ih =>
    cases r with
    | nil => simp [shuffles]
    | cons b r =>
      rw [shuffles,List.cons_append]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem choose_mem_shuffles {α : Type} (fs : List Bool) (l r : List α) :
    chooseShuffle fs l r∈shuffles l r := by
  induction fs generalizing l r with
  | nil => exact append_mem_shuffles l r
  | cons flag fs ih =>
    cases l with
    | nil =>
      cases r with
      | nil => cases flag <;> simp [chooseShuffle,shuffles]
      | cons b r =>
        cases flag
        · have hh := ih [] r
          have he : chooseShuffle fs [] r=r := by simpa [shuffles] using hh
          simp [chooseShuffle,shuffles,he]
        · simp [chooseShuffle,shuffles]
    | cons a l =>
      cases r with
      | nil =>
        cases flag
        · exact append_mem_shuffles _ _
        · have hh := ih l []
          have hsh : shuffles l []=[l] := by cases l <;> simp [shuffles]
          rw [hsh,List.mem_singleton] at hh
          have he : chooseShuffle fs l []=l := hh
          simp [chooseShuffle,shuffles,he]
      | cons b r =>
        rw [shuffles]
        cases flag
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _ _,rfl⟩)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih _ _,rfl⟩)

def chosen (m : ℕ) (f g : List Bool) :=
  [BExpr m,BExpr m]++chooseShuffle g (highChain m) (chooseShuffle f [special m] (rightChain m))

theorem chosen_perm (m : ℕ) (hm : 1 ≤ m) (f g : List Bool) :
    (chosen m f g).Perm (raw m) := by
  apply compact_perm m hm
  exact List.mem_flatMap.mpr ⟨_,choose_mem_shuffles f _ _,List.mem_map.mpr ⟨_,choose_mem_shuffles g _ _,rfl⟩⟩

end Kaprekar

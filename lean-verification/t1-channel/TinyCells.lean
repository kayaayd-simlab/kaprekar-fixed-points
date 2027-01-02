import CompactCells
namespace Kaprekar
open KaprekarProjection

def adjRows {d : ℕ} (l : List (Expr d)) : List (Expr d) := List.zipWith sub l l.tail

theorem adjRows_subset {d : ℕ} (l : List (Expr d)) : ∀ e∈adjRows l,e∈pairRows l := by
  induction l with
  | nil => simp [adjRows]
  | cons a r ih =>
    cases r with
    | nil => simp [adjRows]
    | cons b r =>
      intro e he
      simp only [adjRows,List.tail_cons,List.zipWith_cons_cons,List.mem_cons] at he
      rw [pairRows,List.mem_append]
      rcases he with rfl|he
      · exact Or.inl (List.mem_map.mpr ⟨b,by simp,rfl⟩)
      · exact Or.inr (ih e (by simpa [adjRows] using he))

def tinyBoundRows (m : ℕ) : List (Expr (m+1)) :=
  [sub (bExpr m) (lit (m+1) 2)] ++
    ((dExpr m).reverse.take 1).map (fun e=>sub e (lit (m+1) 1)) ++
    ((dExpr m).take 1).map (fun e=>sub (BExpr m) e) ++
    adjRows (dExpr m)

def tinyCell (m : ℕ) (s : List (Expr (m+1))) : Cell (m+1) :=
  ⟨(orderCell m s).eqs,tinyBoundRows m++adjRows s⟩

theorem tinyBound_subset (m : ℕ) : ∀ e∈tinyBoundRows m,e∈boundRows m := by
  intro e he
  simp only [tinyBoundRows,boundRows,List.mem_append] at he ⊢
  rcases he with ((h|h)|h)|h
  · exact Or.inl (Or.inl (Or.inl h))
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have hh := List.mem_of_mem_take ha
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨a,by simpa using hh,rfl⟩)))
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨a,List.mem_of_mem_take ha,rfl⟩))
  · exact Or.inr (adjRows_subset _ e h)

theorem tiny_sound (m : ℕ) (s : List (Expr (m+1))) (x : Fin (m+1)→ℕ)
    (h : cellSat (orderCell m s) x) : cellSat (tinyCell m s) x := by
  refine ⟨h.1,?_⟩
  intro e he
  change e∈tinyBoundRows m++adjRows s at he
  rcases List.mem_append.mp he with he|he
  · exact h.2 _ (List.mem_append_left _ (tinyBound_subset _ _ he))
  · exact h.2 _ (List.mem_append_right _ (adjRows_subset _ _ he))

end Kaprekar
#print axioms Kaprekar.tiny_sound

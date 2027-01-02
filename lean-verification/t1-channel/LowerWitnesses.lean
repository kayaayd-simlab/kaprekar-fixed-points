import ChosenCells
namespace Kaprekar
open KaprekarProjection
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def witness_two : List (Expr 3) := [(BExpr 2),(BExpr 2),(var (0 : Fin 3)),(sub (bExpr 2) (var (0 : Fin 3))),(sub (var (1 : Fin 3)) (lit 3 1)),(sub (BExpr 2) (var (1 : Fin 3)))]
theorem witness_two_perm : (witness_two).Perm (raw 2) := by
  change (chosen 2 [true,false] [true,false,true,false]).Perm (raw 2)
  exact chosen_perm 2 (by decide) _ _
theorem witness_two_base (j : ℕ) : (2*j + 2)∈baseSet 2 := by
  let x : Fin 3→ℕ := ![j + 1,j + 1,2*j + 2]
  have hA : admissible (x (Fin.last 2)) 2 (dValues 2 x) := by
    change admissible (2*j + 2) 2 [j + 1,j + 1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]
    omega
  have hx0 : x (0:Fin 3)=j + 1 := by rfl
  have hx1 : x (1:Fin 3)=j + 1 := by rfl
  have hx2 : x (2:Fin 3)=2*j + 2 := by rfl
  have hEval : witness_two.map (fun e=>eval e x)=[((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [witness_two,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 2=(2:Fin 3) from rfl,hx0,hx1,hx2]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    omega
  have hlen : witness_two.length=2*2+2 := by decide
  rw [fixed_iff_borrow,matching_iff_cells 2 _ (by decide)]
  refine ⟨witness_two,witness_two_perm,x,(orderCell_ok 2 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 2 x=[(j + 1 : ℕ),(j + 1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons]
    omega
def witness_three : List (Expr 4) := [(BExpr 3),(BExpr 3),(var (0 : Fin 4)),(var (1 : Fin 4)),(sub (BExpr 3) (var (2 : Fin 4))),(sub (bExpr 3) (var (0 : Fin 4))),(sub (BExpr 3) (var (1 : Fin 4))),(sub (var (2 : Fin 4)) (lit 4 1))]
theorem witness_three_perm : (witness_three).Perm (raw 3) := by
  change (chosen 3 [false,true,false] [true,true,false,false,false,true]).Perm (raw 3)
  exact chosen_perm 3 (by decide) _ _
theorem witness_three_base (j : ℕ) : (3*j+3)∈baseSet 3 := by
  let x : Fin 4→ℕ := ![2*j+2,2*j+1,j+1,3*j+3]
  have hA : admissible (x (Fin.last 3)) 3 (dValues 3 x) := by
    change admissible (3*j+3) 3 [2*j+2,2*j+1,j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]
    omega
  have hx0 : x (0:Fin 4)=2*j+2 := by rfl
  have hx1 : x (1:Fin 4)=2*j+1 := by rfl
  have hx2 : x (2:Fin 4)=j+1 := by rfl
  have hx3 : x (3:Fin 4)=3*j+3 := by rfl
  have hEval : witness_three.map (fun e=>eval e x)=[((3:ℤ)*(j:ℤ)+(2:ℤ)),((3:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [witness_three,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 3=(3:Fin 4) from rfl,hx0,hx1,hx2,hx3]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    omega
  have hlen : witness_three.length=2*3+2 := by decide
  rw [fixed_iff_borrow,matching_iff_cells 3 _ (by decide)]
  refine ⟨witness_three,witness_three_perm,x,(orderCell_ok 3 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 3 x=[(2*j+2 : ℕ),(2*j+1 : ℕ),(j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons]
    omega
def witness_four : List (Expr 5) := [(BExpr 4),(BExpr 4),(var (0 : Fin 5)),(var (1 : Fin 5)),(sub (BExpr 4) (var (3 : Fin 5))),(sub (BExpr 4) (var (2 : Fin 5))),(var (2 : Fin 5)),(sub (bExpr 4) (var (0 : Fin 5))),(sub (var (3 : Fin 5)) (lit 5 1)),(sub (BExpr 4) (var (1 : Fin 5)))]
theorem witness_four_perm : (witness_four).Perm (raw 4) := by
  change (chosen 4 [false,false,true,false] [true,true,false,false,true,false,true,false]).Perm (raw 4)
  exact chosen_perm 4 (by decide) _ _
theorem witness_four_base (j : ℕ) : (3*j+3)∈baseSet 4 := by
  let x : Fin 5→ℕ := ![2*j+2,2*j+2,j+1,j+1,3*j+3]
  have hA : admissible (x (Fin.last 4)) 4 (dValues 4 x) := by
    change admissible (3*j+3) 4 [2*j+2,2*j+2,j+1,j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]
    omega
  have hx0 : x (0:Fin 5)=2*j+2 := by rfl
  have hx1 : x (1:Fin 5)=2*j+2 := by rfl
  have hx2 : x (2:Fin 5)=j+1 := by rfl
  have hx3 : x (3:Fin 5)=j+1 := by rfl
  have hx4 : x (4:Fin 5)=3*j+3 := by rfl
  have hEval : witness_four.map (fun e=>eval e x)=[((3:ℤ)*(j:ℤ)+(2:ℤ)),((3:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [witness_four,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 4=(4:Fin 5) from rfl,hx0,hx1,hx2,hx3,hx4]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    omega
  have hlen : witness_four.length=2*4+2 := by decide
  rw [fixed_iff_borrow,matching_iff_cells 4 _ (by decide)]
  refine ⟨witness_four,witness_four_perm,x,(orderCell_ok 4 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 4 x=[(2*j+2 : ℕ),(2*j+2 : ℕ),(j+1 : ℕ),(j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons]
    omega
def witness_six : List (Expr 7) := [(BExpr 6),(BExpr 6),(var (0 : Fin 7)),(var (1 : Fin 7)),(sub (BExpr 6) (var (5 : Fin 7))),(sub (BExpr 6) (var (4 : Fin 7))),(var (2 : Fin 7)),(sub (BExpr 6) (var (3 : Fin 7))),(var (3 : Fin 7)),(sub (BExpr 6) (var (2 : Fin 7))),(var (4 : Fin 7)),(sub (bExpr 6) (var (0 : Fin 7))),(sub (BExpr 6) (var (1 : Fin 7))),(sub (var (5 : Fin 7)) (lit 7 1))]
theorem witness_six_perm : (witness_six).Perm (raw 6) := by
  change (chosen 6 [false,false,false,false,true,false] [true,true,false,false,true,false,true,false,true,false,false,true]).Perm (raw 6)
  exact chosen_perm 6 (by decide) _ _
theorem witness_six_base (e f : ℕ) : (5*e+4*f+4)∈baseSet 6 := by
  let x : Fin 7→ℕ := ![4*e+3*f+3,4*e+3*f+2,3*e+2*f+2,2*e+2*f+1,2*e+f+1,e+f+1,5*e+4*f+4]
  have hA : admissible (x (Fin.last 6)) 6 (dValues 6 x) := by
    change admissible (5*e+4*f+4) 6 [4*e+3*f+3,4*e+3*f+2,3*e+2*f+2,2*e+2*f+1,2*e+f+1,e+f+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]
    omega
  have hx0 : x (0:Fin 7)=4*e+3*f+3 := by rfl
  have hx1 : x (1:Fin 7)=4*e+3*f+2 := by rfl
  have hx2 : x (2:Fin 7)=3*e+2*f+2 := by rfl
  have hx3 : x (3:Fin 7)=2*e+2*f+1 := by rfl
  have hx4 : x (4:Fin 7)=2*e+f+1 := by rfl
  have hx5 : x (5:Fin 7)=e+f+1 := by rfl
  have hx6 : x (6:Fin 7)=5*e+4*f+4 := by rfl
  have hEval : witness_six.map (fun e=>eval e x)=[((5:ℤ)*(e:ℤ)+(4:ℤ)*(f:ℤ)+(3:ℤ)),((5:ℤ)*(e:ℤ)+(4:ℤ)*(f:ℤ)+(3:ℤ)),((4:ℤ)*(e:ℤ)+(3:ℤ)*(f:ℤ)+(3:ℤ)),((4:ℤ)*(e:ℤ)+(3:ℤ)*(f:ℤ)+(2:ℤ)),((4:ℤ)*(e:ℤ)+(3:ℤ)*(f:ℤ)+(2:ℤ)),((3:ℤ)*(e:ℤ)+(3:ℤ)*(f:ℤ)+(2:ℤ)),((3:ℤ)*(e:ℤ)+(2:ℤ)*(f:ℤ)+(2:ℤ)),((3:ℤ)*(e:ℤ)+(2:ℤ)*(f:ℤ)+(2:ℤ)),((2:ℤ)*(e:ℤ)+(2:ℤ)*(f:ℤ)+(1:ℤ)),((2:ℤ)*(e:ℤ)+(2:ℤ)*(f:ℤ)+(1:ℤ)),((2:ℤ)*(e:ℤ)+(1:ℤ)*(f:ℤ)+(1:ℤ)),((1:ℤ)*(e:ℤ)+(1:ℤ)*(f:ℤ)+(1:ℤ)),((1:ℤ)*(e:ℤ)+(1:ℤ)*(f:ℤ)+(1:ℤ)),((1:ℤ)*(e:ℤ)+(1:ℤ)*(f:ℤ)+(0:ℤ))] := by
    simp only [witness_six,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 6=(6:Fin 7) from rfl,hx0,hx1,hx2,hx3,hx4,hx5,hx6]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    omega
  have hlen : witness_six.length=2*6+2 := by decide
  rw [fixed_iff_borrow,matching_iff_cells 6 _ (by decide)]
  refine ⟨witness_six,witness_six_perm,x,(orderCell_ok 6 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 6 x=[(4*e+3*f+3 : ℕ),(4*e+3*f+2 : ℕ),(3*e+2*f+2 : ℕ),(2*e+2*f+1 : ℕ),(2*e+f+1 : ℕ),(e+f+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons]
    omega
def witness_sevenA : List (Expr 8) := [(BExpr 7),(BExpr 7),(var (0 : Fin 8)),(var (1 : Fin 8)),(sub (BExpr 7) (var (6 : Fin 8))),(sub (BExpr 7) (var (5 : Fin 8))),(var (2 : Fin 8)),(var (3 : Fin 8)),(sub (BExpr 7) (var (4 : Fin 8))),(var (4 : Fin 8)),(sub (BExpr 7) (var (3 : Fin 8))),(sub (BExpr 7) (var (2 : Fin 8))),(var (5 : Fin 8)),(sub (bExpr 7) (var (0 : Fin 8))),(sub (var (6 : Fin 8)) (lit 8 1)),(sub (BExpr 7) (var (1 : Fin 8)))]
theorem witness_sevenA_perm : (witness_sevenA).Perm (raw 7) := by
  change (chosen 7 [false,false,false,false,false,true,false] [true,true,false,false,true,true,false,true,false,false,true,false,true,false]).Perm (raw 7)
  exact chosen_perm 7 (by decide) _ _
theorem witness_sevenA_base (j : ℕ) : (11*j+4)∈baseSet 7 := by
  let x : Fin 8→ℕ := ![9*j+3,9*j+3,7*j+2,6*j+2,5*j+1,3*j+1,2*j+1,11*j+4]
  have hA : admissible (x (Fin.last 7)) 7 (dValues 7 x) := by
    change admissible (11*j+4) 7 [9*j+3,9*j+3,7*j+2,6*j+2,5*j+1,3*j+1,2*j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]
    omega
  have hx0 : x (0:Fin 8)=9*j+3 := by rfl
  have hx1 : x (1:Fin 8)=9*j+3 := by rfl
  have hx2 : x (2:Fin 8)=7*j+2 := by rfl
  have hx3 : x (3:Fin 8)=6*j+2 := by rfl
  have hx4 : x (4:Fin 8)=5*j+1 := by rfl
  have hx5 : x (5:Fin 8)=3*j+1 := by rfl
  have hx6 : x (6:Fin 8)=2*j+1 := by rfl
  have hx7 : x (7:Fin 8)=11*j+4 := by rfl
  have hEval : witness_sevenA.map (fun e=>eval e x)=[((11:ℤ)*(j:ℤ)+(3:ℤ)),((11:ℤ)*(j:ℤ)+(3:ℤ)),((9:ℤ)*(j:ℤ)+(3:ℤ)),((9:ℤ)*(j:ℤ)+(3:ℤ)),((9:ℤ)*(j:ℤ)+(2:ℤ)),((8:ℤ)*(j:ℤ)+(2:ℤ)),((7:ℤ)*(j:ℤ)+(2:ℤ)),((6:ℤ)*(j:ℤ)+(2:ℤ)),((6:ℤ)*(j:ℤ)+(2:ℤ)),((5:ℤ)*(j:ℤ)+(1:ℤ)),((5:ℤ)*(j:ℤ)+(1:ℤ)),((4:ℤ)*(j:ℤ)+(1:ℤ)),((3:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(0:ℤ)),((2:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [witness_sevenA,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 7=(7:Fin 8) from rfl,hx0,hx1,hx2,hx3,hx4,hx5,hx6,hx7]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    omega
  have hlen : witness_sevenA.length=2*7+2 := by decide
  rw [fixed_iff_borrow,matching_iff_cells 7 _ (by decide)]
  refine ⟨witness_sevenA,witness_sevenA_perm,x,(orderCell_ok 7 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 7 x=[(9*j+3 : ℕ),(9*j+3 : ℕ),(7*j+2 : ℕ),(6*j+2 : ℕ),(5*j+1 : ℕ),(3*j+1 : ℕ),(2*j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons]
    omega
def witness_sevenB : List (Expr 8) := [(BExpr 7),(BExpr 7),(var (0 : Fin 8)),(var (1 : Fin 8)),(sub (BExpr 7) (var (6 : Fin 8))),(sub (BExpr 7) (var (5 : Fin 8))),(var (2 : Fin 8)),(var (3 : Fin 8)),(sub (BExpr 7) (var (4 : Fin 8))),(var (4 : Fin 8)),(sub (BExpr 7) (var (3 : Fin 8))),(sub (BExpr 7) (var (2 : Fin 8))),(var (5 : Fin 8)),(sub (bExpr 7) (var (0 : Fin 8))),(sub (BExpr 7) (var (1 : Fin 8))),(sub (var (6 : Fin 8)) (lit 8 1))]
theorem witness_sevenB_perm : (witness_sevenB).Perm (raw 7) := by
  change (chosen 7 [false,false,false,false,false,true,false] [true,true,false,false,true,true,false,true,false,false,true,false,false,true]).Perm (raw 7)
  exact chosen_perm 7 (by decide) _ _
theorem witness_sevenB_base (j : ℕ) : (11*j+5)∈baseSet 7 := by
  let x : Fin 8→ℕ := ![9*j+4,9*j+3,7*j+3,6*j+2,5*j+2,3*j+1,2*j+1,11*j+5]
  have hA : admissible (x (Fin.last 7)) 7 (dValues 7 x) := by
    change admissible (11*j+5) 7 [9*j+4,9*j+3,7*j+3,6*j+2,5*j+2,3*j+1,2*j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons]
    omega
  have hx0 : x (0:Fin 8)=9*j+4 := by rfl
  have hx1 : x (1:Fin 8)=9*j+3 := by rfl
  have hx2 : x (2:Fin 8)=7*j+3 := by rfl
  have hx3 : x (3:Fin 8)=6*j+2 := by rfl
  have hx4 : x (4:Fin 8)=5*j+2 := by rfl
  have hx5 : x (5:Fin 8)=3*j+1 := by rfl
  have hx6 : x (6:Fin 8)=2*j+1 := by rfl
  have hx7 : x (7:Fin 8)=11*j+5 := by rfl
  have hEval : witness_sevenB.map (fun e=>eval e x)=[((11:ℤ)*(j:ℤ)+(4:ℤ)),((11:ℤ)*(j:ℤ)+(4:ℤ)),((9:ℤ)*(j:ℤ)+(4:ℤ)),((9:ℤ)*(j:ℤ)+(3:ℤ)),((9:ℤ)*(j:ℤ)+(3:ℤ)),((8:ℤ)*(j:ℤ)+(3:ℤ)),((7:ℤ)*(j:ℤ)+(3:ℤ)),((6:ℤ)*(j:ℤ)+(2:ℤ)),((6:ℤ)*(j:ℤ)+(2:ℤ)),((5:ℤ)*(j:ℤ)+(2:ℤ)),((5:ℤ)*(j:ℤ)+(2:ℤ)),((4:ℤ)*(j:ℤ)+(1:ℤ)),((3:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [witness_sevenB,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 7=(7:Fin 8) from rfl,hx0,hx1,hx2,hx3,hx4,hx5,hx6,hx7]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    omega
  have hlen : witness_sevenB.length=2*7+2 := by decide
  rw [fixed_iff_borrow,matching_iff_cells 7 _ (by decide)]
  refine ⟨witness_sevenB,witness_sevenB_perm,x,(orderCell_ok 7 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 7 x=[(9*j+4 : ℕ),(9*j+3 : ℕ),(7*j+3 : ℕ),(6*j+2 : ℕ),(5*j+2 : ℕ),(3*j+1 : ℕ),(2*j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons]
    omega
end Kaprekar

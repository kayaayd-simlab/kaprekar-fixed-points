import TenCells
import TenAll
import ChosenCells
namespace Kaprekar
open KaprekarProjection
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def chosenT (m t : ℕ) (f g : List Bool) :=
  List.replicate (2*t) (BExpr m)++chooseShuffle g (highChain m) (chooseShuffle f [special m] (rightChain m))
theorem chosenT_perm (m t : ℕ) (hm : 1 ≤ m) (f g : List Bool) : (chosenT m t f g).Perm (rawT m t) := by
  apply compactT_perm m t hm
  exact List.mem_flatMap.mpr ⟨_,choose_mem_shuffles f _ _,List.mem_map.mpr ⟨_,choose_mem_shuffles g _ _,rfl⟩⟩
def w3_3 : List (Expr 5) := [(BExpr 4),(BExpr 4),(var (0 : Fin 5)),(var (1 : Fin 5)),(sub (BExpr 4) (var (3 : Fin 5))),(sub (BExpr 4) (var (2 : Fin 5))),(var (2 : Fin 5)),(sub (bExpr 4) (var (0 : Fin 5))),(sub (var (3 : Fin 5)) (lit 5 1)),(sub (BExpr 4) (var (1 : Fin 5)))]
theorem w3_3_perm : (w3_3).Perm (rawT 4 1) := by
  change (chosenT 4 1 [false,false,true,false] [true,true,false,false,true,false,true,false]).Perm (rawT 4 1)
  exact chosenT_perm 4 1 (by decide) _ _
theorem w3_3_base (j : ℕ) : (3*j+3)∈baseTen := by
  let x : Fin 5→ℕ := ![2*j+2,2*j+2,1*j+1,1*j+1,3*j+3]
  have hA : admissible (x (Fin.last 4)) 4 (dValues 4 x) := by
    change admissible (3*j+3) 4 [2*j+2,2*j+2,1*j+1,1*j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 5)=2*j+2 := by rfl
  have hx1 : x (1:Fin 5)=2*j+2 := by rfl
  have hx2 : x (2:Fin 5)=1*j+1 := by rfl
  have hx3 : x (3:Fin 5)=1*j+1 := by rfl
  have hx4 : x (4:Fin 5)=3*j+3 := by rfl
  have hEval : w3_3.map (fun e=>eval e x)=[((3:ℤ)*(j:ℤ)+(2:ℤ)),((3:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((2:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(1:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [w3_3,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 4=(4:Fin 5) from rfl,hx0,hx1,hx2,hx3,hx4]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w3_3.length=2*(4+1) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨4,by decide,by decide,?_⟩
  change matchingT (3*j+3) 4 1
  rw [matchingT_iff_cells 4 1 _ (by decide)]
  refine ⟨w3_3,w3_3_perm,x,(orderCellT_ok 4 1 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 4 x=[(2*j+2 : ℕ),(2*j+2 : ℕ),(1*j+1 : ℕ),(1*j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w15_10 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(sub (BExpr 5) (var (3 : Fin 6))),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(var (0 : Fin 6)),(sub (bExpr 5) (var (0 : Fin 6))),(var (1 : Fin 6)),(var (2 : Fin 6)),(var (3 : Fin 6)),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w15_10_perm : (w15_10).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,false,false,false,true,false,true,true,true,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w15_10_base (j : ℕ) : (15*j+10)∈baseTen := by
  let x : Fin 6→ℕ := ![9*j+6,5*j+3,5*j+3,5*j+3,3*j+2,15*j+10]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (15*j+10) 5 [9*j+6,5*j+3,5*j+3,5*j+3,3*j+2]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=9*j+6 := by rfl
  have hx1 : x (1:Fin 6)=5*j+3 := by rfl
  have hx2 : x (2:Fin 6)=5*j+3 := by rfl
  have hx3 : x (3:Fin 6)=5*j+3 := by rfl
  have hx4 : x (4:Fin 6)=3*j+2 := by rfl
  have hx5 : x (5:Fin 6)=15*j+10 := by rfl
  have hEval : w15_10.map (fun e=>eval e x)=[((12:ℤ)*(j:ℤ)+(7:ℤ)),((10:ℤ)*(j:ℤ)+(6:ℤ)),((10:ℤ)*(j:ℤ)+(6:ℤ)),((10:ℤ)*(j:ℤ)+(6:ℤ)),((9:ℤ)*(j:ℤ)+(6:ℤ)),((6:ℤ)*(j:ℤ)+(4:ℤ)),((5:ℤ)*(j:ℤ)+(3:ℤ)),((5:ℤ)*(j:ℤ)+(3:ℤ)),((5:ℤ)*(j:ℤ)+(3:ℤ)),((3:ℤ)*(j:ℤ)+(1:ℤ))] := by
    simp only [w15_10,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w15_10.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (15*j+10) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w15_10,w15_10_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(9*j+6 : ℕ),(5*j+3 : ℕ),(5*j+3 : ℕ),(5*j+3 : ℕ),(3*j+2 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w21_13 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(var (0 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(var (1 : Fin 6)),(var (2 : Fin 6)),(var (3 : Fin 6)),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w21_13_perm : (w21_13).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,true,false,false,false,true,true,true,false,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w21_13_base (j : ℕ) : (21*j+13)∈baseTen := by
  let x : Fin 6→ℕ := ![15*j+9,9*j+5,7*j+4,7*j+4,3*j+2,21*j+13]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (21*j+13) 5 [15*j+9,9*j+5,7*j+4,7*j+4,3*j+2]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=15*j+9 := by rfl
  have hx1 : x (1:Fin 6)=9*j+5 := by rfl
  have hx2 : x (2:Fin 6)=7*j+4 := by rfl
  have hx3 : x (3:Fin 6)=7*j+4 := by rfl
  have hx4 : x (4:Fin 6)=3*j+2 := by rfl
  have hx5 : x (5:Fin 6)=21*j+13 := by rfl
  have hEval : w21_13.map (fun e=>eval e x)=[((18:ℤ)*(j:ℤ)+(10:ℤ)),((15:ℤ)*(j:ℤ)+(9:ℤ)),((14:ℤ)*(j:ℤ)+(8:ℤ)),((14:ℤ)*(j:ℤ)+(8:ℤ)),((12:ℤ)*(j:ℤ)+(7:ℤ)),((9:ℤ)*(j:ℤ)+(5:ℤ)),((7:ℤ)*(j:ℤ)+(4:ℤ)),((7:ℤ)*(j:ℤ)+(4:ℤ)),((6:ℤ)*(j:ℤ)+(4:ℤ)),((3:ℤ)*(j:ℤ)+(1:ℤ))] := by
    simp only [w21_13,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w21_13.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (21*j+13) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w21_13,w21_13_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(15*j+9 : ℕ),(9*j+5 : ℕ),(7*j+4 : ℕ),(7*j+4 : ℕ),(3*j+2 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w31_18 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(sub (BExpr 5) (var (3 : Fin 6))),(var (0 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(var (1 : Fin 6)),(var (2 : Fin 6)),(sub (bExpr 5) (var (0 : Fin 6))),(var (3 : Fin 6)),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w31_18_perm : (w31_18).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,false,true,false,false,true,true,false,true,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w31_18_base (j : ℕ) : (31*j+18)∈baseTen := by
  let x : Fin 6→ℕ := ![21*j+12,13*j+7,11*j+6,9*j+5,5*j+3,31*j+18]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (31*j+18) 5 [21*j+12,13*j+7,11*j+6,9*j+5,5*j+3]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=21*j+12 := by rfl
  have hx1 : x (1:Fin 6)=13*j+7 := by rfl
  have hx2 : x (2:Fin 6)=11*j+6 := by rfl
  have hx3 : x (3:Fin 6)=9*j+5 := by rfl
  have hx4 : x (4:Fin 6)=5*j+3 := by rfl
  have hx5 : x (5:Fin 6)=31*j+18 := by rfl
  have hEval : w31_18.map (fun e=>eval e x)=[((26:ℤ)*(j:ℤ)+(14:ℤ)),((22:ℤ)*(j:ℤ)+(12:ℤ)),((21:ℤ)*(j:ℤ)+(12:ℤ)),((20:ℤ)*(j:ℤ)+(11:ℤ)),((18:ℤ)*(j:ℤ)+(10:ℤ)),((13:ℤ)*(j:ℤ)+(7:ℤ)),((11:ℤ)*(j:ℤ)+(6:ℤ)),((10:ℤ)*(j:ℤ)+(6:ℤ)),((9:ℤ)*(j:ℤ)+(5:ℤ)),((5:ℤ)*(j:ℤ)+(2:ℤ))] := by
    simp only [w31_18,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w31_18.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (31*j+18) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w31_18,w31_18_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(21*j+12 : ℕ),(13*j+7 : ℕ),(11*j+6 : ℕ),(9*j+5 : ℕ),(5*j+3 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w31_19 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(var (0 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(var (1 : Fin 6)),(var (2 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(var (3 : Fin 6)),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w31_19_perm : (w31_19).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,true,false,true,true,false,false,true,false,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w31_19_base (j : ℕ) : (31*j+19)∈baseTen := by
  let x : Fin 6→ℕ := ![25*j+15,19*j+11,17*j+10,7*j+4,3*j+2,31*j+19]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (31*j+19) 5 [25*j+15,19*j+11,17*j+10,7*j+4,3*j+2]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=25*j+15 := by rfl
  have hx1 : x (1:Fin 6)=19*j+11 := by rfl
  have hx2 : x (2:Fin 6)=17*j+10 := by rfl
  have hx3 : x (3:Fin 6)=7*j+4 := by rfl
  have hx4 : x (4:Fin 6)=3*j+2 := by rfl
  have hx5 : x (5:Fin 6)=31*j+19 := by rfl
  have hEval : w31_19.map (fun e=>eval e x)=[((28:ℤ)*(j:ℤ)+(16:ℤ)),((25:ℤ)*(j:ℤ)+(15:ℤ)),((24:ℤ)*(j:ℤ)+(14:ℤ)),((19:ℤ)*(j:ℤ)+(11:ℤ)),((17:ℤ)*(j:ℤ)+(10:ℤ)),((14:ℤ)*(j:ℤ)+(8:ℤ)),((12:ℤ)*(j:ℤ)+(7:ℤ)),((7:ℤ)*(j:ℤ)+(4:ℤ)),((6:ℤ)*(j:ℤ)+(4:ℤ)),((3:ℤ)*(j:ℤ)+(1:ℤ))] := by
    simp only [w31_19,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w31_19.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (31*j+19) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w31_19,w31_19_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(25*j+15 : ℕ),(19*j+11 : ℕ),(17*j+10 : ℕ),(7*j+4 : ℕ),(3*j+2 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w31_24 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(var (0 : Fin 6)),(var (1 : Fin 6)),(var (2 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(var (3 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w31_24_perm : (w31_24).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,true,true,true,false,true,false,false,false,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w31_24_base (j : ℕ) : (31*j+24)∈baseTen := by
  let x : Fin 6→ℕ := ![29*j+22,27*j+20,23*j+17,15*j+11,1*j+1,31*j+24]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (31*j+24) 5 [29*j+22,27*j+20,23*j+17,15*j+11,1*j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=29*j+22 := by rfl
  have hx1 : x (1:Fin 6)=27*j+20 := by rfl
  have hx2 : x (2:Fin 6)=23*j+17 := by rfl
  have hx3 : x (3:Fin 6)=15*j+11 := by rfl
  have hx4 : x (4:Fin 6)=1*j+1 := by rfl
  have hx5 : x (5:Fin 6)=31*j+24 := by rfl
  have hEval : w31_24.map (fun e=>eval e x)=[((30:ℤ)*(j:ℤ)+(22:ℤ)),((29:ℤ)*(j:ℤ)+(22:ℤ)),((27:ℤ)*(j:ℤ)+(20:ℤ)),((23:ℤ)*(j:ℤ)+(17:ℤ)),((16:ℤ)*(j:ℤ)+(12:ℤ)),((15:ℤ)*(j:ℤ)+(11:ℤ)),((8:ℤ)*(j:ℤ)+(6:ℤ)),((4:ℤ)*(j:ℤ)+(3:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [w31_24,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w31_24.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (31*j+24) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w31_24,w31_24_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(29*j+22 : ℕ),(27*j+20 : ℕ),(23*j+17 : ℕ),(15*j+11 : ℕ),(1*j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w33_26 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(var (0 : Fin 6)),(var (1 : Fin 6)),(var (2 : Fin 6)),(var (3 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w33_26_perm : (w33_26).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,true,true,true,true,false,false,false,false,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w33_26_base (j : ℕ) : (33*j+26)∈baseTen := by
  let x : Fin 6→ℕ := ![31*j+24,29*j+22,25*j+19,17*j+13,1*j+1,33*j+26]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (33*j+26) 5 [31*j+24,29*j+22,25*j+19,17*j+13,1*j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=31*j+24 := by rfl
  have hx1 : x (1:Fin 6)=29*j+22 := by rfl
  have hx2 : x (2:Fin 6)=25*j+19 := by rfl
  have hx3 : x (3:Fin 6)=17*j+13 := by rfl
  have hx4 : x (4:Fin 6)=1*j+1 := by rfl
  have hx5 : x (5:Fin 6)=33*j+26 := by rfl
  have hEval : w33_26.map (fun e=>eval e x)=[((32:ℤ)*(j:ℤ)+(24:ℤ)),((31:ℤ)*(j:ℤ)+(24:ℤ)),((29:ℤ)*(j:ℤ)+(22:ℤ)),((25:ℤ)*(j:ℤ)+(19:ℤ)),((17:ℤ)*(j:ℤ)+(13:ℤ)),((16:ℤ)*(j:ℤ)+(12:ℤ)),((8:ℤ)*(j:ℤ)+(6:ℤ)),((4:ℤ)*(j:ℤ)+(3:ℤ)),((2:ℤ)*(j:ℤ)+(2:ℤ)),((1:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [w33_26,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w33_26.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (33*j+26) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w33_26,w33_26_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(31*j+24 : ℕ),(29*j+22 : ℕ),(25*j+19 : ℕ),(17*j+13 : ℕ),(1*j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w35_6 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(sub (BExpr 5) (var (3 : Fin 6))),(var (0 : Fin 6)),(var (1 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(var (2 : Fin 6)),(sub (BExpr 5) (var (1 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(var (3 : Fin 6)),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w35_6_perm : (w35_6).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,false,true,true,false,true,false,false,true,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w35_6_base (j : ℕ) : (35*j+6)∈baseTen := by
  let x : Fin 6→ℕ := ![25*j+4,21*j+3,15*j+2,7*j+1,5*j+1,35*j+6]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (35*j+6) 5 [25*j+4,21*j+3,15*j+2,7*j+1,5*j+1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=25*j+4 := by rfl
  have hx1 : x (1:Fin 6)=21*j+3 := by rfl
  have hx2 : x (2:Fin 6)=15*j+2 := by rfl
  have hx3 : x (3:Fin 6)=7*j+1 := by rfl
  have hx4 : x (4:Fin 6)=5*j+1 := by rfl
  have hx5 : x (5:Fin 6)=35*j+6 := by rfl
  have hEval : w35_6.map (fun e=>eval e x)=[((30:ℤ)*(j:ℤ)+(4:ℤ)),((28:ℤ)*(j:ℤ)+(4:ℤ)),((25:ℤ)*(j:ℤ)+(4:ℤ)),((21:ℤ)*(j:ℤ)+(3:ℤ)),((20:ℤ)*(j:ℤ)+(3:ℤ)),((15:ℤ)*(j:ℤ)+(2:ℤ)),((14:ℤ)*(j:ℤ)+(2:ℤ)),((10:ℤ)*(j:ℤ)+(2:ℤ)),((7:ℤ)*(j:ℤ)+(1:ℤ)),((5:ℤ)*(j:ℤ)+(0:ℤ))] := by
    simp only [w35_6,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w35_6.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (35*j+6) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w35_6,w35_6_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(25*j+4 : ℕ),(21*j+3 : ℕ),(15*j+2 : ℕ),(7*j+1 : ℕ),(5*j+1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w45_26 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(sub (BExpr 5) (var (3 : Fin 6))),(var (0 : Fin 6)),(var (1 : Fin 6)),(var (2 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(var (3 : Fin 6)),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w45_26_perm : (w45_26).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,false,true,true,true,false,false,false,true,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w45_26_base (j : ℕ) : (45*j+26)∈baseTen := by
  let x : Fin 6→ℕ := ![35*j+20,27*j+15,25*j+14,9*j+5,5*j+3,45*j+26]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (45*j+26) 5 [35*j+20,27*j+15,25*j+14,9*j+5,5*j+3]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=35*j+20 := by rfl
  have hx1 : x (1:Fin 6)=27*j+15 := by rfl
  have hx2 : x (2:Fin 6)=25*j+14 := by rfl
  have hx3 : x (3:Fin 6)=9*j+5 := by rfl
  have hx4 : x (4:Fin 6)=5*j+3 := by rfl
  have hx5 : x (5:Fin 6)=45*j+26 := by rfl
  have hEval : w45_26.map (fun e=>eval e x)=[((40:ℤ)*(j:ℤ)+(22:ℤ)),((36:ℤ)*(j:ℤ)+(20:ℤ)),((35:ℤ)*(j:ℤ)+(20:ℤ)),((27:ℤ)*(j:ℤ)+(15:ℤ)),((25:ℤ)*(j:ℤ)+(14:ℤ)),((20:ℤ)*(j:ℤ)+(11:ℤ)),((18:ℤ)*(j:ℤ)+(10:ℤ)),((10:ℤ)*(j:ℤ)+(6:ℤ)),((9:ℤ)*(j:ℤ)+(5:ℤ)),((5:ℤ)*(j:ℤ)+(2:ℤ))] := by
    simp only [w45_26,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w45_26.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (45*j+26) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w45_26,w45_26_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(35*j+20 : ℕ),(27*j+15 : ℕ),(25*j+14 : ℕ),(9*j+5 : ℕ),(5*j+3 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w51_28 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(sub (BExpr 5) (var (3 : Fin 6))),(sub (BExpr 5) (var (2 : Fin 6))),(var (0 : Fin 6)),(sub (BExpr 5) (var (1 : Fin 6))),(var (1 : Fin 6)),(sub (bExpr 5) (var (0 : Fin 6))),(var (2 : Fin 6)),(var (3 : Fin 6)),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w51_28_perm : (w51_28).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,false,false,true,false,true,false,true,true,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w51_28_base (j : ℕ) : (51*j+28)∈baseTen := by
  let x : Fin 6→ℕ := ![33*j+18,21*j+11,17*j+9,15*j+8,9*j+5,51*j+28]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (51*j+28) 5 [33*j+18,21*j+11,17*j+9,15*j+8,9*j+5]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=33*j+18 := by rfl
  have hx1 : x (1:Fin 6)=21*j+11 := by rfl
  have hx2 : x (2:Fin 6)=17*j+9 := by rfl
  have hx3 : x (3:Fin 6)=15*j+8 := by rfl
  have hx4 : x (4:Fin 6)=9*j+5 := by rfl
  have hx5 : x (5:Fin 6)=51*j+28 := by rfl
  have hEval : w51_28.map (fun e=>eval e x)=[((42:ℤ)*(j:ℤ)+(22:ℤ)),((36:ℤ)*(j:ℤ)+(19:ℤ)),((34:ℤ)*(j:ℤ)+(18:ℤ)),((33:ℤ)*(j:ℤ)+(18:ℤ)),((30:ℤ)*(j:ℤ)+(16:ℤ)),((21:ℤ)*(j:ℤ)+(11:ℤ)),((18:ℤ)*(j:ℤ)+(10:ℤ)),((17:ℤ)*(j:ℤ)+(9:ℤ)),((15:ℤ)*(j:ℤ)+(8:ℤ)),((9:ℤ)*(j:ℤ)+(4:ℤ))] := by
    simp only [w51_28,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w51_28.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (51*j+28) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w51_28,w51_28_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(33*j+18 : ℕ),(21*j+11 : ℕ),(17*j+9 : ℕ),(15*j+8 : ℕ),(9*j+5 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w51_31 : List (Expr 6) := [(sub (BExpr 5) (var (4 : Fin 6))),(var (0 : Fin 6)),(var (1 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(var (2 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(var (3 : Fin 6)),(sub (BExpr 5) (var (1 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w51_31_perm : (w51_31).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [false,true,true,false,true,false,true,false,false,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w51_31_base (j : ℕ) : (51*j+31)∈baseTen := by
  let x : Fin 6→ℕ := ![45*j+27,39*j+23,27*j+16,17*j+10,3*j+2,51*j+31]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (51*j+31) 5 [45*j+27,39*j+23,27*j+16,17*j+10,3*j+2]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=45*j+27 := by rfl
  have hx1 : x (1:Fin 6)=39*j+23 := by rfl
  have hx2 : x (2:Fin 6)=27*j+16 := by rfl
  have hx3 : x (3:Fin 6)=17*j+10 := by rfl
  have hx4 : x (4:Fin 6)=3*j+2 := by rfl
  have hx5 : x (5:Fin 6)=51*j+31 := by rfl
  have hEval : w51_31.map (fun e=>eval e x)=[((48:ℤ)*(j:ℤ)+(28:ℤ)),((45:ℤ)*(j:ℤ)+(27:ℤ)),((39:ℤ)*(j:ℤ)+(23:ℤ)),((34:ℤ)*(j:ℤ)+(20:ℤ)),((27:ℤ)*(j:ℤ)+(16:ℤ)),((24:ℤ)*(j:ℤ)+(14:ℤ)),((17:ℤ)*(j:ℤ)+(10:ℤ)),((12:ℤ)*(j:ℤ)+(7:ℤ)),((6:ℤ)*(j:ℤ)+(4:ℤ)),((3:ℤ)*(j:ℤ)+(1:ℤ))] := by
    simp only [w51_31,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w51_31.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (51*j+31) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w51_31,w51_31_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(45*j+27 : ℕ),(39*j+23 : ℕ),(27*j+16 : ℕ),(17*j+10 : ℕ),(3*j+2 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w0_2 : List (Expr 2) := [(BExpr 1),(BExpr 1),(BExpr 1),(BExpr 1),(BExpr 1),(BExpr 1),(BExpr 1),(BExpr 1),(sub (bExpr 1) (var (0 : Fin 2))),(sub (var (0 : Fin 2)) (lit 2 1))]
theorem w0_2_perm : (w0_2).Perm (rawT 1 4) := by
  change (chosenT 1 4 [true] [false,true]).Perm (rawT 1 4)
  exact chosenT_perm 1 4 (by decide) _ _
theorem w0_2_base (j : ℕ) : (2)∈baseTen := by
  let x : Fin 2→ℕ := ![1,2]
  have hA : admissible (x (Fin.last 1)) 1 (dValues 1 x) := by
    change admissible (2) 1 [1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 2)=1 := by rfl
  have hx1 : x (1:Fin 2)=2 := by rfl
  have hEval : w0_2.map (fun e=>eval e x)=[((1:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((0:ℤ))] := by
    simp only [w0_2,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 1=(1:Fin 2) from rfl,hx0,hx1]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w0_2.length=2*(1+4) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨1,by decide,by decide,?_⟩
  change matchingT (2) 1 4
  rw [matchingT_iff_cells 1 4 _ (by decide)]
  refine ⟨w0_2,w0_2_perm,x,(orderCellT_ok 1 4 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 1 x=[(1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w0_4 : List (Expr 5) := [(BExpr 4),(BExpr 4),(var (0 : Fin 5)),(var (1 : Fin 5)),(var (2 : Fin 5)),(sub (BExpr 4) (var (3 : Fin 5))),(sub (bExpr 4) (var (0 : Fin 5))),(sub (BExpr 4) (var (2 : Fin 5))),(sub (BExpr 4) (var (1 : Fin 5))),(sub (var (3 : Fin 5)) (lit 5 1))]
theorem w0_4_perm : (w0_4).Perm (rawT 4 1) := by
  change (chosenT 4 1 [false,true,false,false] [true,true,true,false,false,false,false,true]).Perm (rawT 4 1)
  exact chosenT_perm 4 1 (by decide) _ _
theorem w0_4_base (j : ℕ) : (4)∈baseTen := by
  let x : Fin 5→ℕ := ![3,2,2,1,4]
  have hA : admissible (x (Fin.last 4)) 4 (dValues 4 x) := by
    change admissible (4) 4 [3,2,2,1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 5)=3 := by rfl
  have hx1 : x (1:Fin 5)=2 := by rfl
  have hx2 : x (2:Fin 5)=2 := by rfl
  have hx3 : x (3:Fin 5)=1 := by rfl
  have hx4 : x (4:Fin 5)=4 := by rfl
  have hEval : w0_4.map (fun e=>eval e x)=[((3:ℤ)),((3:ℤ)),((3:ℤ)),((2:ℤ)),((2:ℤ)),((2:ℤ)),((1:ℤ)),((1:ℤ)),((1:ℤ)),((0:ℤ))] := by
    simp only [w0_4,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 4=(4:Fin 5) from rfl,hx0,hx1,hx2,hx3,hx4]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w0_4.length=2*(4+1) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨4,by decide,by decide,?_⟩
  change matchingT (4) 4 1
  rw [matchingT_iff_cells 4 1 _ (by decide)]
  refine ⟨w0_4,w0_4_perm,x,(orderCellT_ok 4 1 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 4 x=[(3 : ℕ),(2 : ℕ),(2 : ℕ),(1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w0_8 : List (Expr 6) := [(var (0 : Fin 6)),(var (1 : Fin 6)),(sub (BExpr 5) (var (4 : Fin 6))),(var (2 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(var (3 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1)),(sub (BExpr 5) (var (1 : Fin 6)))]
theorem w0_8_perm : (w0_8).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,true,false] [true,true,false,true,false,true,false,false,true,false]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w0_8_base (j : ℕ) : (8)∈baseTen := by
  let x : Fin 6→ℕ := ![7,7,5,3,1,8]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (8) 5 [7,7,5,3,1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=7 := by rfl
  have hx1 : x (1:Fin 6)=7 := by rfl
  have hx2 : x (2:Fin 6)=5 := by rfl
  have hx3 : x (3:Fin 6)=3 := by rfl
  have hx4 : x (4:Fin 6)=1 := by rfl
  have hx5 : x (5:Fin 6)=8 := by rfl
  have hEval : w0_8.map (fun e=>eval e x)=[((7:ℤ)),((7:ℤ)),((6:ℤ)),((5:ℤ)),((4:ℤ)),((3:ℤ)),((2:ℤ)),((1:ℤ)),((0:ℤ)),((0:ℤ))] := by
    simp only [w0_8,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w0_8.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (8) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w0_8,w0_8_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(7 : ℕ),(7 : ℕ),(5 : ℕ),(3 : ℕ),(1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
def w0_16 : List (Expr 6) := [(var (0 : Fin 6)),(sub (BExpr 5) (var (4 : Fin 6))),(var (1 : Fin 6)),(var (2 : Fin 6)),(sub (BExpr 5) (var (3 : Fin 6))),(var (3 : Fin 6)),(sub (BExpr 5) (var (2 : Fin 6))),(sub (BExpr 5) (var (1 : Fin 6))),(sub (bExpr 5) (var (0 : Fin 6))),(sub (var (4 : Fin 6)) (lit 6 1))]
theorem w0_16_perm : (w0_16).Perm (rawT 5 0) := by
  change (chosenT 5 0 [false,false,false,false,true] [true,false,true,true,false,true,false,false,false,true]).Perm (rawT 5 0)
  exact chosenT_perm 5 0 (by decide) _ _
theorem w0_16_base (j : ℕ) : (16)∈baseTen := by
  let x : Fin 6→ℕ := ![15,13,11,7,1,16]
  have hA : admissible (x (Fin.last 5)) 5 (dValues 5 x) := by
    change admissible (16) 5 [15,13,11,7,1]
    simp [admissible,legal,List.pairwise_cons,List.forall_mem_cons] <;> omega
  have hx0 : x (0:Fin 6)=15 := by rfl
  have hx1 : x (1:Fin 6)=13 := by rfl
  have hx2 : x (2:Fin 6)=11 := by rfl
  have hx3 : x (3:Fin 6)=7 := by rfl
  have hx4 : x (4:Fin 6)=1 := by rfl
  have hx5 : x (5:Fin 6)=16 := by rfl
  have hEval : w0_16.map (fun e=>eval e x)=[((15:ℤ)),((14:ℤ)),((13:ℤ)),((11:ℤ)),((8:ℤ)),((7:ℤ)),((4:ℤ)),((2:ℤ)),((1:ℤ)),((0:ℤ))] := by
    simp only [w0_16,List.map_cons,List.map_nil,eval_sub,eval_lit,eval_var,eval_bExpr,BExpr,show Fin.last 5=(5:Fin 6) from rfl,hx0,hx1,hx2,hx3,hx4,hx5]
    norm_num [Fin.last,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta]
    <;> omega
  have hlen : w0_16.length=2*(5+0) := by decide
  apply (baseTen_iff _).mpr
  refine ⟨5,by decide,by decide,?_⟩
  change matchingT (16) 5 0
  rw [matchingT_iff_cells 5 0 _ (by decide)]
  refine ⟨w0_16,w0_16_perm,x,(orderCellT_ok 5 0 (by decide) _ hlen x).mpr ?_,by rfl⟩
  refine ⟨hA,?_,?_⟩
  · rw [hEval]
    simp [List.pairwise_cons,List.forall_mem_cons] <;> omega
  · rw [hEval]
    have hD : dValues 5 x=[(15 : ℕ),(13 : ℕ),(11 : ℕ),(7 : ℕ),(1 : ℕ)] := by rfl
    rw [hD]
    norm_num [List.zipWith_cons_cons,List.reverse_cons,List.replicate_succ]
    <;> omega
end Kaprekar

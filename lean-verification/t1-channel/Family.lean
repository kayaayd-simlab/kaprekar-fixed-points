import Fixed
namespace Kaprekar

def vals (r c : ℕ) : List ℕ := List.ofFn (fun i : Fin r=>(r-i.1)*c)
def twice {α : Type} (l : List α) : List α := l.flatMap (fun a=>[a,a])
def famD (r c : ℕ) := twice (vals r c)
def famMinus (r c : ℕ) := (famD r c).map (fun a=>a-1)
def famTail (r c : ℕ) := (vals r c).flatMap (fun a=>[a,a,a-1,a-1])
def famS (r c : ℕ) := [(r+1)*c-1,(r+1)*c-1]++famTail r c

theorem twice_ofFn {α : Type} {n : ℕ} (f : Fin n→α) :
    twice (List.ofFn f) = List.ofFn (fun i : Fin (n*2)=>f ⟨i.1/2, by omega⟩) := by
  rw [List.ofFn_mul]
  unfold twice
  rw [List.flatMap_def]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ]
  have h0 : (i.1*2+0)/2=i.1 := by omega
  have h1 : (i.1*2+1)/2=i.1 := by omega
  simp [h0,h1]

theorem d_formula (r c : ℕ) :
    famD r c=List.ofFn (fun i : Fin (r*2)=>(r-i.1/2)*c) := by
  exact twice_ofFn _

theorem tail_formula (r c : ℕ) :
    famTail r c=List.ofFn (fun i : Fin (r*4)=>if i.1 % 4 < 2 then (r-i.1/4)*c else (r-i.1/4)*c-1) := by
  rw [List.ofFn_mul]
  unfold famTail vals
  rw [List.flatMap_def]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ]
  have h0 : (i.1*4+0)/4=i.1 := by omega
  have h1 : (i.1*4+1)/4=i.1 := by omega
  have h2 : (i.1*4+2)/4=i.1 := by omega
  have h3 : (i.1*4+3)/4=i.1 := by omega
  simp [h0,h1,h2,h3,Nat.add_mod]

def digit (r c i : ℕ) : ℕ :=
  if (i/2) % 2=0 then (r+1-i/4)*c-1 else (r-i/4)*c

theorem s_formula (r c : ℕ) :
    famS r c=List.ofFn (fun i : Fin (2+r*4)=>digit r c i.1) := by
  rw [List.ofFn_add]
  unfold famS
  congr 1
  · simp [List.ofFn_succ,digit,Fin.castAdd,Fin.succ]
  · rw [tail_formula]
    congr 1
    funext i
    simp only [Fin.natAdd,digit]
    by_cases h : i.1 % 4 < 2
    · have hodd : ¬(i.1/2+1)%2=0 := by omega
      have hh : (2+i.1)/4=i.1/4 := by omega
      simp [h,hodd,hh]
    · have heven : (i.1/2+1)%2=0 := by omega
      have hh : (2+i.1)/4=i.1/4+1 := by omega
      simp [h,heven,hh]

theorem d_admissible (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    admissible ((r+1)*c) (r*2) (famD r c) := by
  have hb : 2≤(r+1)*c := by nlinarith
  rw [d_formula]
  refine ⟨hb,by omega,by simp,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hh : i.1/2<r := by omega
    exact Nat.mul_lt_mul_of_pos_right (by omega) hc
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hh : i.1/2<r := by omega
    exact Nat.mul_pos (by omega) hc
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact Nat.mul_le_mul_right _ (by omega)

theorem tail_perm (r c : ℕ) : (famTail r c).Perm (famD r c++famMinus r c) := by
  unfold famTail famMinus famD twice
  generalize vals r c = l
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.map_append,List.map_nil]
    have h := ih
    simp only [List.cons_append] at h
    -- Bring the two minus digits of the head past the remaining ordinary digits.
    apply List.Perm.cons
    apply List.Perm.cons
    have h' := (h.cons (a-1)).cons (a-1)
    apply h'.trans
    have hswap : ([a-1,a-1]++r.flatMap (fun a=>[a,a])).Perm (r.flatMap (fun a=>[a,a])++[a-1,a-1]) := List.perm_append_comm
    exact by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        hswap.append_right ((r.flatMap (fun a=>[a,a])).map fun a=>a-1)

theorem comp_reverse (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    (famD r c).map (fun v=>(r+1)*c-1-v)=(famMinus r c).reverse := by
  unfold famMinus
  rw [d_formula]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_reverse,List.getElem_ofFn,Fin.val_mk,List.length_map,List.length_ofFn]
    have hi' : i<r*2 := by simpa using hi
    have hj' : i/2<r := by omega
    have hev : (r*2-1-i)/2=r-1-i/2 := by omega
    rw [hev]
    have ha : r-i/2+i/2=r := by omega
    have hb : r-(r-1-i/2)=i/2+1 := by omega
    rw [hb]
    have hsum : (r-i/2)*c+(i/2+1)*c=(r+1)*c := by
      rw [←Nat.add_mul]
      congr 1; omega
    have hp : 0<(i/2+1)*c := Nat.mul_pos (by omega) hc
    omega

theorem digit_sorted (r c i j : ℕ) (hc : 0 < c) (hij : i ≤ j) (hj : j<2+r*4) :
    digit r c i≥digit r c j := by
  have hi : i<2+r*4 := lt_of_le_of_lt hij hj
  have hi4 : i/4≤r := by omega
  have hj4 : j/4≤r := by omega
  have hq : i/4≤j/4 := Nat.div_le_div_right hij
  have hlow : (r-i/4)*c≤digit r c i := by
    unfold digit
    split
    · have hEq : r+1-i/4=(r-i/4)+1 := by omega
      rw [hEq,Nat.add_mul,Nat.one_mul]; omega
    · exact le_rfl
  by_cases hlt : i/4 < j/4
  · have hh : r+1-j/4≤r-i/4 := by omega
    have hh' := Nat.mul_le_mul_right c hh
    apply le_trans _ hlow
    unfold digit
    split
    · omega
    · have h' := Nat.mul_le_mul_right c (show r-j/4≤r+1-j/4 by omega)
      omega
  · have heq : i/4=j/4 := by omega
    have hpar : (i/2) % 2≠0→(j/2) % 2≠0 := by omega
    unfold digit
    by_cases h1 : (i/2) % 2=0
    · rw [if_pos h1]
      by_cases h2 : (j/2) % 2=0
      · rw [if_pos h2,heq]
      · rw [if_neg h2,heq,show r+1-j/4=(r-j/4)+1 by omega,Nat.add_mul,Nat.one_mul]
        omega
    · rw [if_neg h1,if_neg (hpar h1),heq]

theorem family_sorted (r c : ℕ) (hc : 0 < c) : (famS r c).Pairwise (· ≥ ·) := by
  rw [s_formula,List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact digit_sorted r c i j hc hij.le (by simpa using hj)

theorem digit_gap (r c i : ℕ) (hc : 0 < c) (hi : i<2*r+1) :
    digit r c i-digit r c (4*r+1-i)=(r-i/2)*c := by
  let j := 4*r+1-i
  have hi2 : i/2≤r := by omega
  have hi4 : i/4≤r := by omega
  change digit r c i-digit r c j=(r-i/2)*c
  by_cases h : (i/2) % 2=0
  · have h2 : (j/2) % 2=0 := by dsimp [j]; omega
    have h4 : j/4=r-i/4 := by dsimp [j]; omega
    have hI : i/2=2*(i/4) := by omega
    have hEq : r+1-i/4=(i/4+1)+(r-i/2) := by omega
    have hR : r+1-(r-i/4)=i/4+1 := by omega
    unfold digit
    rw [if_pos h,if_pos h2,h4,hR,hEq,Nat.add_mul]
    have hp : 0<(i/4+1)*c := Nat.mul_pos (by omega) hc
    omega
  · have h2 : (j/2) % 2≠0 := by dsimp [j]; omega
    have h4 : j/4=r-i/4-1 := by dsimp [j]; omega
    have hI : i/2=2*(i/4)+1 := by omega
    have hEq : r-i/4=(i/4+1)+(r-i/2) := by omega
    have hR : r-(r-i/4-1)=i/4+1 := by omega
    unfold digit
    rw [if_neg h,if_neg h2,h4,hR,hEq,Nat.add_mul]
    omega

theorem family_halves (r c : ℕ) (hc : 0 < c) :
    sortedHalves (famD r c) ((famS r c).take (2*r+1)) ((famS r c).drop (2*r+1)).reverse := by
  have hlen : (famS r c).length=2+r*4 := by rw [s_formula]; simp
  have hdlen : (famD r c).length=r*2 := by rw [d_formula]; simp
  refine ⟨?_,?_,?_,?_⟩
  · simp [hlen,hdlen]; omega
  · simp [hlen,hdlen]; omega
  · simp only [List.reverse_reverse,List.take_append_drop]
    exact family_sorted r c hc
  · rw [s_formula,d_formula]
    apply List.ext_getElem
    · simp [hdlen]; omega
    · intro i hi hj
      have hh : i<2*r+1 := by
        simp at hi
        omega
      simp only [List.getElem_zipWith,List.getElem_take,List.getElem_reverse,List.length_drop,List.length_ofFn,List.getElem_drop,List.getElem_ofFn,Fin.val_mk]
      have hRev : (2*r+1)+(2+r*4-(2*r+1)-1-i)=4*r+1-i := by omega
      rw [hRev]
      change digit r c i-digit r c (4*r+1-i)=_
      rw [digit_gap r c i hc hh]
      by_cases hi2 : i<r*2
      · rw [List.getElem_append_left (by simpa using hi2)]
        simp
      · have hiEq : i=r*2 := by omega
        subst i
        simp

theorem borrow_swap (b : ℕ) (d : List ℕ) (a z : ℕ) (l u : List ℕ)
    (hd : d=a::l) (hr : d.reverse=z::u)
    (ha : b-a=z) (hc : b-1-a=z-1) :
    (borrow b d).Perm (d++d.map (fun v=>b-1-v)++[b-1,b-1]) := by
  have hlow : low b d=z::l.map (fun v=>b-1-v) := by rw [hd,low,ha]
  have hdec : decHead d.reverse=(z-1)::u := by rw [hr]; rfl
  have hmap : d.map (fun v=>b-1-v)=(z-1)::l.map (fun v=>b-1-v) := by rw [hd,List.map_cons,hc]
  apply List.perm_iff_count.mpr
  intro v
  have hcount : (z::u).count v=d.count v := by rw [←hr,List.count_reverse]
  unfold borrow
  rw [hlow,hdec,hmap]
  simp only [List.count_append,List.count_cons] at hcount ⊢
  omega

theorem family_perm (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    (borrow ((r+1)*c) (famD r c)).Perm (famS r c) := by
  let d := famD r c
  have hlen : d.length=r*2 := by simp [d,d_formula]
  have hne : d≠[] := by intro hh; rw [hh] at hlen; simp at hlen; omega
  have hner : d.reverse≠[] := by simpa using hne
  obtain ⟨a,l,hd⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨z,u,hrev⟩ := List.exists_cons_of_ne_nil hner
  have ha : a=r*c := by
    have hh := congrArg List.head? hd
    change d.head?=some a at hh
    rw [List.head?_eq_getElem?] at hh
    simp [d,d_formula,List.getElem?_ofFn,show 0<r*2 by omega] at hh
    exact hh.symm
  have hz : z=c := by
    have hh := congrArg List.head? hrev
    change d.reverse.head?=some z at hh
    rw [List.head?_eq_getElem?,List.getElem?_reverse (by omega)] at hh
    simp only [d,d_formula,List.length_ofFn,List.getElem?_ofFn] at hh
    have hi : r*2-1-0<r*2 := by omega
    rw [dif_pos hi] at hh
    have he : (r*2-1-0)/2=r-1 := by omega
    simp only [Fin.val_mk,he,show r-(r-1)=1 by omega,Nat.one_mul,Option.some.injEq] at hh
    exact hh.symm
  have hb : (r+1)*c-a=z := by
    rw [ha,hz,Nat.add_mul,Nat.one_mul]; omega
  have hB : (r+1)*c-1-a=z-1 := by
    rw [ha,hz,Nat.add_mul,Nat.one_mul]; omega
  have hP := borrow_swap ((r+1)*c) d a z l u hd hrev hb hB
  have hcom : d.map (fun v=>(r+1)*c-1-v)=(famMinus r c).reverse := comp_reverse r c hr hc
  rw [hcom] at hP
  apply hP.trans
  have hP' : (d++(famMinus r c).reverse++[(r+1)*c-1,(r+1)*c-1]).Perm
      (d++famMinus r c++[(r+1)*c-1,(r+1)*c-1]) :=
    ((List.reverse_perm (famMinus r c)).append_left d).append_right _
  apply hP'.trans
  unfold famS
  have hswap : (d++famMinus r c++[(r+1)*c-1,(r+1)*c-1]).Perm
      ([(r+1)*c-1,(r+1)*c-1]++(d++famMinus r c)) := List.perm_append_comm
  exact hswap.trans ((tail_perm r c).symm.append_left _)

theorem elementary_family (r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    (r+1)*c∈baseSet (r*2) := by
  rw [fixed_iff_borrow]
  refine ⟨famD r c,(famS r c).take (2*r+1),((famS r c).drop (2*r+1)).reverse,
    d_admissible r c hr hc,family_halves r c hc,?_⟩
  simp only [List.reverse_reverse,List.take_append_drop]
  exact family_perm r c hr hc

end Kaprekar
#print axioms Kaprekar.d_admissible
#print axioms Kaprekar.comp_reverse

#print axioms Kaprekar.family_halves

#print axioms Kaprekar.elementary_family

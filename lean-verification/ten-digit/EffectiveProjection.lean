import CarryBound
open scoped BigOperators
open Set
namespace KaprekarProjection

def augMatrix {d m : ℕ} (A : Fin m→Fin d→ℤ) (b : Fin d) (a : ℕ) :
    Fin (m+1)→Fin (d+1)→ℤ :=
  Fin.lastCases (Fin.lastCases (-(a:ℤ)) (fun i=>if i=b then 1 else 0))
    (fun r=>Fin.lastCases 0 (A r))

def augC {m : ℕ} (c : Fin m→ℤ) (z : ℕ) : Fin (m+1)→ℤ :=
  Fin.lastCases (z:ℤ) c

theorem aug_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (a z : ℕ) :
    (∃ y,solution (augMatrix A b a) (augC c z) y) ↔
      ∃ x q, solution A c x ∧ x b=z+a*q := by
  constructor
  · rintro ⟨y,hy⟩
    let x := fun i : Fin d=>y i.castSucc
    let q := y (Fin.last d)
    refine ⟨x,q,?_,?_⟩
    · intro r
      have hh := hy r.castSucc
      simpa [augMatrix,augC,rowForm,Fin.sum_univ_castSucc,x] using hh
    · have hh := hy (Fin.last m)
      simp [augMatrix,augC,rowForm,Fin.sum_univ_castSucc,x,q,ite_mul] at hh
      exact_mod_cast (show (x b:ℤ)=(z:ℤ)+(a:ℤ)*(q:ℤ) from by linarith)
  · rintro ⟨x,q,hx,hb⟩
    let y : Fin (d+1)→ℕ := Fin.lastCases q x
    refine ⟨y,?_⟩
    intro r
    refine Fin.lastCases ?_ (fun i=>?_) r
    · simp [augMatrix,augC,rowForm,Fin.sum_univ_castSucc,y,ite_mul]
      have hh := congrArg (fun n : ℕ=>(n:ℤ)) hb
      push_cast at hh
      push_cast
      linarith
    · simpa [augMatrix,augC,rowForm,Fin.sum_univ_castSucc,y] using hx i

def query {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (a z : ℕ) : Bool :=
  solvableCheck (augMatrix A b a) (augC c z)

theorem query_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (a z : ℕ) :
    query A c b a z=true ↔ ∃ q, z+a*q∈projected A c b := by
  rw [query,solvableCheck_iff,aug_iff]
  constructor
  · rintro ⟨x,q,hx,hb⟩
    exact ⟨q,x,hx,hb⟩
  · rintro ⟨q,x,hx,hb⟩
    exact ⟨x,q,hx,hb⟩

theorem member_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (z : ℕ) :
    query A c b 0 z=true ↔ z∈projected A c b := by
  rw [query_iff]
  simp

theorem tail_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (z : ℕ) :
    query A c b 1 z=true ↔ ∃ n∈projected A c b,z≤n := by
  rw [query_iff]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨z+q,by simpa using hq,by omega⟩
  · rintro ⟨n,hn,hz⟩
    refine ⟨n-z,?_⟩
    simpa [Nat.add_sub_of_le hz] using hn

theorem positive_direction {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d)
    (hinf : (projected A c b).Infinite) :
    ∃ w, solution A 0 w ∧ 0<w b := by
  classical
  let f := Nat.nth (fun n=>n∈projected A c b)
  have he (n : ℕ) : f n∈projected A c b := Nat.nth_mem_of_infinite hinf n
  have hf : StrictMono f := Nat.nth_strictMono hinf
  choose x hx hb using he
  obtain ⟨g,hg⟩ := (Pi.isPWO (Set.univ : Set (Fin d→ℕ))).exists_monotone_subseq
    (f:=x) (fun _=>Set.mem_univ _)
  have hxy : x (g 0)≤x (g 1) := hg (by omega : (0:ℕ)≤1)
  have hgt : x (g 0) b<x (g 1) b := by rw [hb,hb]; exact hf (g.strictMono Nat.zero_lt_one)
  let w := x (g 1)-x (g 0)
  have hw : ∀ r,rowForm (A r) w=0 := by
    intro r
    rw [row_diff _ _ _ hxy,hx (g 1) r,hx (g 0) r,sub_self]
  have hwp : 0<w b := by change 0<x (g 1) b-x (g 0) b; omega
  exact ⟨w,hw,hwp⟩

theorem direction_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (b : Fin d) :
    query A 0 b 1 1=true ↔ ∃ w,solution A 0 w ∧ 0<w b := by
  rw [tail_iff]
  constructor
  · rintro ⟨n,⟨w,hw,hb⟩,hn⟩
    exact ⟨w,hw,by omega⟩
  · rintro ⟨w,hw,hb⟩
    exact ⟨w b,⟨w,hw,rfl⟩,by omega⟩

theorem period_of_direction {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d)
    (w : Fin d→ℕ) (hw : solution A 0 w) :
    ∀ n∈projected A c b,n+w b∈projected A c b := by
  rintro n ⟨x,hx,hb⟩
  refine ⟨x+w,?_,?_⟩
  · intro r; rw [row_add,hx r,hw r]; simp
  · simp [Pi.add_apply,hb]

theorem finite_if_no_direction {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d)
    (h : query A 0 b 1 1=false) : (projected A c b).Finite := by
  by_contra hf
  have hh := (direction_iff A b).mpr (positive_direction A c b hf)
  rw [h] at hh
  contradiction

end KaprekarProjection
#print axioms KaprekarProjection.query_iff
#print axioms KaprekarProjection.finite_if_no_direction

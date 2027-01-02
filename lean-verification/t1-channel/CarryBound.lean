import CarryAutomaton
open scoped BigOperators
namespace KaprekarProjection

-- Every minimal accepting run has pairwise distinct states.
theorem min_run_states {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ)
    (n : ℕ) (s : Fin m→ℤ) (h : Run A n s)
    (hmin : ∀ k<n, ¬Run A k s) (hb : bounded A c s) :
    ∃ l : List (Fin m→ℤ), l.Nodup ∧ l.length=n+1 ∧
      ∀ v∈l,bounded A c v ∧ ∃ k≤n,Run A k v := by
  induction h with
  | stop =>
    refine ⟨[0],by simp,by simp,?_⟩
    intro v hv
    have hh : v=0 := by simpa using hv
    subst v
    exact ⟨hb,0,by omega,.stop⟩
  | @next n s t hs ht ih =>
    have hmin' : ∀ k<n, ¬Run A k t := by
      intro k hk hrun
      exact hmin (k+1) (by omega) (.next hs hrun)
    have hbt := bound_step A c s t hb hs
    obtain ⟨l,hl,hLength,hAll⟩ := ih hmin' hbt
    have hnot : s∉l := by
      intro hh
      obtain ⟨_,k,hk,hRun⟩ := hAll s hh
      exact hmin k (by omega) hRun
    refine ⟨s::l,List.nodup_cons.mpr ⟨hnot,hl⟩,by simp [hLength],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨hb,n+1,by omega,.next hs ht⟩
    · obtain ⟨hvB,k,hk,hRun⟩ := hAll v hv
      exact ⟨hvB,k,by omega,hRun⟩

def capacity {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (r : Fin m) : ℕ :=
  2*(bound A c r).toNat+1

def code {d m : ℕ} (A : Fin m→Fin d→ℤ) (c s : Fin m→ℤ) :
    (r : Fin m)→Fin (capacity A c r) :=
  fun r=>Fin.ofNat (s r+bound A c r).toNat

theorem code_val {d m : ℕ} (A : Fin m→Fin d→ℤ) (c s : Fin m→ℤ)
    (hs : bounded A c s) (r : Fin m) :
    (code A c s r : ℕ)=(s r+bound A c r).toNat := by
  have hb : 0≤bound A c r := by unfold bound; positivity
  have hh := abs_le.mp (hs r)
  have he : (s r+bound A c r).toNat<capacity A c r := by
    have hp : (s r+bound A c r).toNat≤2*(bound A c r).toNat := by omega
    unfold capacity
    omega
  change (s r+bound A c r).toNat % capacity A c r=_
  exact Nat.mod_eq_of_lt he

theorem code_inj {d m : ℕ} (A : Fin m→Fin d→ℤ) (c s t : Fin m→ℤ)
    (hs : bounded A c s) (ht : bounded A c t) (he : code A c s=code A c t) : s=t := by
  funext r
  have h := congrArg (fun f : (r:Fin m)→Fin (capacity A c r)=>(f r:ℕ)) he
  change (code A c s r:ℕ)=(code A c t r:ℕ) at h
  rw [code_val A c s hs r,code_val A c t ht r] at h
  have h1 := (abs_le.mp (hs r)).1
  have h2 := (abs_le.mp (ht r)).1
  omega

def stateBound {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) : ℕ :=
  ∏ r,capacity A c r

theorem minimal_run_bound {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ)
    (n : ℕ) (h : Run A n c) (hmin : ∀ k<n,¬Run A k c) :
    n<stateBound A c := by
  classical
  obtain ⟨l,hl,hLen,hAll⟩ := min_run_states A c n c h hmin (bound_start A c)
  have hN := hl.map_on (f:=code A c) (fun s hs t ht he=>code_inj A c s t (hAll s hs).1 (hAll t ht).1 he)
  have hcard : (l.map (code A c)).toFinset.card≤Fintype.card ((r:Fin m)→Fin (capacity A c r)) :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hN,List.length_map,hLen,Fintype.card_pi] at hcard
  simp only [Fintype.card_fin] at hcard
  unfold stateBound
  omega

theorem bounded_satisfiability {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) :
    (∃ x,solution A c x) ↔ ∃ x : Fin d→ℕ,solution A c x ∧ ∀ i,x i<2^(stateBound A c) := by
  constructor
  · intro h
    classical
    have hRun := (has_run_iff A c).1 h
    let n := Nat.find hRun
    have hn : Run A n c := Nat.find_spec hRun
    have hmin : ∀ k<n,¬Run A k c := fun k hk=>Nat.find_min hRun hk
    have hb := minimal_run_bound A c n hn hmin
    obtain ⟨x,hx,hx'⟩ := run_sound A n c hn
    refine ⟨x,hx,?_⟩
    intro i
    exact (hx' i).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hb.le)
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩

-- Effective decision by finite search, and its soundness; no Presburger oracle.
def solvableCheck {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) : Bool :=
  decide (∃ y : Fin d→Fin (2^(stateBound A c)), ∀ r,rowForm (A r) (fun i=>(y i:ℕ))=c r)

theorem solvableCheck_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) :
    solvableCheck A c=true ↔ ∃ x,solution A c x := by
  rw [bounded_satisfiability]
  unfold solvableCheck
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨fun i=>(y i:ℕ),hy,fun i=>(y i).isLt⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨fun i=>⟨x i,hb i⟩,hx⟩

end KaprekarProjection
#print axioms KaprekarProjection.solvableCheck_iff

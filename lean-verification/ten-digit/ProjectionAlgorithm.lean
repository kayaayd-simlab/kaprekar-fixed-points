import EffectiveProjection
open Set
namespace KaprekarProjection

theorem exists_end {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d)
    (h : query A 0 b 1 1≠true) : ∃ B,query A c b 1 B=false := by
  have hf : query A 0 b 1 1=false := Bool.eq_false_of_not_eq_true h
  have hFin := finite_if_no_direction A c b hf
  obtain ⟨B,hB⟩ := hFin.bddAbove
  refine ⟨B+1,Bool.eq_false_of_not_eq_true ?_⟩
  intro hyes
  obtain ⟨n,hn,hN⟩ := (tail_iff A c b (B+1)).mp hyes
  have hh := hB hn
  omega

theorem exists_period {d m : ℕ} (A : Fin m→Fin d→ℤ) (b : Fin d)
    (h : query A 0 b 1 1=true) : ∃ a,0<a ∧ query A 0 b 0 a=true := by
  obtain ⟨w,hw,hb⟩ := (direction_iff A b).mp h
  exact ⟨w b,hb,(member_iff A 0 b _).mpr ⟨w,hw,rfl⟩⟩

theorem exists_seed {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (a r : ℕ)
    (h : query A c b a r=true) : ∃ q,query A c b 0 (r+a*q)=true := by
  obtain ⟨q,hq⟩ := (query_iff A c b a r).mp h
  exact ⟨q,(member_iff A c b _).mpr hq⟩

def endBound {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d)
    (h : query A 0 b 1 1≠true) : ℕ := Nat.find (exists_end A c b h)

def period {d m : ℕ} (A : Fin m→Fin d→ℤ) (b : Fin d)
    (h : query A 0 b 1 1=true) : ℕ := Nat.find (exists_period A b h)

def seed {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (a r : ℕ)
    (h : query A c b a r=true) : ℕ := r+a*Nat.find (exists_seed A c b a r h)

def finiteDescription {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) : Finset (ℕ×ℕ) :=
  if h : query A 0 b 1 1=true then
    let a := period A b h
    (Finset.range a).biUnion fun r=>if hr : query A c b a r=true then
      {(seed A c b a r hr,a)} else ∅
  else
    ((Finset.range (endBound A c b h)).filter fun n=>query A c b 0 n=true).image fun n=>(n,0)

theorem description_iff {d m : ℕ} (A : Fin m→Fin d→ℤ) (c : Fin m→ℤ) (b : Fin d) (n : ℕ) :
    n∈projected A c b ↔ ∃ z∈finiteDescription A c b,n∈progression z.1 z.2 := by
  unfold finiteDescription
  split_ifs with h
  · let a := period A b h
    have ha := Nat.find_spec (exists_period A b h)
    change 0<a ∧ query A 0 b 0 a=true at ha
    obtain ⟨w,hw,hwb⟩ := (member_iff A 0 b a).mp ha.2
    have hp : ∀ x∈projected A c b,x+a∈projected A c b := by
      intro x hx; rw [←hwb]; exact period_of_direction A c b w hw x hx
    constructor
    · intro hn
      let r := n%a
      have hr : r<a := Nat.mod_lt n ha.1
      have hN : n=r+a*(n/a) := (Nat.mod_add_div n a).symm
      have hQ : query A c b a r=true := (query_iff A c b a r).mpr ⟨n/a,hN ▸ hn⟩
      let q := Nat.find (exists_seed A c b a r hQ)
      have hq : q≤n/a := Nat.find_min' (exists_seed A c b a r hQ) ((member_iff A c b _).mpr (hN ▸ hn))
      let s := seed A c b a r hQ
      refine ⟨(s,a),Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr hr,?_⟩,?_⟩
      · change (s,a)∈(if hr : query A c b a r=true then {(seed A c b a r hr,a)} else ∅)
        rw [dif_pos hQ]; simp [s]
      · refine ⟨n/a-q,?_⟩
        have hmul := congrArg (fun z : ℕ=>a*z) (Nat.sub_add_cancel hq)
        change a*(n/a-q+q)=a*(n/a) at hmul
        rw [Nat.mul_add] at hmul
        change n=r+a*q+(n/a-q)*a
        rw [Nat.mul_comm (n/a-q) a]
        omega
    · rintro ⟨z,hz,hn⟩
      obtain ⟨r,hr,hz⟩ := Finset.mem_biUnion.mp hz
      by_cases hQ : query A c b a r=true
      · change z∈(if hr : query A c b a r=true then {(seed A c b a r hr,a)} else ∅) at hz
        rw [dif_pos hQ,Finset.mem_singleton] at hz
        subst z
        have hh := Nat.find_spec (exists_seed A c b a r hQ)
        have hs : seed A c b a r hQ∈projected A c b := (member_iff A c b _).mp hh
        obtain ⟨k,rfl⟩ := hn
        exact period_iterate _ a hp hs k
      · change z∈(if hr : query A c b a r=true then {(seed A c b a r hr,a)} else ∅) at hz
        rw [dif_neg hQ] at hz
        exact (Finset.not_mem_empty z hz).elim
  · let B := endBound A c b h
    have hB : query A c b 1 B=false := Nat.find_spec (exists_end A c b h)
    constructor
    · intro hn
      have hnB : n<B := by
        by_contra hnB
        have hh := (tail_iff A c b B).mpr ⟨n,hn,le_of_not_gt hnB⟩
        rw [hB] at hh
        contradiction
      refine ⟨(n,0),Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnB,(member_iff A c b n).mpr hn⟩,rfl⟩,?_⟩
      exact ⟨0,by simp⟩
    · rintro ⟨z,hz,hn⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_,hQ⟩ := Finset.mem_filter.mp hv
      obtain ⟨k,rfl⟩ := hn
      simpa using (member_iff A c b _).mp hQ

end KaprekarProjection
#print axioms KaprekarProjection.description_iff

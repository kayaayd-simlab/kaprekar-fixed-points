import TenBorrow
namespace Kaprekar

def fixedTen (b : ℕ) (digits : List ℕ) : Prop :=
  2≤b ∧ legal b digits ∧ digits.length=10 ∧ 0<value b digits ∧
  ∃ s : List ℕ,s.Pairwise (· ≥ ·) ∧ digits.Perm s ∧ value b digits=value b s.reverse-value b s

def baseTen : Set ℕ := {b | ∃ d,fixedTen b d}

theorem all_zero_replicate (l : List ℕ) (h : ∀ a∈l,a=0) : l=List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have ha := h a (by simp)
    have hh := ih (fun z hz=>h z (by simp [hz]))
    simp only [List.length_cons,List.replicate_succ]
    rw [ha]
    congr

theorem positive_prefix (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    ∃ d t, l=d++List.replicate t 0 ∧ (∀ a∈d,0<a) := by
  induction l with
  | nil => exact ⟨[],0,by simp⟩
  | cons a r ih =>
    obtain ⟨hhead,hr⟩ := List.pairwise_cons.mp h
    by_cases ha : a=0
    · have hzero : ∀ z∈a::r,z=0 := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ha
        · have hh := hhead z hz; omega
      exact ⟨[],(a::r).length,by simpa using all_zero_replicate (a::r) hzero,by simp⟩
    · obtain ⟨d,t,he,hp⟩ := ih hr
      refine ⟨a::d,t,by simp [he],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · omega
      · exact hp z hz

theorem zip_gap_sorted (a c : List ℕ) (h₁ : a.Pairwise (· ≥ ·)) (h₂ : c.Pairwise (· ≤ ·)) :
    (List.zipWith Nat.sub a c).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_zipWith]
  have hil : i < min a.length c.length := by simpa [List.length_zipWith] using hi
  have hjl : j < min a.length c.length := by simpa [List.length_zipWith] using hj
  have hiA : i<a.length := by simpa [List.length_zipWith] using lt_of_lt_of_le hil (min_le_left _ _)
  have hjA : j<a.length := by simpa [List.length_zipWith] using lt_of_lt_of_le hjl (min_le_left _ _)
  have hiC : i<c.length := by simpa [List.length_zipWith] using lt_of_lt_of_le hil (min_le_right _ _)
  have hjC : j<c.length := by simpa [List.length_zipWith] using lt_of_lt_of_le hjl (min_le_right _ _)
  have ha := List.pairwise_iff_getElem.mp h₁ i j hiA hjA hij
  have hc := List.pairwise_iff_getElem.mp h₂ i j hiC hjC hij
  exact le_trans (Nat.sub_le_sub_right ha _) (Nat.sub_le_sub_left hc _)

theorem zip_gap_legal (b : ℕ) (a c : List ℕ) (ha : legal b a) :
    legal b (List.zipWith Nat.sub a c) := by
  induction a generalizing c with
  | nil => simp [legal]
  | cons z r ih =>
    cases c with
    | nil => simp [legal]
    | cons w s =>
      intro x hx
      simp only [List.zipWith_cons_cons,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (ha z (by simp))
      · exact ih s (fun a ha'=>ha a (by simp [ha'])) x hx

theorem value_nonneg (b : ℕ) (l : List ℕ) : 0≤value b l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [value]; positivity

theorem matchingT_positive (b m t : ℕ) (d : List ℕ) (hA : admissible b m d) : 0<value b (borrowT b t d) := by
  obtain ⟨hb,hm,hl,hd,hpos,hpair⟩ := hA
  cases d with
  | nil => simp at hl; omega
  | cons a r =>
    have ha := hd a (by simp)
    have ha' : (0:ℤ)<((b-a:ℕ):ℤ) := by exact_mod_cast (Nat.sub_pos_of_lt ha)
    unfold borrowT low
    simp only [List.cons_append,value]
    have hh := value_nonneg b (r.map (fun v=>b-1-v)++List.replicate (2*t) (b-1)++decHead (a::r).reverse)
    have hm : 0≤(b:ℤ)*value b (r.map (fun v=>b-1-v)++List.replicate (2*t) (b-1)++decHead (a::r).reverse) :=
      mul_nonneg (by positivity) hh
    linarith

theorem baseTen_iff (b : ℕ) :
    b∈baseTen ↔ ∃ m : ℕ,1 ≤ m ∧ m≤5 ∧ matchingT b m (5-m) := by
  constructor
  · rintro ⟨digits,hb,hdig,hlen,hval,s,hs,hperm,hfix⟩
    have hlenS : s.length=10 := hperm.length_eq.symm.trans hlen
    let a := s.take 5
    let c := (s.drop 5).reverse
    have ha : a.length=5 := by simp [a,hlenS]
    have hc : c.length=5 := by simp [c,hlenS]
    have hcat : a++c.reverse=s := by simp [a,c,List.take_append_drop]
    have hap : a.Pairwise (· ≥ ·) := hs.sublist (List.take_sublist _ _)
    have hcp : c.Pairwise (· ≤ ·) := by
      unfold c
      rw [List.pairwise_reverse]
      exact hs.sublist (List.drop_sublist _ _)
    let g := List.zipWith Nat.sub a c
    have hglen : g.length=5 := by simp [g,ha,hc]
    have hgs : g.Pairwise (· ≥ ·) := zip_gap_sorted a c hap hcp
    have hlegA : legal b a := by
      intro z hz
      apply hdig
      apply hperm.symm.subset
      exact List.mem_of_mem_take hz
    have hgl : legal b g := zip_gap_legal b a c hlegA
    obtain ⟨d,t,hg,hpos⟩ := positive_prefix g hgs
    let m := d.length
    have hlen' : m+t=5 := by
      have hh := congrArg List.length hg
      simp [hglen,m] at hh
      omega
    have ht : t=5-m := by omega
    have hdp : d.Pairwise (· ≥ ·) := by
      rw [hg] at hgs
      exact (List.pairwise_append.mp hgs).1
    have hdl : legal b d := by
      intro z hz
      apply hgl
      rw [hg]; exact List.mem_append_left _ hz
    have hHalves : sortedHalvesT d t a c :=
      ⟨by omega,by omega,by rwa [hcat],hg⟩
    have hm : 1 ≤ m := by
      by_contra hn
      have hm0 : m=0 := by omega
      have he : d=[] := List.length_eq_zero_iff.mp hm0
      have hh := sorted_differenceT b t d a c hHalves
      rw [←hcat] at hfix
      rw [hh,he] at hfix
      simp [value] at hfix
      omega
    refine ⟨m,hm,by omega,?_⟩
    rw [←ht,matchingT_iff_digits]
    refine ⟨digits,d,a,c,hdig,⟨hb,hm,rfl,hdl,hpos,hdp⟩,hHalves,?_,?_⟩
    · rwa [hcat]
    · rwa [hcat]
  · rintro ⟨m,hm,hm5,h⟩
    obtain ⟨d,a,c,hA,hS,hPerm⟩ := h
    let digits := borrowT b (5-m) d
    have hl := hA.2.2.1
    have hlen : digits.length=10 := by
      rw [show digits.length=2*(d.length+(5-m)) from borrowT_length _ _ _,hl]
      omega
    have hpos := matchingT_positive b m (5-m) d hA
    have hne : d≠[] := by intro hh; subst d; simp at hl; omega
    refine ⟨digits,hA.1,borrowT_legal b (5-m) hA.1 d hA.2.2.2.1 hA.2.2.2.2.1,hlen,hpos,
      a++c.reverse,hS.2.2.1,hPerm,?_⟩
    rw [show value b digits=value b (borrowT b (5-m) d) from rfl,
      borrowT_value b (5-m) hA.1 d hne hA.2.2.2.1 hA.2.2.2.2.1,
      sorted_differenceT b (5-m) d a c hS]

end Kaprekar
#print axioms Kaprekar.baseTen_iff

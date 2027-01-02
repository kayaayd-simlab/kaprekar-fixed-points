import TenSymbolic
namespace Kaprekar
open KaprekarProjection
theorem matchingT_iff_cells (m t b : ℕ) (hm : 1 ≤ m) :
    matchingT b m t ↔
      ∃ s : List (Expr (m+1)), s.Perm (rawT m t) ∧
        ∃ x : Fin (m+1)→ℕ, cellSat (orderCellT m t s) x ∧ x (Fin.last m)=b := by
  constructor
  · rintro ⟨d,a,c,hd,hs,hp⟩
    obtain ⟨x,hb,hx⟩ := assignment_of_values m b d hd.2.2.1
    have hadd : admissible (x (Fin.last m)) m (dValues m x) := by simpa [hb,hx] using hd
    have he := rawT_eval m t x hadd
    rw [hb,hx] at he
    have hmap : ((rawT m t).map (fun e=>eval e x)).Perm ((a++c.reverse).map (fun n : ℕ=>(n:ℤ))) := by
      rw [he]; exact hp.map _
    obtain ⟨s,hsp,hsev⟩ := liftMapPerm (fun e=>eval e x) (rawT m t) _ hmap
    have hlen : s.length=2*(m+t) := hsp.length_eq.trans (rawT_len m t)
    refine ⟨s,hsp,x,(orderCellT_ok m t hm s hlen x).mpr ?_,hb⟩
    refine ⟨hadd,?_,?_⟩
    · rw [hsev,cast_pairwise]
      exact hs.2.2.1
    · have ha : a.length=m+t := by rw [hs.1,hd.2.2.1]
      have hc : c.length=m+t := by rw [hs.2.1,hd.2.2.1]
      have hge : List.Forall₂ (· ≥ ·) a c := by
        apply forall₂_of_cross a c (ha.trans hc.symm)
        intro u hu v hv
        exact (List.pairwise_append.mp hs.2.2.1).2.2 u hu v (by simpa using hv)
      rw [hsev,List.map_append,List.map_reverse]
      have ht : (((a.map (fun n : ℕ=>(n:ℤ)))++(c.map (fun n : ℕ=>(n:ℤ))).reverse).take (m+t))=a.map (fun n : ℕ=>(n:ℤ)) := by
        have hla : (a.map (fun n : ℕ=>(n:ℤ))).length=m+t := by simpa using ha
        rw [←hla]
        simp
      have hdrop : (((a.map (fun n : ℕ=>(n:ℤ)))++(c.map (fun n : ℕ=>(n:ℤ))).reverse).drop (m+t))=(c.map (fun n : ℕ=>(n:ℤ))).reverse := by
        have hla : (a.map (fun n : ℕ=>(n:ℤ))).length=m+t := by simpa using ha
        rw [←hla]
        simp
      rw [ht,hdrop,List.reverse_reverse,zip_cast_sub a c hge,hs.2.2.2,hx]
      simp
  · rintro ⟨s,hsp,x,hcell,hb⟩
    have hlen : s.length=2*(m+t) := hsp.length_eq.trans (rawT_len m t)
    obtain ⟨hadd,hord,hgap⟩ := (orderCellT_ok m t hm s hlen x).mp hcell
    let l := s.map (fun e=>eval e x)
    let w := l.map Int.toNat
    have hpermInt : l.Perm ((borrowT (x (Fin.last m)) t (dValues m x)).map (fun n : ℕ=>(n:ℤ))) := by
      unfold l
      rw [←rawT_eval m t x hadd]
      exact hsp.map _
    have hnn : ∀ z∈l,0≤z := by
      intro z hz
      have hmemb := hpermInt.subset hz
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hmemb
      positivity
    have hwcast : w.map (fun n : ℕ=>(n:ℤ))=l := by
      unfold w
      rw [List.map_map]
      calc
        _ = l.map id := by
          apply List.map_congr_left
          intro z hz
          exact Int.toNat_of_nonneg (hnn z hz)
        _ = l := List.map_id l
    have hwperm : w.Perm (borrowT (x (Fin.last m)) t (dValues m x)) := by
      have hh := hpermInt.map Int.toNat
      simpa [w,List.map_map,Function.comp_def] using hh
    let a := w.take (m+t)
    let c := (w.drop (m+t)).reverse
    have hwlen : w.length=2*(m+t) := by simp [w,l,hlen]
    have ha : a.length=m+t := by simp [a,hwlen]; omega
    have hc : c.length=m+t := by simp [c,hwlen]; omega
    have hw : a++c.reverse=w := by simp [a,c,List.take_append_drop]
    have hpair : w.Pairwise (· ≥ ·) := by
      apply (cast_pairwise w).mp
      rw [hwcast]
      exact hord
    have hge : List.Forall₂ (· ≥ ·) a c := by
      apply forall₂_of_cross a c (ha.trans hc.symm)
      intro u hu v hv
      have hh : (a++c.reverse).Pairwise (· ≥ ·) := hw ▸ hpair
      exact (List.pairwise_append.mp hh).2.2 u hu v (by simpa using hv)
    have hag : a.map (fun n : ℕ=>(n:ℤ))=l.take (m+t) := by simp [a,List.map_take,hwcast]
    have hcg : c.map (fun n : ℕ=>(n:ℤ))=(l.drop (m+t)).reverse := by simp [c,List.map_drop,List.map_reverse,hwcast]
    have hgap' := zip_cast_sub a c hge
    rw [hag,hcg] at hgap'
    change List.zipWith (· - ·) (l.take (m+t)) (l.drop (m+t)).reverse=_ at hgap
    rw [hgap] at hgap'
    have hgapNat : List.zipWith Nat.sub a c=dValues m x++List.replicate t 0 := by
      have hh := congrArg (List.map Int.toNat) hgap'.symm
      simpa [List.map_map,List.map_append,List.map_replicate,Function.comp_def] using hh
    refine ⟨dValues m x,a,c,by simpa [hb] using hadd,?_,?_⟩
    · refine ⟨?_,?_,?_,hgapNat⟩
      · simpa [dValues] using ha
      · simpa [dValues] using hc
      · rw [hw]; exact hpair
    · rw [hw,←hb]
      exact hwperm.symm

theorem compactT_iff (m t b : ℕ) (hm : 1 ≤ m) :
    matchingT b m t ↔ ∃ s∈compactT m t,∃ x : Fin (m+1)→ℕ,
      cellSat (orderCellT m t s) x ∧ x (Fin.last m)=b := by
  rw [matchingT_iff_cells m t b hm]
  constructor
  · rintro ⟨s,hsp,x,hcell,hb⟩
    have hslen := hsp.length_eq.trans (rawT_len m t)
    have hh := (orderCellT_ok m t hm s hslen x).mp hcell
    obtain ⟨v,hv,htsort⟩ := compactT_sorted_exists m t x hh.1
    have htp := compactT_perm m t hm v hv
    have htlen := htp.length_eq.trans (rawT_len m t)
    have hp := (htp.trans hsp.symm).map (fun e=>eval e x)
    have he := List.Perm.eq_of_sorted (le := fun (a b : ℤ)=>a≥b)
      (fun a b _ _ h₁ h₂=>le_antisymm h₂ h₁) htsort hh.2.1 hp
    refine ⟨v,hv,x,(orderCellT_ok m t hm v htlen x).mpr ?_,hb⟩
    rw [he]
    exact hh
  · rintro ⟨s,hs,x,hcell,hb⟩
    exact ⟨s,compactT_perm m t hm s hs,x,hcell,hb⟩

end Kaprekar
#print axioms Kaprekar.compactT_iff

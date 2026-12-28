import K4.Audit.Transfer

namespace K4.Sieve
variable {n u : ℕ}

/-- Number of members of a color not containing the specified point. -/
def outside (P : PaletteAssignment n u) (c : Fin u) (x : Fin n) :=
  ((colorClass P c).filter fun A => x ∉ A.val).card

/-- Off-center occurrences control the exact cost of removing one color.
If the center is unpaid, delete its point as well. The total point weight
need not be small compared with n. -/
theorem peel (w : PointWeight n) (P : PaletteAssignment n u)
    (hp : Separated P) (c : Fin u) (x : Fin n) :
    ∃ (m : ℕ) (v : PointWeight m) (Q : PaletteAssignment m (u-1)),
      Separated Q ∧
      shortfall (weightedDemand 1 v) Q ≤ shortfall (weightedDemand 1 w) P + outside P c x ∧
      ((w x = 0 ∧ m + 1 = n ∧ (∑ i, v i) = ∑ i, w i) ∨
       (0 < w x ∧ m = n ∧ (∑ i, v i) + 1 = ∑ i, w i)) := by
  classical
  obtain ⟨g,hg⟩ := keep_complement ({c} : Finset (Fin u)) (t := u-1) (by simp)
  let z : Fin u → Fin n := fun _ => x
  have cost {m} {e : Fin m ↪ Fin n} {v : PointWeight m} (hf : Fits w v e g z) :
      shortfall (weightedDemand 1 v) (restrictPalette P e g) ≤
        shortfall (weightedDemand 1 w) P + outside P c x := by
    have h := restrict_shortfall 1 P hf
    rw [hg,Finset.sum_singleton] at h
    exact h
  by_cases hx : w x = 0
  · obtain ⟨e,he⟩ := keep_complement ({x} : Finset (Fin n)) (t := n-1) (by simp)
    let v : PointWeight (n-1) := fun i => w (e i)
    have hf : Fits w v e g z := by
      intro i
      have hi : x ≠ e i := by
        intro hi
        have hmem : e i ∈ removed e := by rw [he,← hi]; simp
        exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [hg]
      simp [z,hi,v]
    refine ⟨n-1,v,_,hp.restrict e g,cost hf,Or.inl ⟨hx,by have := x.isLt; omega,?_⟩⟩
    have heq : Finset.univ.map e = Finset.univ.erase x := by
      ext i
      have hi : i ∈ removed e ↔ i = x := by rw [he]; simp
      simp only [removed,Finset.mem_sdiff,Finset.mem_univ,true_and] at hi
      simp [Finset.mem_erase,← hi]
    change (∑ i, w (e i)) = ∑ i, w i
    have hl := Finset.sum_map Finset.univ e (fun i => w i)
    rw [heq] at hl
    have hs := Finset.sum_erase_add Finset.univ (fun i => w i) (Finset.mem_univ x)
    rw [hx,Nat.add_zero] at hs
    exact hl.symm.trans hs
  · let e := Function.Embedding.refl (Fin n)
    let v : PointWeight n := fun i => w i - (if x = i then 1 else 0)
    have he : ∀ i, v i + (if x = i then 1 else 0) = w i := by
      intro i
      unfold v
      by_cases h : x = i
      · subst i
        simp
        omega
      · simp [h]
    have hf : Fits w v e g z := by
      intro i
      rw [hg,Finset.card_filter,Finset.sum_singleton]
      exact (he i).le
    refine ⟨n,v,_,hp.restrict e g,cost hf,Or.inr ⟨by omega,rfl,?_⟩⟩
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq] at hs
    simpa using hs

/-- For exactly one exceptional member the required Hilton–Milner bound
is elementary: all other members must hit that particular four-set. -/
theorem one_exception (F : ColorFamily n) (hi : IsIntersecting F) (x : Fin n)
    (h : (F.filter fun A => x ∉ A.val).card = 1) : F.card ≤ hm n := by
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (show 0 < (F.filter fun A => x ∉ A.val).card by omega)
  obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hB
  let G := F.filter fun A => x ∈ A.val
  let S := (Finset.univ : Finset (Fin n)) \ {x}
  have hh : ∀ A ∈ G, ¬ Disjoint A.val B.val := by
    intro A ha hd
    obtain ⟨hA,hm⟩ := Finset.mem_filter.mp ha
    exact hx ((hi hA hb hd) ▸ hm)
  have hs : S.card = n-1 := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have ht := Shape.hit_bound G {x} S B.val 3 4 (by simp)
    ((Finset.card_le_card Finset.inter_subset_right).trans B.property.le) (by simpa using hx)
    (fun A ha => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ha).2)
    (fun A _ => Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)) hh
  rw [hs,Nat.sub_sub,show 1+4=(5:ℕ) by decide] at ht
  have eq := Finset.card_filter_add_card_filter_not (s:=F) (fun A => x ∈ A.val)
  unfold G at ht
  unfold hm star
  omega

/-- Mark every non-general color, not just an arbitrary collection of near stars. -/
theorem classify (P : PaletteAssignment n u) (hn : 0 < n) :
    ∃ (H : Finset (Fin u)) (z : Fin u → Fin n),
      (∀ c ∈ H, outside P c (z c) ≤ 1) ∧
      (∀ c ∈ Hᶜ, Shape.General (colorClass P c)) := by
  classical
  let H := Finset.univ.filter fun c => ¬ Shape.General (colorClass P c)
  have exists_center (c : Fin u) : ∃ x, c ∈ H → outside P c x ≤ 1 := by
    by_cases hc : c ∈ H
    · have h := (Finset.mem_filter.mp hc).2
      unfold Shape.General at h
      push Not at h
      obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => Nat.le_of_lt_succ hx⟩
    · exact ⟨⟨0,hn⟩,fun h => (hc h).elim⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice exists_center
  refine ⟨H,z,hz,?_⟩
  intro c hc
  by_contra h
  exact (Finset.mem_compl.mp hc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

end K4.Sieve

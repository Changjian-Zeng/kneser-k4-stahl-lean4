import K4.Weighted.Ceiling

namespace K4.Sieve
variable {n u : ℕ}

/-- Only the two low-weight ranges survive. All colors are centerless. -/
def LowGap : Prop :=
  ∃ (n d u : ℕ) (w : PointWeight n) (P : PaletteAssignment n u),
    11 ≤ n ∧ ((d = 0 ∧ n ≤ 36) ∨ (d = 1 ∧ n ≤ 32)) ∧
    (∑ i, w i) = d ∧ u = colors n d ∧ Separated P ∧
    (∀ c x, 1 ≤ outside P c x) ∧ shortfall (weightedDemand 1 w) P ≤ 2

/-- Keep the actual parent and the actual near-star centers. -/
def ParentGap : Prop :=
  ∃ (n u : ℕ) (w : PointWeight n) (P : PaletteAssignment n u)
      (H : Finset (Fin u)) (z : Fin u → Fin n),
    10 ≤ n ∧ n ≤ 28 ∧ (∑ i, w i) = 2 ∧ u = colors n 2 ∧ Separated P ∧
    shortfall (weightedDemand 1 w) P ≤ 1 ∧
    (∀ c ∈ H, outside P c (z c) = 1 ∧ w (z c) = 0) ∧
    (∀ c ∈ Hᶜ, Shape.General (colorClass P c)) ∧ TwoResidual P H

set_option maxHeartbeats 900000 in
theorem finite_failure (cap : BoundedCap) (bad : ∃ u, Failure u) :
    LowGap ∨ ParentGap := by
  classical
  let u := Nat.find bad
  have mini : ∀ t < u, ¬ Failure t := fun _ h => Nat.find_min bad h
  have hf : Failure u := Nat.find_spec bad
  obtain ⟨n,d,w,P,hn,hw,hu,hp,hl⟩ := hf
  have hc : u = n - 7 + d := hu
  have hl2 : shortfall (weightedDemand 1 w) P ≤ 2 := by
    unfold allowance delta at hl
    split_ifs at hl <;> omega
  have hn10 : 10 ≤ n := by
    by_contra hn10
    rcases (show n = 8 ∨ n = 9 by omega) with rfl | rfl
    · have h := eight w P (by omega) hp
      omega
    · have h := nine w P (by omega) hp
      omega
  have prev := minimal_peel w P (by omega) hw hu hp hl mini
  have ht := tally w P
  rw [hw] at ht
  have ceiling : n ≤ 182 := by
    have hb := class_bound P Finset.univ (4 * (star n - (n-5).choose 3))
      (fun c _ => coarse_no_center _ (colorClass_isIntersecting _ hp c) (fun x => (prev c x).1))
    rw [Finset.card_univ,Fintype.card_fin] at hb
    apply coarse_limit (d := d)
    rw [← hu]
    omega
  obtain ⟨H,z,near,source⟩ := classify P (by omega)
  have single : ∀ c ∈ H, outside P c (z c) = 1 :=
    fun c h => Nat.le_antisymm (near c h) (prev c (z c)).1
  have hH : ∀ c ∈ H, (colorClass P c).card ≤ hm n :=
    fun c h => one_exception _ (colorClass_isIntersecting _ hp c) (z c) (single c h)
  have hG : ∀ c ∈ Hᶜ, (colorClass P c).card ≤ general n :=
    fun c h => cap (by omega) ceiling _ (colorClass_isIntersecting _ hp c) (source c h)
  have bound : ∀ c ∈ (Finset.univ : Finset (Fin u)), (colorClass P c).card ≤ hm n := by
    intro c _
    by_cases h : c ∈ H
    · exact hH _ h
    · exact (hG _ (Finset.mem_compl.mpr h)).trans (general_le n (by omega))
  have allc := class_bound P _ _ bound
  rw [Finset.card_univ,Fintype.card_fin] at allc
  have heq : u * hm n = colors n d * hm n := congrArg (· * hm n) hu
  by_cases hd : d ≤ 1
  · have hn11 : 11 ≤ n := by
      by_contra h
      have he : n = 10 := by omega
      subst he
      have := ten_low w P hd hw hu hp
      omega
    exact Or.inl ⟨n,d,u,w,P,hn11,low_cutoff hd (by omega),hw,hu,hp,
      fun c x => (prev c x).1,hl2⟩
  · have hd2 : 2 ≤ d := by omega
    have center : d ≤ 3 → ∀ c ∈ H, w (z c) = 0 :=
      fun h c hc => (prev c (z c)).2 hd2 h (near c hc)
    rw [allowance,ite_eq_right hd] at hl
    have hc' := cutoff (by omega : 9 ≤ n) hd2
      (show demand n d ≤ colors n d * hm n + delta d by omega)
    obtain ⟨he,hr⟩ := reduce w P hp H z (by omega) hd2 hw hu near hH hG
      (restricted_local cap P hp H ceiling source) (fun h => zero_paid w z H (center h)) hl
    subst he
    exact Or.inr ⟨n,u,w,P,H,z,hn10,by omega,hw,hu,hp,hl,
      fun c h => ⟨single c h,center (by decide) c h⟩,source,hr⟩

/-- The double-weight obstruction on the actual restricted palette. Large
colors are general on the smaller ground set, even when small ones are not. -/
def DoubleGap : Prop :=
  ∃ (m t : ℕ) (v : PointWeight m) (Q : PaletteAssignment m t),
    12 ≤ m ∧ m ≤ 15 ∧ t = m-5 ∧ (∑ i, v i) = 2 ∧ Separated Q ∧
    shortfall (weightedDemand 1 v) Q ≤ 29-m ∧
    (∀ {k : ℕ}, 9 ≤ k → ∀ (f : Fin k ↪ Fin m) (c : Fin t),
      (colorClass (restrictPalette Q f (Function.Embedding.refl _)) c).card ≤ general k) ∧
    ∀ c, (colorClass Q c).card ≤ general m ∧
      (general m - (m-5) < (colorClass Q c).card → Shape.General (colorClass Q c)) ∧
      ∃ (a : ℕ) (F : ColorFamily a) (e : Fin m ↪ Fin a), a ≤ 28 ∧
        IsIntersecting F ∧ Shape.General F ∧
        Shape.onPoints F (Finset.univ.map e) = (colorClass Q c).map (liftVertex e)

theorem actual_residual (cap : BoundedCap) (h : ParentGap) : DoubleGap := by
  obtain ⟨n,u,w,P,H,z,_,hn,_,_,hp,_,_,src,m,e,g,v,h12,h15,ht,hg,hw,sep,hl⟩ := h
  refine ⟨m,u-H.card,v,restrictPalette P e g,h12,h15,ht,hw,sep,hl,?_,?_⟩
  · intro k hk f c
    have eq : restrictPalette (restrictPalette P e g) f (Function.Embedding.refl _) =
        restrictPalette P (f.trans e) g := by
      funext A
      have lift : liftVertex e (liftVertex f A) = liftVertex (f.trans e) A :=
        Subtype.ext (Finset.map_map _ _ _)
      ext j
      simp [restrictPalette,lift]
    rw [eq]
    exact restricted_local cap P hp H (by omega) src hk (f.trans e) g hg c
  intro c
  have hin : g c ∈ Finset.univ.map g := Finset.mem_map.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have hc : g c ∉ removed g := fun h => (Finset.mem_sdiff.mp h).2 hin
  rw [hg] at hc
  have hs := src _ (Finset.mem_compl.mpr hc)
  exact ⟨restricted_local cap P hp H (by omega) src (by omega) e g hg c,
    Shape.retained_general P hp e g c hs (by omega),
    n,colorClass P (g c),e,hn,colorClass_isIntersecting _ hp _,hs,
    Shape.original_on_points P e g c⟩

end K4.Sieve

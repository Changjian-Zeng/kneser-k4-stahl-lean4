import K4.Weighted.Minimal

namespace K4.Sieve
variable {n u : ℕ}

/-- Only a bounded range of the general-family estimate is used. -/
def BoundedCap : Prop := ∀ {k : ℕ}, 9 ≤ k → k ≤ 182 → ∀ F : ColorFamily k,
  IsIntersecting F → Shape.General F → F.card ≤ general k

theorem bounded_of_global (cap : Shape.GlobalBound) : BoundedCap :=
  fun h _ => cap h

/-- Fix one member. For each of its points x, choose a member missing x.
Every member containing x must hit the chosen witness. -/
theorem coarse_no_center (F : ColorFamily n) (hi : IsIntersecting F)
    (hn : ∀ x : Fin n, 1 ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card ≤ 4 * (star n - (n-5).choose 3) := by
  by_cases h : F.Nonempty
  · obtain ⟨A,hA⟩ := h
    let G := fun x : Fin n => F.filter fun B => x ∈ B.val
    have sub : F ⊆ A.val.biUnion G := by
      intro B hB
      have hnab : ¬ Disjoint A.val B.val := by
        intro hd
        have he := hi hA hB hd
        subst B
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
        exact Finset.disjoint_left.mp hd hx hx
      obtain ⟨x,hx,hb⟩ := Finset.not_disjoint_iff.mp hnab
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hB,hb⟩⟩
    have localBound : ∀ x ∈ A.val, (G x).card ≤ star n - (n-5).choose 3 := by
      intro x _
      obtain ⟨B,hB⟩ := Finset.card_pos.mp (hn x)
      obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hB
      let S := (Finset.univ : Finset (Fin n)) \ {x}
      have hs : S.card = n-1 := by
        unfold S
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp
      have ht := Shape.hit_bound (G x) {x} S B.val 3 4 (by simp)
        ((Finset.card_le_card Finset.inter_subset_right).trans B.property.le) (by simpa using hx)
        (fun C hc => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hc).2)
        (fun C _ => Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
        (by
          intro C hc hd
          obtain ⟨hc',hm⟩ := Finset.mem_filter.mp hc
          exact hx ((hi hc' hb hd) ▸ hm))
      rw [hs,Nat.sub_sub] at ht
      exact ht
    have hb := Finset.card_biUnion_le_card_mul A.val G _ localBound
    rw [A.property] at hb
    exact (Finset.card_le_card sub).trans hb
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

set_option maxHeartbeats 700000 in
theorem coarse_limit {d : ℕ}
    (hc : demand n d ≤ colors n d * (4 * (star n - (n-5).choose 3)) + 2) :
    n ≤ 182 := by
  have he : star n = (star n - (n-5).choose 3) + (n-5).choose 3 := by
    have hl : (n-5).choose 3 ≤ star n := Nat.choose_le_choose _ (by omega)
    omega
  have h : p4 n + 4*d*p3 (n-1) + 16*colors n d*p3 (n-5) ≤
      16*colors n d*p3 (n-1) + 48 := by
    rw [p4_eq,p3_eq,p3_eq]
    change 24 * n.choose 4 + 4*d*(6*star n) + 16*colors n d*(6*(n-5).choose 3) ≤
      16*colors n d*(6*star n) + 48
    calc
      _ = 24 * demand n d + 96 * colors n d * (n-5).choose 3 := by unfold demand; ring
      _ ≤ 24 * (colors n d * (4 * (star n - (n-5).choose 3)) + 2) +
          96 * colors n d * (n-5).choose 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
      _ = 96 * colors n d * ((star n - (n-5).choose 3) + (n-5).choose 3) + 48 := by ring
      _ = _ := by rw [← he]; ring
  by_contra! hn
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 183 ≤ n by omega)
  unfold p4 p3 colors at h
  simp [Nat.add_comm _ x,Nat.add_sub_assoc] at h
  ring_nf at h
  omega

theorem restricted_local (cap : BoundedCap) (P : PaletteAssignment n u)
    (hp : Separated P) (H : Finset (Fin u)) (hn : n ≤ 182)
    (source : ∀ c ∈ Hᶜ, Shape.General (colorClass P c)) : RestrictedBound P H := by
  intro m hm e g hg c
  have he := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin,Fintype.card_fin] at he
  have hin : g c ∈ Finset.univ.map g := Finset.mem_map.mpr ⟨c,Finset.mem_univ _,rfl⟩
  have hc : g c ∉ removed g := fun h => (Finset.mem_sdiff.mp h).2 hin
  rw [hg] at hc
  by_contra! h
  have hl := Shape.retained_general P hp e g c (source _ (Finset.mem_compl.mpr hc))
    (by omega) (by omega)
  exact (Nat.not_le.mpr h) (cap hm (by omega) _ (colorClass_isIntersecting _ (hp.restrict e g) c) hl)

end K4.Sieve

import K4.Core.Basic

namespace K4.Shape

variable {n : ℕ}

/-- The small-diversity dichotomy. Every two distinct members meet in three
points. For any fixed pair either the common triple persists throughout
the family, or the entire family lies on the same five points. -/
theorem triple_or_five (F : ColorFamily n)
    (h : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A.val ∩ B.val).card = 3)
    {A B : Vertex n} (ha : A ∈ F) (hb : B ∈ F) (hne : A ≠ B) :
    (∀ D ∈ F, A.val ∩ B.val ⊆ D.val) ∨
    ((A.val ∪ B.val).card = 5 ∧ (∀ E ∈ F, E.val ⊆ A.val ∪ B.val) ∧ F.card ≤ 5) := by
  have hab := h A ha B hb hne
  have hu : (A.val ∪ B.val).card = 5 := by
    have e := Finset.card_union_add_card_inter A.val B.val
    rw [A.property,B.property,hab] at e
    omega
  by_cases hh : ∀ E ∈ F, E.val ⊆ A.val ∪ B.val
  · right
    refine ⟨hu,hh,?_⟩
    have b : F.card ≤ ((A.val ∪ B.val).powersetCard 4).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun E he => Finset.mem_powersetCard.mpr ⟨hh E he,E.property⟩)
        Subtype.val_injective.injOn
    rw [Finset.card_powersetCard,hu] at b
    exact b.trans (by decide)
  left
  push Not at hh
  obtain ⟨E,he,hout⟩ := hh
  have h3 (X) (hx : X ∈ F) : 3 ≤ (E.val ∩ X.val).card := by
    by_cases hxe : E = X
    · subst X
      simp [E.property]
    · exact (h E he X hx hxe).ge
  let U := A.val ∪ B.val
  have hl : (E.val ∩ U).card < 4 := by
    apply lt_of_lt_of_eq _ E.property
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_left,fun hs => hout (hs.trans Finset.inter_subset_right)⟩
  have eq (X) (hx : X ∈ F) (hs : X.val ⊆ U) : E.val ∩ X.val = E.val ∩ U :=
    Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left hs) (by have := h3 X hx; omega)
  have sub : E.val ∩ U ⊆ A.val ∩ B.val := by
    apply Finset.subset_inter
    · rw [← eq A ha Finset.subset_union_left]
      exact Finset.inter_subset_right
    · rw [← eq B hb Finset.subset_union_right]
      exact Finset.inter_subset_right
  have er := Finset.eq_of_subset_of_card_le sub (by
    rw [hab,← eq A ha Finset.subset_union_left]
    exact h3 A ha)
  intro D hd
  rw [← er]
  by_cases hs : D.val ⊆ U
  · rw [← eq D hd hs]
    exact Finset.inter_subset_right
  · have dl : (D.val ∩ U).card < 4 := by
      apply lt_of_lt_of_eq _ D.property
      exact Finset.card_lt_card ⟨Finset.inter_subset_left,fun hh => hs (hh.trans Finset.inter_subset_right)⟩
    have hd3 (X) (hx : X ∈ F) (hxU : X.val ⊆ U) : D.val ∩ X.val = D.val ∩ U := by
      have hdx : D ≠ X := fun e => hs (e.symm ▸ hxU)
      apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_left hxU)
      rw [h D hd X hx hdx]
      omega
    have ds : D.val ∩ U ⊆ A.val ∩ B.val := by
      apply Finset.subset_inter
      · rw [← hd3 A ha Finset.subset_union_left]
        exact Finset.inter_subset_right
      · rw [← hd3 B hb Finset.subset_union_right]
        exact Finset.inter_subset_right
    have de := Finset.eq_of_subset_of_card_le ds (by
      rw [hab,← hd3 A ha Finset.subset_union_left,h D hd A ha
        (fun e => hs (e.symm ▸ (show A.val ⊆ U from Finset.subset_union_left)))])
    rw [er,← de]
    exact Finset.inter_subset_left

/-- Every member consists of a fixed core and k further points in S.
Hitting a set that avoids the core removes a full binomial layer. -/
theorem hit_bound (F : ColorFamily n) (C S M : Finset (Fin n)) (k b : ℕ)
    (hk : C.card + k = 4) (hb : (S ∩ M).card ≤ b) (hd : Disjoint C M)
    (hc : ∀ A ∈ F, C ⊆ A.val) (hs : ∀ A ∈ F, A.val \ C ⊆ S)
    (hit : ∀ A ∈ F, ¬ Disjoint A.val M) :
    F.card ≤ S.card.choose k - (S.card - b).choose k := by
  have inj : Set.InjOn (fun A : Vertex n => A.val \ C) ↑F := by
    intro A ha B hB e
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset (hc A ha),← Finset.union_sdiff_of_subset (hc B hB)]
    exact congrArg (fun X => C ∪ X) e
  have hle : F.card ≤ (S.powersetCard k \ (S \ M).powersetCard k).card := by
    apply Finset.card_le_card_of_injOn _ _ inj
    intro A ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hs A ha,?_⟩,?_⟩
    · rw [Finset.card_sdiff_of_subset (hc A ha),A.property]
      omega
    · intro hm
      apply hit A ha
      apply Finset.disjoint_left.mpr
      intro x hA hM
      have hn : x ∉ C := fun hx => Finset.disjoint_left.mp hd hx hM
      exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hm).1
        (Finset.mem_sdiff.mpr ⟨hA,hn⟩))).2 hM
  rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono Finset.sdiff_subset),
    Finset.card_powersetCard,Finset.card_powersetCard] at hle
  have e := Finset.card_sdiff_add_card_inter S M
  apply hle.trans
  exact Nat.sub_le_sub_left (Nat.choose_le_choose _ (by omega)) _

/-- The exact local inequality for the leaf-splitting exchange in section VI.
Here u and w count hits by all unchanged colors on the paired sets. -/
theorem split_pair (u w b : ℕ) (hw : w ≤ u) :
    (u - b) + (w + 1 - b) ≤ (u + 1 - b) + (w - b) := by omega

end K4.Shape

import K4.Eleven.Trichotomy
import K4.Eleven.StableEleven
import K4.Weighted.Peel
import K4.Audit.Transfer

namespace K4.Eleven

/-- The full 3-core triangle family `T(B) = {A : |A ∩ B| ≥ 2}` on 11 points. -/
def triFamily (B : Finset (Fin 11)) : ColorFamily 11 :=
  Finset.univ.filter fun A => 2 ≤ (A.val ∩ B).card

theorem triFamily_intersecting (B : Finset (Fin 11)) (hB : B.card = 3) :
    IsIntersecting (triFamily B) := by
  intro A₁ A₂ h1 h2 hdisj
  have hc1 : 2 ≤ (A₁.val ∩ B).card := (Finset.mem_filter.mp h1).2
  have hc2 : 2 ≤ (A₂.val ∩ B).card := (Finset.mem_filter.mp h2).2
  have hd : Disjoint (A₁.val ∩ B) (A₂.val ∩ B) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (A₁.val ∩ B) ∪ (A₂.val ∩ B) ⊆ B :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hB] at hle
  omega

theorem triFamily_general (B : Finset (Fin 11)) (hB : B.card = 3) :
    K4.Shape.General (triFamily B) := by
  intro x
  have hBx : 2 ≤ (B \ {x}).card := by
    have he := Finset.card_sdiff_add_card_inter B {x}
    have hi : (B ∩ {x}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    omega
  obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq hBx
  let R := (Finset.univ : Finset (Fin 11)) \ insert x B
  have hR : 3 ≤ R.card := by
    have hins : (insert x B).card ≤ 4 := (Finset.card_insert_le x B).trans (by omega)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTR, hT3⟩ := Finset.exists_subset_card_eq hR
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, rfl⟩ := Finset.card_eq_three.mp hT3
  have hu1 : u₁ ∉ insert x B := (Finset.mem_sdiff.mp (hTR (by simp))).2
  have hu2 : u₂ ∉ insert x B := (Finset.mem_sdiff.mp (hTR (by simp))).2
  have hu3 : u₃ ∉ insert x B := (Finset.mem_sdiff.mp (hTR (by simp))).2
  simp only [Finset.mem_insert, not_or] at hu1 hu2 hu3
  have hP₂B : P₂ ⊆ B := hP₂_sub.trans Finset.sdiff_subset
  have hxP₂ : x ∉ P₂ := fun hx => (Finset.mem_sdiff.mp (hP₂_sub hx)).2 (Finset.mem_singleton_self x)
  have hd12 : Disjoint P₂ {u₁, u₂} := by
    refine Finset.disjoint_left.mpr fun w hwP hwU => ?_
    rcases Finset.mem_insert.mp hwU with rfl | hw'
    · exact hu1.2 (hP₂B hwP)
    · exact hu2.2 ((Finset.mem_singleton.mp hw') ▸ hP₂B hwP)
  have hd13 : Disjoint P₂ {u₁, u₃} := by
    refine Finset.disjoint_left.mpr fun w hwP hwU => ?_
    rcases Finset.mem_insert.mp hwU with rfl | hw'
    · exact hu1.2 (hP₂B hwP)
    · exact hu3.2 ((Finset.mem_singleton.mp hw') ▸ hP₂B hwP)
  let V₁ : Vertex 11 := ⟨P₂ ∪ {u₁, u₂}, by
    rw [Finset.card_union_of_disjoint hd12, hP₂_card, Finset.card_pair hu12]⟩
  let V₂ : Vertex 11 := ⟨P₂ ∪ {u₁, u₃}, by
    rw [Finset.card_union_of_disjoint hd13, hP₂_card, Finset.card_pair hu13]⟩
  have hVne : V₁ ≠ V₂ := by
    intro heq
    have hm : u₂ ∈ V₂.val :=
      (congrArg Subtype.val heq) ▸ Finset.mem_union_right P₂ (by simp)
    rcases Finset.mem_union.mp hm with hmP | hmU
    · exact hu2.2 (hP₂B hmP)
    · rcases Finset.mem_insert.mp hmU with h21 | h23
      · exact hu12 h21.symm
      · exact hu23 (Finset.mem_singleton.mp h23)
  have hsub : ({V₁, V₂} : Finset (Vertex 11)) ⊆
      (triFamily B).filter (fun A => x ∉ A.val) := by
    intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV'
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← hP₂_card]
        exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_left hP₂B)
      · simp [V₁, hxP₂, Ne.symm hu1.1, Ne.symm hu2.1]
    · rw [Finset.mem_singleton.mp hV']
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← hP₂_card]
        exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_left hP₂B)
      · simp [V₂, hxP₂, Ne.symm hu1.1, Ne.symm hu3.1]
  rw [← Finset.card_pair hVne]
  exact Finset.card_le_card hsub

theorem triFamily_card_le_92 (B : Finset (Fin 11)) (hB : B.card = 3) :
    (triFamily B).card ≤ 92 :=
  (general_11_le (triFamily B) (triFamily_intersecting B hB) (triFamily_general B hB)).trans
    (by decide : K4.Sieve.general 11 ≤ 92)

/-- Any two 3-cores `B₁, B₂` on the 10 points `Fin 11 \ {p}` share at least 9 common members
`A ∈ T(B₁) ∩ T(B₂)` avoiding `p` (`28`, `20`, or `9` according as `|B₁ ∩ B₂| ≥ 2`, `= 1`, or `= 0`). -/
theorem triangle_overlap_ge_nine (p : Fin 11) (B₁ B₂ : Finset (Fin 11))
    (hB₁ : B₁.card = 3) (hB₂ : B₂.card = 3) (hp₁ : p ∉ B₁) (hp₂ : p ∉ B₂) :
    9 ≤ ((triFamily B₁ ∩ triFamily B₂).filter fun A => p ∉ A.val).card := by
  classical
  let U := (Finset.univ : Finset (Fin 11)).erase p
  have hU : U.card = 10 := by simp [U]
  have hB1U : B₁ ⊆ U := fun x hx => Finset.mem_erase.mpr ⟨fun e => hp₁ (e ▸ hx), Finset.mem_univ x⟩
  have hB2U : B₂ ⊆ U := fun x hx => Finset.mem_erase.mpr ⟨fun e => hp₂ (e ▸ hx), Finset.mem_univ x⟩
  set Target := (triFamily B₁ ∩ triFamily B₂).filter fun A => p ∉ A.val
  by_cases hi2 : 2 ≤ (B₁ ∩ B₂).card
  · -- Case |B₁ ∩ B₂| ≥ 2: ≥ C(8, 2) = 28 common members
    obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq hi2
    have hP₂B₁ : P₂ ⊆ B₁ := hP₂_sub.trans Finset.inter_subset_left
    have hP₂B₂ : P₂ ⊆ B₂ := hP₂_sub.trans Finset.inter_subset_right
    have hP₂U : P₂ ⊆ U := hP₂B₁.trans hB1U
    let S := (U \ P₂).powersetCard 2
    have hS_card : S.card = 28 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hP₂U, hU, hP₂_card]
      decide
    let f : {W // W ∈ S} → Vertex 11 := fun W =>
      ⟨P₂ ∪ W.1, by
        obtain ⟨hWU, hW2⟩ := Finset.mem_powersetCard.mp W.2
        have hd : Disjoint P₂ W.1 :=
          Finset.disjoint_left.mpr fun x hxP hxW => (Finset.mem_sdiff.mp (hWU hxW)).2 hxP
        rw [Finset.card_union_of_disjoint hd, hP₂_card, hW2]⟩
    have hf_inj : Set.InjOn f ↑(Finset.univ : Finset {W // W ∈ S}) := by
      intro W₁ _ W₂ _ heq
      have hval : P₂ ∪ W₁.1 = P₂ ∪ W₂.1 := congrArg Subtype.val heq
      have hd₁ : Disjoint P₂ W₁.1 :=
        Finset.disjoint_left.mpr fun x hxP hxW =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp W₁.2).1 hxW)).2 hxP
      have hd₂ : Disjoint P₂ W₂.1 :=
        Finset.disjoint_left.mpr fun x hxP hxW =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp W₂.2).1 hxW)).2 hxP
      apply Subtype.ext
      have hs := congrArg (fun X => X \ P₂) hval
      simp only [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hs
      exact hs
    have hle : (Finset.univ : Finset {W // W ∈ S}).card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn f ?_ hf_inj
      intro W _
      obtain ⟨hWU, _⟩ := Finset.mem_powersetCard.mp W.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · rw [← hP₂_card]
        exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_left hP₂B₁)
      · rw [← hP₂_card]
        exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_left hP₂B₂)
      · intro hp_in
        have hpU : p ∈ U := (Finset.union_subset hP₂U (hWU.trans Finset.sdiff_subset)) hp_in
        exact (Finset.mem_erase.mp hpU).1 rfl
    rw [Finset.card_univ, Fintype.card_coe, hS_card] at hle
    omega
  · rcases (show (B₁ ∩ B₂).card = 0 ∨ (B₁ ∩ B₂).card = 1 by omega) with hi0 | hi1
    · -- Case |B₁ ∩ B₂| = 0: 3 * 3 = 9 common members
      have hdisj : Disjoint B₁ B₂ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi0)
      let S := B₁.powersetCard 2 ×ˢ B₂.powersetCard 2
      have hS_card : S.card = 9 := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hB₁, hB₂]
        decide
      let f : {P // P ∈ S} → Vertex 11 := fun P =>
        ⟨P.1.1 ∪ P.1.2, by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp P.2
          obtain ⟨hX, hX2⟩ := Finset.mem_powersetCard.mp h1
          obtain ⟨hY, hY2⟩ := Finset.mem_powersetCard.mp h2
          rw [Finset.card_union_of_disjoint (hdisj.mono hX hY), hX2, hY2]⟩
      have hf_rec : ∀ P : {P // P ∈ S},
          (f P).val ∩ B₁ = P.1.1 ∧ (f P).val ∩ B₂ = P.1.2 := by
        intro P
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp P.2
        have hX := (Finset.mem_powersetCard.mp h1).1
        have hY := (Finset.mem_powersetCard.mp h2).1
        constructor
        · ext x
          simp only [f, Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hXY, hx1⟩ => hXY.elim id fun hy =>
            (Finset.disjoint_left.mp hdisj hx1 (hY hy)).elim,
            fun hx => ⟨Or.inl hx, hX hx⟩⟩
        · ext x
          simp only [f, Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hXY, hx2⟩ => hXY.elim (fun hx =>
            (Finset.disjoint_left.mp hdisj (hX hx) hx2).elim) id,
            fun hy => ⟨Or.inr hy, hY hy⟩⟩
      have hf_inj : Set.InjOn f ↑(Finset.univ : Finset {P // P ∈ S}) := by
        intro P₁ _ P₂ _ heq
        apply Subtype.ext
        apply Prod.ext
        · rw [← (hf_rec P₁).1, ← (hf_rec P₂).1, heq]
        · rw [← (hf_rec P₁).2, ← (hf_rec P₂).2, heq]
      have hle : (Finset.univ : Finset {P // P ∈ S}).card ≤ Target.card := by
        refine Finset.card_le_card_of_injOn f ?_ hf_inj
        intro P _
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp P.2
        obtain ⟨hX, hX2⟩ := Finset.mem_powersetCard.mp h1
        obtain ⟨hY, hY2⟩ := Finset.mem_powersetCard.mp h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
        · rw [(hf_rec P).1, hX2]
        · rw [(hf_rec P).2, hY2]
        · intro hp_in
          have hpU : p ∈ U :=
            (Finset.union_subset (hX.trans hB1U) (hY.trans hB2U)) hp_in
          exact (Finset.mem_erase.mp hpU).1 rfl
      rw [Finset.card_univ, Fintype.card_coe, hS_card] at hle
      exact hle
    · -- Case |B₁ ∩ B₂| = 1: 2 * 2 * 5 = 20 common members
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hi1
      have hu12 : u ∈ B₁ ∩ B₂ := hu_eq ▸ Finset.mem_singleton_self u
      obtain ⟨huB₁, huB₂⟩ := Finset.mem_inter.mp hu12
      let A₁ := B₁.erase u
      let A₂ := B₂.erase u
      let R := U \ (B₁ ∪ B₂)
      have hA₁_card : A₁.card = 2 := by rw [Finset.card_erase_of_mem huB₁, hB₁]
      have hA₂_card : A₂.card = 2 := by rw [Finset.card_erase_of_mem huB₂, hB₂]
      have hunion_card : (B₁ ∪ B₂).card = 5 := by
        have he := Finset.card_union_add_card_inter B₁ B₂
        omega
      have hR_card : R.card = 5 := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hB1U hB2U), hU, hunion_card]
      let S := (A₁ ×ˢ A₂) ×ˢ R
      have hS_card : S.card = 20 := by
        rw [Finset.card_product, Finset.card_product, hA₁_card, hA₂_card, hR_card]
      have hmem_disj : ∀ (a b r : Fin 11), a ∈ A₁ → b ∈ A₂ → r ∈ R →
          a ∉ B₂ ∧ b ∉ B₁ ∧ r ∉ B₁ ∧ r ∉ B₂ ∧ u ≠ a ∧ u ≠ b ∧ u ≠ r ∧ a ≠ b ∧ a ≠ r ∧ b ≠ r := by
        intro a b r ha hb hr
        obtain ⟨hau, haB₁⟩ := Finset.mem_erase.mp ha
        obtain ⟨hbu, hbB₂⟩ := Finset.mem_erase.mp hb
        obtain ⟨_, hr_not⟩ := Finset.mem_sdiff.mp hr
        obtain ⟨hrB₁, hrB₂⟩ := Finset.notMem_union.mp hr_not
        have haB₂ : a ∉ B₂ := fun h => hau (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_inter.mpr ⟨haB₁, h⟩))
        have hbB₁ : b ∉ B₁ := fun h => hbu (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_inter.mpr ⟨h, hbB₂⟩))
        refine ⟨haB₂, hbB₁, hrB₁, hrB₂, Ne.symm hau, Ne.symm hbu,
          fun e => hrB₁ (e ▸ huB₁), fun e => haB₂ (e ▸ hbB₂),
          fun e => hrB₁ (e ▸ haB₁), fun e => hrB₂ (e ▸ hbB₂)⟩
      let f : {Q // Q ∈ S} → Vertex 11 := fun Q =>
        ⟨{u, Q.1.1.1, Q.1.1.2, Q.1.2}, by
          obtain ⟨hab, hr⟩ := Finset.mem_product.mp Q.2
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
          obtain ⟨_, _, _, _, hua, hub, hur, hab', har, hbr⟩ := hmem_disj _ _ _ ha hb hr
          rw [Finset.card_insert_of_notMem (by simp [hua, hub, hur]),
              Finset.card_insert_of_notMem (by simp [hab', har]),
              Finset.card_insert_of_notMem (by simp [hbr]),
              Finset.card_singleton]⟩
      have hf_inj : Set.InjOn f ↑(Finset.univ : Finset {Q // Q ∈ S}) := by
        intro Q₁ _ Q₂ _ heq
        have hval : (f Q₁).val = (f Q₂).val := congrArg Subtype.val heq
        obtain ⟨hab₁, hr₁⟩ := Finset.mem_product.mp Q₁.2
        obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hab₁
        obtain ⟨hab₂, hr₂⟩ := Finset.mem_product.mp Q₂.2
        obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hab₂
        obtain ⟨ha1_not2, hb1_not1, hr1_not1, hr1_not2, hu_a1, hu_b1, hu_r1, ha1_b1, ha1_r1, hb1_r1⟩ :=
          hmem_disj _ _ _ ha₁ hb₁ hr₁
        obtain ⟨ha2_not2, hb2_not1, hr2_not1, hr2_not2, hu_a2, hu_b2, hu_r2, _, _, _⟩ :=
          hmem_disj _ _ _ ha₂ hb₂ hr₂
        have ha_eq : Q₁.1.1.1 = Q₂.1.1.1 := by
          have hm : Q₁.1.1.1 ∈ (f Q₂).val := hval ▸ (by simp [f])
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (hu_a1 h.symm).elim
          · exact h
          · exact (hb2_not1 (h ▸ (Finset.mem_erase.mp ha₁).2)).elim
          · exact (hr2_not1 (h ▸ (Finset.mem_erase.mp ha₁).2)).elim
        have hb_eq : Q₁.1.1.2 = Q₂.1.1.2 := by
          have hm : Q₁.1.1.2 ∈ (f Q₂).val := hval ▸ (by simp [f])
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (hu_b1 h.symm).elim
          · exact (ha2_not2 (h ▸ (Finset.mem_erase.mp hb₁).2)).elim
          · exact h
          · exact (hr2_not2 (h ▸ (Finset.mem_erase.mp hb₁).2)).elim
        have hr_eq : Q₁.1.2 = Q₂.1.2 := by
          have hm : Q₁.1.2 ∈ (f Q₂).val := hval ▸ (by simp [f])
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h | h
          · exact (hu_r1 h.symm).elim
          · exact (hr1_not1 (h ▸ (Finset.mem_erase.mp ha₂).2)).elim
          · exact (hr1_not2 (h ▸ (Finset.mem_erase.mp hb₂).2)).elim
          · exact h
        apply Subtype.ext
        exact Prod.ext (Prod.ext ha_eq hb_eq) hr_eq
      have hle : (Finset.univ : Finset {Q // Q ∈ S}).card ≤ Target.card := by
        refine Finset.card_le_card_of_injOn f ?_ hf_inj
        intro Q _
        obtain ⟨hab, hr⟩ := Finset.mem_product.mp Q.2
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨_, _, _, _, hua, hub, _, _, _, _⟩ := hmem_disj _ _ _ ha hb hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
        · have hsub : ({u, Q.1.1.1} : Finset (Fin 11)) ⊆ (f Q).val ∩ B₁ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨by simp [f], huB₁⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_inter.mpr ⟨by simp [f], (Finset.mem_erase.mp ha).2⟩
          rw [← Finset.card_pair hua]
          exact Finset.card_le_card hsub
        · have hsub : ({u, Q.1.1.2} : Finset (Fin 11)) ⊆ (f Q).val ∩ B₂ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨by simp [f], huB₂⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_inter.mpr ⟨by simp [f], (Finset.mem_erase.mp hb).2⟩
          rw [← Finset.card_pair hub]
          exact Finset.card_le_card hsub
        · intro hp_in
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hp_in
          rcases hp_in with h | h | h | h
          · exact hp₁ (h ▸ huB₁)
          · exact hp₁ (h ▸ (Finset.mem_erase.mp ha).2)
          · exact hp₂ (h ▸ (Finset.mem_erase.mp hb).2)
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hr).1).1 h.symm
      rw [Finset.card_univ, Fintype.card_coe, hS_card] at hle
      omega

/-- Extract the unique weight-1 point `p` when `∑ i, w i = 1`. -/
private theorem unique_weight_one (w : PointWeight 11) (hw : (∑ i, w i) = 1) :
    ∃ p : Fin 11, w p = 1 ∧ (∀ i : Fin 11, i ≠ p → w i = 0) ∧
      ∀ A : Vertex 11, weightedDemand 1 w A = if p ∈ A.val then 2 else 1 := by
  unfold PointWeight at w
  have hex : ∃ p : Fin 11, 1 ≤ w p := by
    by_contra h
    push Not at h
    have hz : ∀ i : Fin 11, w i = 0 := fun i => by have := h i; omega
    simp [hz] at hw
  obtain ⟨p, hp1⟩ := hex
  have hple : w p ≤ ∑ i : Fin 11, w i :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hwp : w p = 1 := by omega
  have hother : ∀ i : Fin 11, i ≠ p → w i = 0 := by
    intro i hip
    have hpair : ({p, i} : Finset (Fin 11)).sum w ≤ ∑ j : Fin 11, w j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ ({p, i} : Finset (Fin 11)), w x) ≤ ∑ j : Fin 11, w j at hpair
    rw [Finset.sum_pair hip.symm] at hpair
    omega
  refine ⟨p, hwp, hother, ?_⟩
  intro A
  unfold weightedDemand
  have hsumA : A.val.sum w = if p ∈ A.val then 1 else 0 := by
    change (∑ i ∈ A.val, w i) = if p ∈ A.val then 1 else 0
    have hcongr : (∑ i ∈ A.val, w i) = ∑ i ∈ A.val, (if i = p then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hip : i = p
      · subst hip; simp [hwp]
      · simp [hip, hother i hip]
    rw [hcongr, Finset.sum_ite_eq']
  rw [hsumA]
  split_ifs <;> rfl

/-- Circular obstruction. If `shortfall ≤ 2` and some color `c` has all
its `p`-avoiding members sharing a pair `{y, z}` (`y ≠ z`), removing `c` and choosing a circular
ordering `σ` making `y, z` adjacent and all `≤ 2` deficient vertices unstable contradicts `sg11_uncolorable`. -/
private theorem no_pair_off_heavy (w : PointWeight 11) (p : Fin 11)
    (hdemand : ∀ A : Vertex 11, weightedDemand 1 w A = if p ∈ A.val then 2 else 1)
    (P : PaletteAssignment 11 5) (hp : Separated P)
    (hl : shortfall (weightedDemand 1 w) P ≤ 2)
    (c : Fin 5) (y z : Fin 11) (hyz : y ≠ z)
    (hpair : ∀ B ∈ colorClass P c, p ∉ B.val → y ∈ B.val ∧ z ∈ B.val) : False := by
  have hD : (deficient (weightedDemand 1 w) P).card ≤ 2 :=
    (deficient_le_shortfall (weightedDemand 1 w) P).trans hl
  obtain ⟨σ, hyz_adj, havoid⟩ := pair_and_avoid_two y z hyz _ hD
  obtain ⟨g, hg⟩ := keep_complement (t := 4) ({c} : Finset (Fin 5)) (by simp)
  let Q : PaletteAssignment 11 4 := fun A => Finset.univ.filter fun j => g j ∈ P A
  have hq : Separated Q := by
    intro A B hAB
    exact Finset.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp (hp hAB)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  obtain ⟨A, hAst, hQA⟩ := sg11_uncolorable σ Q hq
  have hsub : P A ⊆ {c} := by
    intro j hj
    rw [← hg]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
    intro hmap
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hmap
    have hkQ : k ∈ Q A := Finset.mem_filter.mpr ⟨hk, hj⟩
    rw [hQA] at hkQ
    exact Finset.notMem_empty k hkQ
  have hcard_le1 : (P A).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hcov : weightedDemand 1 w A ≤ (P A).card := by
    by_contra! hlt
    exact havoid A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hlt⟩) hAst
  rw [hdemand A] at hcov
  by_cases hpA : p ∈ A.val
  · simp only [hpA, ↓reduceIte] at hcov
    omega
  · simp only [hpA, ↓reduceIte] at hcov
    have hPA_eq : P A = {c} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)
    have hcA : A ∈ colorClass P c := by
      rw [mem_colorClass_iff, hPA_eq]
      exact Finset.mem_singleton_self c
    obtain ⟨hyA, hzA⟩ := hpair A hcA hpA
    exact (hAst y hyA z hzA).1 hyz_adj

/-- Restricting away a color `c` centered at a weight-0 point `x ≠ p` with `≤ 7` eccentric members
leaves 4 restrictions of `General` families on 10 points (each `≤ 70`), contradicting demand `294`. -/
private theorem no_eccentric_other (w : PointWeight 11) (hw : (∑ i, w i) = 1)
    (P : PaletteAssignment 11 5) (hp : Separated P)
    (hl : shortfall (weightedDemand 1 w) P ≤ 2)
    (hgen : ∀ j : Fin 5, K4.Shape.General (colorClass P j))
    (c : Fin 5) (x : Fin 11) (hwx : w x = 0)
    (hout : K4.Sieve.outside P c x ≤ 7) : False := by
  classical
  obtain ⟨e, he⟩ := keep_complement (t := 10) ({x} : Finset (Fin 11)) (by simp)
  obtain ⟨g, hg⟩ := keep_complement (t := 4) ({c} : Finset (Fin 5)) (by simp)
  let v : PointWeight 10 := fun i => w (e i)
  let zf : Fin 5 → Fin 11 := fun _ => x
  have hf : Fits w v e g zf := by
    intro i
    have hne : x ≠ e i := by
      intro h
      have hmem : e i ∈ removed e := by rw [he, ← h]; simp
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [hg]
    simp [zf, hne, v]
  set Q := restrictPalette P e g
  have hshort := restrict_shortfall 1 P hf
  rw [hg, Finset.sum_singleton] at hshort
  change shortfall (weightedDemand 1 v) Q ≤
    shortfall (weightedDemand 1 w) P + K4.Sieve.outside P c x at hshort
  have hv_sum : (∑ i : Fin 10, v i) = 1 := by
    have heq : Finset.univ.map e = (Finset.univ : Finset (Fin 11)).erase x := by
      ext i
      have hi : i ∈ removed e ↔ i = x := by rw [he]; simp
      simp only [removed, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      simp [Finset.mem_erase, ← hi]
    change (∑ i : Fin 10, w (e i)) = 1
    have hl_map := Finset.sum_map (Finset.univ : Finset (Fin 10)) e w
    rw [heq] at hl_map
    have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 11)) w (Finset.mem_univ x)
    rw [hwx, Nat.add_zero, hw] at hs
    exact hl_map.symm.trans hs
  have hQ_bound : ∀ j : Fin 4, (colorClass Q j).card ≤ 70 := by
    intro j
    by_cases h65 : (colorClass Q j).card ≤ 65
    · omega
    · have hgt : K4.Sieve.general 10 - (10 - 5) < (colorClass (restrictPalette P e g) j).card := by
        change K4.Sieve.general 10 - 5 < (colorClass Q j).card
        rw [show K4.Sieve.general 10 = 70 by decide]
        omega
      have hret := K4.Shape.retained_general P hp e g j (hgen (g j)) (by decide) hgt
      exact (general_10_le _ (colorClass_isIntersecting Q (hp.restrict e g) j) hret).trans
        (by decide : K4.Sieve.general 10 ≤ 70)
  have htally := K4.Sieve.tally v Q
  rw [hv_sum, show K4.Sieve.demand 10 1 = 294 by decide] at htally
  have hcb := K4.Sieve.class_bound Q Finset.univ 70 (fun j _ => hQ_bound j)
  rw [Finset.card_univ, Fintype.card_fin] at hcb
  omega

/-- On 11 points with total point weight `D = 1`,
any 5 separated color classes incur a shortfall of at least 3. -/
theorem eleven_one_shortfall (w : PointWeight 11) (hw : (∑ i, w i) = 1)
    (P : PaletteAssignment 11 5) (hp : Separated P) :
    3 ≤ shortfall (weightedDemand 1 w) P := by
  classical
  by_contra! hl_lt
  have hl : shortfall (weightedDemand 1 w) P ≤ 2 := by omega
  obtain ⟨p, hwp, hother, hdemand⟩ := unique_weight_one w hw
  -- Step 1: Every color class is General (no near-stars)
  have hgen : ∀ c : Fin 5, K4.Shape.General (colorClass P c) := by
    intro c x
    by_contra! hnear
    have hout1 : K4.Sieve.outside P c x ≤ 1 := by
      unfold K4.Sieve.outside; omega
    obtain ⟨m, v, Q, hsepQ, hcost, hbranch⟩ := K4.Sieve.peel w P hp c x
    rcases hbranch with ⟨_, hm10, hv1⟩ | ⟨_, hm11, hv0⟩
    · have hm_eq : m = 10 := by omega
      subst hm_eq
      have h10 := K4.Ten.four_shortfall v (by omega) Q hsepQ
      omega
    · subst hm11
      have h11 := eleven_low_zero v Q hsepQ
      omega
  -- Step 2: Classify all 5 colors by trichotomy_11, eliminating PairEccentric and p ∈ B
  have htri : ∀ c : Fin 5,
      (∃ B : Finset (Fin 11), B.card = 3 ∧ p ∉ B ∧ colorClass P c ⊆ triFamily B) ∨
      (colorClass P c).card ≤ 88 := by
    intro c
    rcases trichotomy_11 (colorClass P c) (colorClass_isIntersecting P hp c) (hgen c) with
      ⟨x, y, z, hyz, hout7, hpair⟩ | ⟨B, hB3, hsubB⟩ | h88
    · by_cases hxp : x = p
      · subst hxp
        exact (no_pair_off_heavy w x hdemand P hp hl c y z hyz hpair).elim
      · exact (no_eccentric_other w hw P hp hl hgen c x (hother x hxp) hout7).elim
    · by_cases hpB : p ∈ B
      · have h2 : (B.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpB, hB3]
        obtain ⟨y, z, hyz, heq_yz⟩ := Finset.card_eq_two.mp h2
        have hpair : ∀ A ∈ colorClass P c, p ∉ A.val → y ∈ A.val ∧ z ∈ A.val := by
          intro A hAc hpA
          have hinter : A.val ∩ (B.erase p) = A.val ∩ B := by
            ext u
            simp only [Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨huA, _, huB⟩; exact ⟨huA, huB⟩
            · rintro ⟨huA, huB⟩; exact ⟨huA, fun e => hpA (e ▸ huA), huB⟩
          have hcard2 : 2 ≤ (A.val ∩ {y, z}).card := by
            rw [← heq_yz, hinter]
            exact hsubB A hAc
          have hsub_yz : {y, z} ⊆ A.val := by
            have heq : A.val ∩ {y, z} = {y, z} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by rw [Finset.card_pair hyz]; exact hcard2)
            rw [← heq]
            exact Finset.inter_subset_left
          exact ⟨hsub_yz (by simp : y ∈ ({y, z} : Finset (Fin 11))),
            hsub_yz (by simp : z ∈ ({y, z} : Finset (Fin 11)))⟩
        exact (no_pair_off_heavy w p hdemand P hp hl c y z hyz hpair).elim
      · left
        refine ⟨B, hB3, hpB, ?_⟩
        intro A hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ A, hsubB A hA⟩
    · exact Or.inr h88
  -- Step 3: Expand triangle colors to full T(B) and count overlap excess away from p
  let K : Finset (Fin 5) := Finset.univ.filter fun c => ¬ ((colorClass P c).card ≤ 88)
  have hexB : ∀ c : Fin 5, ∃ B : Finset (Fin 11),
      c ∈ K → B.card = 3 ∧ p ∉ B ∧ colorClass P c ⊆ triFamily B := by
    intro c
    by_cases hcK : c ∈ K
    · have hnot88 : ¬ ((colorClass P c).card ≤ 88) := (Finset.mem_filter.mp hcK).2
      rcases htri c with ⟨B, hB3, hpB, hsub⟩ | h88
      · exact ⟨B, fun _ => ⟨hB3, hpB, hsub⟩⟩
      · exact (hnot88 h88).elim
    · exact ⟨∅, fun h => (hcK h).elim⟩
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice hexB
  let F' : Fin 5 → ColorFamily 11 := fun c => if c ∈ K then triFamily (B c) else colorClass P c
  let P' : PaletteAssignment 11 5 := palettesOf F'
  have hPA_sub : ∀ A : Vertex 11, P A ⊆ P' A := by
    intro A c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
    unfold F'
    split_ifs with hcK
    · exact (hB c hcK).2.2 ((mem_colorClass_iff P c A).mpr hc)
    · exact (mem_colorClass_iff P c A).mpr hc
  have hl' : shortfall (weightedDemand 1 w) P' ≤ 2 := by
    refine le_trans ?_ hl
    unfold shortfall
    exact Finset.sum_le_sum fun A _ => Nat.sub_le_sub_left (Finset.card_le_card (hPA_sub A)) _
  have hcolorP' : ∀ c : Fin 5, colorClass P' c = F' c := by
    intro c
    ext A
    simp [colorClass, P', palettesOf]
  set a := K.card
  have ha_le5 : a ≤ 5 := (Finset.card_le_univ K).trans (by simp)
  have hsum_F' : (∑ A : Vertex 11, (P' A).card) ≤ 92 * a + 88 * (5 - a) := by
    rw [← total_colorClass_card_eq_total_palette_card P', ← Finset.sum_add_sum_compl K]
    have hK_sum : (∑ c ∈ K, (colorClass P' c).card) ≤ 92 * a := by
      have hle : ∀ c ∈ K, (colorClass P' c).card ≤ 92 := by
        intro c hcK
        rw [hcolorP' c]
        simp only [F', hcK, ↓reduceIte]
        exact triFamily_card_le_92 (B c) (hB c hcK).1
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const]
      simp [a, Nat.mul_comm]
    have hKc_sum : (∑ c ∈ Kᶜ, (colorClass P' c).card) ≤ 88 * (5 - a) := by
      have hle : ∀ c ∈ Kᶜ, (colorClass P' c).card ≤ 88 := by
        intro c hcKc
        have hnotK : c ∉ K := Finset.mem_compl.mp hcKc
        rw [hcolorP' c]
        simp only [F', hnotK, ↓reduceIte]
        by_contra! hgt
        exact hnotK (Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩)
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin]
      simp [a, Nat.mul_comm]
    omega
  have hdem_sum : (∑ A : Vertex 11, weightedDemand 1 w A) = 450 := by
    rw [weightedDemand_sum_closed 1 w, hw]
    decide
  have hexcess_id :
      (∑ A : Vertex 11, weightedDemand 1 w A) +
        (∑ A : Vertex 11, ((P' A).card - weightedDemand 1 w A)) =
      (∑ A : Vertex 11, (P' A).card) + shortfall (weightedDemand 1 w) P' := by
    unfold shortfall
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => by omega
  have ha2 : 2 ≤ a := by omega
  have hexcess_ub : (∑ A : Vertex 11, ((P' A).card - weightedDemand 1 w A)) ≤ 4 * a - 8 := by
    omega
  obtain ⟨c₀, hc₀K⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  let K' := K.erase c₀
  have hK'_card : K'.card = a - 1 := Finset.card_erase_of_mem hc₀K
  have hpointwise : ∀ A : Vertex 11,
      (if p ∉ A.val ∧ c₀ ∈ P' A then (K'.filter fun c => c ∈ P' A).card else 0) ≤
        (P' A).card - weightedDemand 1 w A := by
    intro A
    split_ifs with hcond
    · obtain ⟨hpA, hc₀A⟩ := hcond
      have hd1 : weightedDemand 1 w A = 1 := by
        rw [hdemand A]; simp [hpA]
      rw [hd1]
      have hsub_erase : (K'.filter fun c => c ∈ P' A) ⊆ (P' A).erase c₀ := by
        intro c hc
        obtain ⟨hcK', hcA⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hcK').1, hcA⟩
      exact (Finset.card_le_card hsub_erase).trans (by rw [Finset.card_erase_of_mem hc₀A])
    · exact Nat.zero_le _
  have hoverlap_sum :
      (∑ c ∈ K', ((triFamily (B c₀) ∩ triFamily (B c)).filter fun A => p ∉ A.val).card) ≤
        ∑ A : Vertex 11, ((P' A).card - weightedDemand 1 w A) := by
    refine le_trans ?_ (Finset.sum_le_sum fun A _ => hpointwise A)
    have hswap :
        (∑ A : Vertex 11, if p ∉ A.val ∧ c₀ ∈ P' A then (K'.filter fun c => c ∈ P' A).card else 0) =
        ∑ c ∈ K', ((triFamily (B c₀) ∩ triFamily (B c)).filter fun A => p ∉ A.val).card := by
      calc
        _ = ∑ A : Vertex 11, ∑ c ∈ K', if p ∉ A.val ∧ c₀ ∈ P' A ∧ c ∈ P' A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hcond : p ∉ A.val ∧ c₀ ∈ P' A
          · rcases hcond with ⟨hpA, hc₀A⟩
            simp [hpA, hc₀A, Finset.card_filter]
          · simp only [hcond, ↓reduceIte]
            symm
            apply Finset.sum_eq_zero
            intro c _
            have hf : ¬ (p ∉ A.val ∧ c₀ ∈ P' A ∧ c ∈ P' A) :=
              fun h => hcond ⟨h.1, h.2.1⟩
            simp [hf]
        _ = ∑ c ∈ K', ∑ A : Vertex 11, if p ∉ A.val ∧ c₀ ∈ P' A ∧ c ∈ P' A then 1 else 0 :=
          Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun c hcK' => ?_
          have hcK : c ∈ K := Finset.mem_of_mem_erase hcK'
          have h0 : ∀ A : Vertex 11, (c₀ ∈ P' A) ↔ A ∈ triFamily (B c₀) := by
            intro A
            rw [← mem_colorClass_iff, hcolorP' c₀]
            simp [F', hc₀K]
          have h1 : ∀ A : Vertex 11, (c ∈ P' A) ↔ A ∈ triFamily (B c) := by
            intro A
            rw [← mem_colorClass_iff, hcolorP' c]
            simp [F', hcK]
          have hfilt_eq :
              ((triFamily (B c₀) ∩ triFamily (B c)).filter fun A => p ∉ A.val) =
              Finset.univ.filter fun A : Vertex 11 => p ∉ A.val ∧ c₀ ∈ P' A ∧ c ∈ P' A := by
            ext A
            simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and, h0 A, h1 A]
            exact ⟨fun ⟨⟨h1', h2'⟩, hp'⟩ => ⟨hp', h1', h2'⟩,
              fun ⟨hp', h1', h2'⟩ => ⟨⟨h1', h2'⟩, hp'⟩⟩
          rw [hfilt_eq, Finset.card_filter]
    rw [hswap]
  have hoverlap_lb :
      9 * (a - 1) ≤ ∑ c ∈ K', ((triFamily (B c₀) ∩ triFamily (B c)).filter fun A => p ∉ A.val).card := by
    have h9 : ∀ c ∈ K', 9 ≤ ((triFamily (B c₀) ∩ triFamily (B c)).filter fun A => p ∉ A.val).card := by
      intro c hcK'
      have hcK : c ∈ K := Finset.mem_of_mem_erase hcK'
      exact triangle_overlap_ge_nine p (B c₀) (B c)
        (hB c₀ hc₀K).1 (hB c hcK).1 (hB c₀ hc₀K).2.1 (hB c hcK).2.1
    calc
      9 * (a - 1) = ∑ _c ∈ K', 9 := by rw [Finset.sum_const, hK'_card]; simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum h9
  omega

end K4.Eleven

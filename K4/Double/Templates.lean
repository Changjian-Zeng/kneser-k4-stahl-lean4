import K4.Audit.Transfer

namespace K4.Double

/-- Three pair-stars and their exceptional members on `m` vertices.
An intersecting 4-family `family` of size `≤ general m` equipped with 3 distinct
pairwise-intersecting 2-edges `edges 0, edges 1, edges 2` whose full pair-stars lie in `family`,
with at most `m - 4` extra members outside those three pair-stars, and obeying the ordinary
subset capacity bound `general V.card` whenever `10 ≤ V.card` and all 3 edges lie in `V`. -/
structure EdgeTemplate (m : ℕ) where
  family : ColorFamily m
  isIntersecting : IsIntersecting family
  edges : Fin 3 → Finset (Fin m)
  edge_card : ∀ k : Fin 3, (edges k).card = 2
  edge_inj : Function.Injective edges
  edge_meet : ∀ j k : Fin 3, ¬ Disjoint (edges j) (edges k)
  family_le : family.card ≤ K4.Sieve.general m
  pair_star : ∀ (k : Fin 3) (A : Vertex m), edges k ⊆ A.val → A ∈ family
  extra_le : (family.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)).card ≤ m - 4
  ord_cap : ∀ (V : Finset (Fin m)), 10 ≤ V.card → (∀ k : Fin 3, edges k ⊆ V) →
    (family.filter fun A => A.val ⊆ V).card ≤ K4.Sieve.general V.card

private theorem general_tri_ident {k : ℕ} (hk10 : 10 ≤ k) (hk15 : k ≤ 15) :
    3 * (k - 3).choose 2 + (k - 3).choose 1 ≤ K4.Sieve.general k := by
  rcases (show k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem general_star_ident {k : ℕ} (hk10 : 10 ≤ k) (hk15 : k ≤ 15) :
    (k - 1).choose 3 - (k - 4).choose 3 + (k - 4) ≤ K4.Sieve.general k := by
  rcases (show k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem exists_other_fin3 (j k : Fin 3) : ∃ l : Fin 3, l ≠ j ∧ l ≠ k := by
  revert j k
  decide

private theorem small_ecc_P2_le {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15) :
    (m - 1).choose 3 + 2 + (m - 7).choose 3 ≤
      (K4.Sieve.general m - (m - 5)) + 2 * (m - 5).choose 3 := by
  rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem small_ecc_P3_le {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15) :
    (m - 1).choose 3 + (m - 4) + (m - 7).choose 3 ≤
      (K4.Sieve.general m - (m - 5)) + 2 * (m - 5).choose 3 + (m - 7) := by
  rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem small_ecc_P5_le {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15) :
    (m - 1).choose 3 + 5 + 2 * (m - 6).choose 3 ≤
      (K4.Sieve.general m - (m - 5)) + 3 * (m - 5).choose 3 := by
  rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- Triangle template on a 3-element core `B` (`12 ≤ m ≤ 15`): all 4-sets meeting `B` in `≥ 2` points. -/
noncomputable def triTemplate {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (B : Finset (Fin m)) (hB : B.card = 3) : EdgeTemplate m := by
  let eB : ↥B ≃ Fin 3 := Finset.equivFinOfCardEq hB
  let b : Fin 3 → Fin m := fun k => (eB.symm k).val
  have hb_mem : ∀ k : Fin 3, b k ∈ B := fun k => (eB.symm k).property
  have hb_inj : Function.Injective b := fun j k h => eB.symm.injective (Subtype.ext h)
  have hB_surj : ∀ x ∈ B, ∃ k : Fin 3, b k = x := fun x hx =>
    ⟨eB ⟨x, hx⟩, by change (eB.symm (eB ⟨x, hx⟩)).val = x; rw [Equiv.symm_apply_apply]⟩
  let edges : Fin 3 → Finset (Fin m) := fun k => B.erase (b k)
  let fam : ColorFamily m := Finset.univ.filter fun A => 2 ≤ (A.val ∩ B).card
  have hedge_card : ∀ k : Fin 3, (edges k).card = 2 := by
    intro k
    change (B.erase (b k)).card = 2
    rw [Finset.card_erase_of_mem (hb_mem k), hB]
  have hedge_inj : Function.Injective edges := by
    intro j k heq
    by_contra hjk
    have hmem : b j ∈ edges k :=
      Finset.mem_erase.mpr ⟨fun e => hjk (hb_inj e), hb_mem j⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hedge_meet : ∀ j k : Fin 3, ¬ Disjoint (edges j) (edges k) := by
    intro j k hd
    obtain ⟨l, hlj, hlk⟩ := exists_other_fin3 j k
    have h1 : b l ∈ edges j := Finset.mem_erase.mpr ⟨fun e => hlj (hb_inj e), hb_mem l⟩
    have h2 : b l ∈ edges k := Finset.mem_erase.mpr ⟨fun e => hlk (hb_inj e), hb_mem l⟩
    exact Finset.disjoint_left.mp hd h1 h2
  have hpair_star : ∀ (k : Fin 3) (A : Vertex m), edges k ⊆ A.val → A ∈ fam := by
    intro k A hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ A, ?_⟩
    have hsubB : edges k ⊆ A.val ∩ B := Finset.subset_inter hsub (Finset.erase_subset _ _)
    have hc := Finset.card_le_card hsubB
    rw [hedge_card k] at hc
    exact hc
  have hno_extra : ∀ A ∈ fam, ∃ k : Fin 3, edges k ⊆ A.val := by
    intro A hA
    have h2 : 2 ≤ (A.val ∩ B).card := (Finset.mem_filter.mp hA).2
    have hdiff_le : (B \ (A.val ∩ B)).card ≤ 1 := by
      have hsub : A.val ∩ B ⊆ B := Finset.inter_subset_right
      have h := Finset.card_sdiff_add_card_eq_card hsub
      omega
    by_cases hemp : B \ (A.val ∩ B) = ∅
    · refine ⟨0, fun x hx => ?_⟩
      have hxB : x ∈ B := Finset.mem_of_mem_erase hx
      by_contra hxA
      have hmem : x ∈ B \ (A.val ∩ B) :=
        Finset.mem_sdiff.mpr ⟨hxB, fun h => hxA (Finset.mem_inter.mp h).1⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty x hmem
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨k, rfl⟩ := hB_surj x (Finset.mem_sdiff.mp hx).1
      refine ⟨k, fun y hy => ?_⟩
      obtain ⟨hy_ne, hyB⟩ := Finset.mem_erase.mp hy
      by_contra hyA
      have hy_diff : y ∈ B \ (A.val ∩ B) :=
        Finset.mem_sdiff.mpr ⟨hyB, fun h => hyA (Finset.mem_inter.mp h).1⟩
      have hpair_sub : ({b k, y} : Finset (Fin m)) ⊆ B \ (A.val ∩ B) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx
        · exact (Finset.mem_singleton.mp hz') ▸ hy_diff
      have hc := (Finset.card_le_card hpair_sub).trans hdiff_le
      rw [Finset.card_pair (Ne.symm hy_ne)] at hc
      omega
  have hcap : ∀ (V : Finset (Fin m)), 10 ≤ V.card → B ⊆ V →
      (fam.filter fun A => A.val ⊆ V).card ≤ K4.Sieve.general V.card := by
    intro V hV10 hBV
    have hV15 : V.card ≤ 15 := (Finset.card_le_univ V).trans (by rw [Fintype.card_fin]; exact hm15)
    let R := V \ B
    have hR_card : R.card = V.card - 3 := by
      rw [Finset.card_sdiff_of_subset hBV, hB]
    let U2 : Finset (Finset (Fin m)) :=
      (Finset.univ : Finset (Fin 3)).biUnion fun k =>
        (R.powersetCard 2).image fun Y => edges k ∪ Y
    let U3 : Finset (Finset (Fin m)) :=
      (R.powersetCard 1).image fun Y => B ∪ Y
    have hsub : (fam.filter fun A => A.val ⊆ V).image Subtype.val ⊆ U2 ∪ U3 := by
      intro X hX
      obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hA_fam, hAV⟩ := Finset.mem_filter.mp hAf
      have h2 : 2 ≤ (A.val ∩ B).card := (Finset.mem_filter.mp hA_fam).2
      have hle3 : (A.val ∩ B).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hB])
      have hYR : A.val \ B ⊆ R := Finset.sdiff_subset_sdiff hAV (Finset.Subset.refl B)
      rcases (show (A.val ∩ B).card = 2 ∨ (A.val ∩ B).card = 3 by omega) with hEq2 | hEq3
      · obtain ⟨k, hk_sub⟩ := hno_extra A hA_fam
        have hk_eq : edges k = A.val ∩ B :=
          Finset.eq_of_subset_of_card_le (Finset.subset_inter hk_sub (Finset.erase_subset _ _))
            (by rw [hEq2, hedge_card k])
        apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨A.val \ B, ?_, ?_⟩⟩
        · refine Finset.mem_powersetCard.mpr ⟨hYR, ?_⟩
          have hs := Finset.card_sdiff_add_card_inter A.val B
          rw [A.property, hEq2] at hs
          omega
        · rw [hk_eq]
          ext z
          simp
      · have hBA : B ⊆ A.val := by
          have heq : A.val ∩ B = B :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hB, hEq3])
          rw [← heq]
          exact Finset.inter_subset_left
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨A.val \ B, ?_, Finset.union_sdiff_of_subset hBA⟩
        refine Finset.mem_powersetCard.mpr ⟨hYR, ?_⟩
        rw [Finset.card_sdiff_of_subset hBA, A.property, hB]
    have hcard_img : ((fam.filter fun A => A.val ⊆ V).image Subtype.val).card =
        (fam.filter fun A => A.val ⊆ V).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hU2 : U2.card ≤ 3 * (V.card - 3).choose 2 := by
      calc
        U2.card ≤ ∑ k : Fin 3, ((R.powersetCard 2).image fun Y => edges k ∪ Y).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin 3, (R.powersetCard 2).card :=
          Finset.sum_le_sum fun k _ => Finset.card_image_le
        _ = 3 * (V.card - 3).choose 2 := by simp [hR_card]
    have hU3 : U3.card ≤ (V.card - 3).choose 1 := by
      calc
        U3.card ≤ (R.powersetCard 1).card := Finset.card_image_le
        _ = (V.card - 3).choose 1 := by simp [hR_card]
    calc
      (fam.filter fun A => A.val ⊆ V).card
        = ((fam.filter fun A => A.val ⊆ V).image Subtype.val).card := hcard_img.symm
      _ ≤ (U2 ∪ U3).card := Finset.card_le_card hsub
      _ ≤ U2.card + U3.card := Finset.card_union_le U2 U3
      _ ≤ 3 * (V.card - 3).choose 2 + (V.card - 3).choose 1 := Nat.add_le_add hU2 hU3
      _ ≤ K4.Sieve.general V.card := general_tri_ident hV10 hV15
  refine
    { family := fam
      isIntersecting := ?_
      edges := edges
      edge_card := hedge_card
      edge_inj := hedge_inj
      edge_meet := hedge_meet
      family_le := ?_
      pair_star := hpair_star
      extra_le := ?_
      ord_cap := ?_ }
  · intro A₁ A₂ hA₁ hA₂ hd
    have h1 : 2 ≤ (A₁.val ∩ B).card := (Finset.mem_filter.mp hA₁).2
    have h2 : 2 ≤ (A₂.val ∩ B).card := (Finset.mem_filter.mp hA₂).2
    have hdB : Disjoint (A₁.val ∩ B) (A₂.val ∩ B) :=
      hd.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : (A₁.val ∩ B) ∪ (A₂.val ∩ B) ⊆ B :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdB, hB] at hc
    omega
  · have huniv : (fam.filter fun A => A.val ⊆ Finset.univ) = fam :=
      Finset.filter_true_of_mem fun A _ => Finset.subset_univ A.val
    rw [← huniv]
    have h10 : 10 ≤ (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hgen := hcap Finset.univ h10 (Finset.subset_univ B)
    rwa [Finset.card_univ, Fintype.card_fin] at hgen
  · have hemp : (fam.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun A hA hall => ?_
      obtain ⟨k, hk⟩ := hno_extra A hA
      exact hall k hk
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · intro V hV10 hedgesV
    have hBV : B ⊆ V := by
      intro x hx
      by_cases hx0 : x = b 0
      · subst hx0
        exact hedgesV 1 (Finset.mem_erase.mpr ⟨fun e => by
          have := hb_inj e; exact (by decide : (0 : Fin 3) ≠ 1) this, hb_mem 0⟩)
      · exact hedgesV 0 (Finset.mem_erase.mpr ⟨hx0, hx⟩)
    exact hcap V hV10 hBV

/-- Unified 3-star expansion (`baseStar x R ∪ F`): when an intersecting family `F` on `12 ≤ m ≤ 15`
points has `2 ≤ μ ≤ m - 4` eccentric members outside `x` and all of them contain the 3-set `R` (`x ∉ R`),
`baseStar x R ∪ F` forms a valid `EdgeTemplate m` containing `F` (uniformly covering expansions 1, 2, 3). -/
theorem commonTripleTemplate {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (F : ColorFamily m) (hi : IsIntersecting F) (x : Fin m) (R : Finset (Fin m))
    (hR : R.card = 3) (hxR : x ∉ R)
    (hmu2 : 2 ≤ (F.filter fun A => x ∉ A.val).card)
    (hmu_hi : (F.filter fun A => x ∉ A.val).card ≤ m - 4)
    (hall : ∀ B ∈ F, x ∉ B.val → R ⊆ B.val) :
    ∃ T : EdgeTemplate m, F ⊆ T.family := by
  classical
  let eR : ↥R ≃ Fin 3 := Finset.equivFinOfCardEq hR
  let r : Fin 3 → Fin m := fun k => (eR.symm k).val
  have hr_mem : ∀ k : Fin 3, r k ∈ R := fun k => (eR.symm k).property
  have hr_inj : Function.Injective r := fun j k h => eR.symm.injective (Subtype.ext h)
  have hR_surj : ∀ y ∈ R, ∃ k : Fin 3, r k = y := fun y hy =>
    ⟨eR ⟨y, hy⟩, by change (eR.symm (eR ⟨y, hy⟩)).val = y; rw [Equiv.symm_apply_apply]⟩
  have hxr_ne : ∀ k : Fin 3, x ≠ r k := fun k e => hxR (e ▸ hr_mem k)
  let edges : Fin 3 → Finset (Fin m) := fun k => {x, r k}
  let baseStar : ColorFamily m := Finset.univ.filter fun A => x ∈ A.val ∧ ¬ Disjoint A.val R
  let fam : ColorFamily m := baseStar ∪ F
  have hedge_card : ∀ k : Fin 3, (edges k).card = 2 :=
    fun k => Finset.card_pair (hxr_ne k)
  have hedge_inj : Function.Injective edges := by
    intro j k heq
    have hmem : r j ∈ edges k := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with hxj | hjk
    · exact ((hxr_ne j) hxj.symm).elim
    · exact hr_inj (Finset.mem_singleton.mp hjk)
  have hedge_meet : ∀ j k : Fin 3, ¬ Disjoint (edges j) (edges k) := by
    intro j k hd
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self x _) (Finset.mem_insert_self x _)
  have hbase_iff : ∀ A : Vertex m, A ∈ baseStar ↔ ∃ k : Fin 3, edges k ⊆ A.val := by
    intro A
    simp only [baseStar, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxA, hnd⟩
      obtain ⟨y, hyA, hyR⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨k, rfl⟩ := hR_surj y hyR
      refine ⟨k, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxA
      · exact (Finset.mem_singleton.mp hz') ▸ hyA
    · rintro ⟨k, hk⟩
      have hxA : x ∈ A.val := hk (by simp [edges])
      have hrA : r k ∈ A.val := hk (by simp [edges])
      exact ⟨hxA, Finset.not_disjoint_iff.mpr ⟨r k, hrA, hr_mem k⟩⟩
  set F_out := F.filter fun A => x ∉ A.val
  set F_disj := F.filter fun A => x ∈ A.val ∧ Disjoint A.val R
  let B_pts : Finset (Fin m) :=
    (Finset.univ \ insert x R).filter fun b => ∃ B ∈ F_out, B.val = insert b R
  have hB_form : ∀ B ∈ F_out, ∃ b ∈ B_pts, B.val = insert b R := by
    intro B hB
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    have hRB : R ⊆ B.val := hall B hBF hxB
    have hcard1 : (B.val \ R).card = 1 := by
      rw [Finset.card_sdiff_of_subset hRB, B.property, hR]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard1
    have hb_sdiff : b ∈ B.val \ R := by rw [hb_eq]; exact Finset.mem_singleton_self b
    obtain ⟨hbB, hbR⟩ := Finset.mem_sdiff.mp hb_sdiff
    have hbx : b ≠ x := fun e => hxB (e ▸ hbB)
    have hBval : B.val = insert b R := by
      rw [← Finset.union_sdiff_of_subset hRB, hb_eq, Finset.union_comm, Finset.singleton_union]
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩, B, hB, hBval⟩, hBval⟩
    simp [hbx, hbR]
  have hB_img : B_pts.image (fun b => insert b R) = F_out.image Subtype.val := by
    ext X
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨_, B, hB, hBval⟩ := Finset.mem_filter.mp hb
      exact ⟨B, hB, hBval⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨b, hb, hBval⟩ := hB_form B hB
      exact ⟨b, hb, hBval.symm⟩
  have hB_pts_card : B_pts.card = F_out.card := by
    have hinj : Set.InjOn (fun b => insert b R) ↑B_pts := by
      intro b₁ hb₁ b₂ hb₂ heq
      dsimp only at heq
      have hnot₁ : b₁ ∉ R := by
        have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₁).1).2
        exact fun hr => h (Finset.mem_insert_of_mem hr)
      have hmem : b₁ ∈ insert b₂ R := by rw [← heq]; exact Finset.mem_insert_self b₁ R
      rcases Finset.mem_insert.mp hmem with h12 | hR₁
      · exact h12
      · exact (hnot₁ hR₁).elim
    calc
      B_pts.card = (B_pts.image fun b => insert b R).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ = (F_out.image Subtype.val).card := by rw [hB_img]
      _ = F_out.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hdisj_contain : ∀ A ∈ F_disj, B_pts ⊆ A.val \ {x} := by
    intro A hA b hb
    obtain ⟨hAF, hxA, hdAR⟩ := Finset.mem_filter.mp hA
    obtain ⟨hbs, B, hB, hBval⟩ := Finset.mem_filter.mp hb
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    have hb_not_xR : b ∉ insert x R := (Finset.mem_sdiff.mp hbs).2
    have hbx : b ≠ x := fun e => hb_not_xR (e ▸ Finset.mem_insert_self x R)
    have hne : A ≠ B := fun e => hxB (e ▸ hxA)
    have hnd : ¬ Disjoint A.val B.val := fun hd => hne (hi hAF hBF hd)
    rw [hBval] at hnd
    have hbA : b ∈ A.val := by
      by_contra hnb
      exact hnd (Finset.disjoint_insert_right.mpr ⟨hnb, hdAR⟩)
    exact Finset.mem_sdiff.mpr ⟨hbA, Finset.notMem_singleton.mpr hbx⟩
  have hextra_V : ∀ (V : Finset (Fin m)), 10 ≤ V.card → x ∈ V → R ⊆ V →
      ((fam.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)).filter fun A => A.val ⊆ V).card ≤
        V.card - 4 := by
    intro V hV10 hxV hRV
    let ExV := (fam.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)).filter fun A => A.val ⊆ V
    have hsub_ex : ExV ⊆ (F_out.filter fun A => A.val ⊆ V) ∪ (F_disj.filter fun A => A.val ⊆ V) := by
      intro A hA
      obtain ⟨hAf, hAV⟩ := Finset.mem_filter.mp hA
      obtain ⟨hA_fam, hno_e⟩ := Finset.mem_filter.mp hAf
      have hnot_base : A ∉ baseStar := fun hb => by
        obtain ⟨k, hk⟩ := (hbase_iff A).mp hb
        exact hno_e k hk
      have hAF : A ∈ F := (Finset.mem_union.mp hA_fam).resolve_left hnot_base
      by_cases hxA : x ∈ A.val
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAF, hxA, ?_⟩, hAV⟩
        by_contra hnd
        exact hnot_base (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hxA, hnd⟩)
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAF, hxA⟩, hAV⟩
    have hxR_card : (insert x R).card = 4 := by
      rw [Finset.card_insert_of_notMem hxR, hR]
    have hxR_sub : insert x R ⊆ V := Finset.insert_subset hxV hRV
    have hV_sdiff_card : (V \ insert x R).card = V.card - 4 := by
      rw [Finset.card_sdiff_of_subset hxR_sub, hxR_card]
    have hout_V_le : (F_out.filter fun A => A.val ⊆ V).card ≤ V.card - 4 := by
      have himg_sub : (F_out.filter fun A => A.val ⊆ V).image Subtype.val ⊆
          (V \ insert x R).image (fun b => insert b R) := by
        intro X hX
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨hB_out, hBV⟩ := Finset.mem_filter.mp hBf
        obtain ⟨b, hb_pts, hBval⟩ := hB_form B hB_out
        have hbV : b ∈ V := hBV (by rw [hBval]; exact Finset.mem_insert_self b R)
        have hb_not : b ∉ insert x R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb_pts).1).2
        exact Finset.mem_image.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbV, hb_not⟩, hBval.symm⟩
      calc
        (F_out.filter fun A => A.val ⊆ V).card
          = ((F_out.filter fun A => A.val ⊆ V).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((V \ insert x R).image fun b => insert b R).card := Finset.card_le_card himg_sub
        _ ≤ (V \ insert x R).card := Finset.card_image_le
        _ = V.card - 4 := hV_sdiff_card
    have hbound : (F_out.filter fun A => A.val ⊆ V).card +
        (F_disj.filter fun A => A.val ⊆ V).card ≤ V.card - 4 := by
      by_cases h4 : 4 ≤ F_out.card
      · have hemp : F_disj = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
          have hxA : x ∈ A.val := (Finset.mem_filter.mp hA).2.1
          have hc := Finset.card_le_card (hdisj_contain A hA)
          rw [hB_pts_card, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxA),
            A.property, Finset.card_singleton] at hc
          omega
        rw [hemp]
        simp [hout_V_le]
      · rcases (show F_out.card = 2 ∨ F_out.card = 3 by omega) with hEq2 | hEq3
        · have hout2 : (F_out.filter fun A => A.val ⊆ V).card ≤ 2 :=
            (Finset.card_filter_le _ _).trans (by rw [hEq2])
          by_cases hBV : B_pts ⊆ V
          · let U6 := insert x R ∪ B_pts
            have hd_xR_B : Disjoint (insert x R) B_pts :=
              Finset.disjoint_left.mpr fun z hz hb =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2 hz
            have hU6_card : U6.card = 6 := by
              rw [Finset.card_union_of_disjoint hd_xR_B, hxR_card, hB_pts_card, hEq2]
            have hU6_sub : U6 ⊆ V := Finset.union_subset hxR_sub hBV
            let C3 := insert x B_pts
            have hx_not_B : x ∉ B_pts := fun hb =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2 (Finset.mem_insert_self x R)
            have hC3_card : C3.card = 3 := by
              rw [Finset.card_insert_of_notMem hx_not_B, hB_pts_card, hEq2]
            have hdisj_img : (F_disj.filter fun A => A.val ⊆ V).image Subtype.val ⊆
                ((V \ U6).powersetCard 1).image (fun Y => C3 ∪ Y) := by
              intro X hX
              obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp hX
              obtain ⟨hAd, hAV⟩ := Finset.mem_filter.mp hAf
              obtain ⟨_, hxA, hdAR⟩ := Finset.mem_filter.mp hAd
              have hC3_A : C3 ⊆ A.val := Finset.insert_subset hxA
                ((hdisj_contain A hAd).trans Finset.sdiff_subset)
              refine Finset.mem_image.mpr ⟨A.val \ C3, ?_, Finset.union_sdiff_of_subset hC3_A⟩
              refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
              · intro z hz
                obtain ⟨hzA, hzC3⟩ := Finset.mem_sdiff.mp hz
                refine Finset.mem_sdiff.mpr ⟨hAV hzA, ?_⟩
                intro hzU6
                rcases Finset.mem_union.mp hzU6 with hzxR | hzB
                · rcases Finset.mem_insert.mp hzxR with rfl | hzR
                  · exact hzC3 (Finset.mem_insert_self z B_pts)
                  · exact Finset.disjoint_left.mp hdAR hzA hzR
                · exact hzC3 (Finset.mem_insert_of_mem hzB)
              · rw [Finset.card_sdiff_of_subset hC3_A, A.property, hC3_card]
            have hdisj_V_le : (F_disj.filter fun A => A.val ⊆ V).card ≤ V.card - 6 := by
              calc
                (F_disj.filter fun A => A.val ⊆ V).card
                  = ((F_disj.filter fun A => A.val ⊆ V).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
                _ ≤ (((V \ U6).powersetCard 1).image fun Y => C3 ∪ Y).card :=
                    Finset.card_le_card hdisj_img
                _ ≤ ((V \ U6).powersetCard 1).card := Finset.card_image_le
                _ = V.card - 6 := by
                    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hU6_sub, hU6_card]
                    simp
            omega
          · have hemp : (F_disj.filter fun A => A.val ⊆ V) = ∅ := by
              refine Finset.filter_eq_empty_iff.mpr fun A hAd hAV => hBV ?_
              exact ((hdisj_contain A hAd).trans Finset.sdiff_subset).trans hAV
            rw [hemp, Finset.card_empty]
            omega
        · have hout3 : (F_out.filter fun A => A.val ⊆ V).card ≤ 3 :=
            (Finset.card_filter_le _ _).trans (by rw [hEq3])
          have hdisj1 : F_disj.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ => ?_
            have hx1 : x ∈ A₁.val := (Finset.mem_filter.mp hA₁).2.1
            have hx2 : x ∈ A₂.val := (Finset.mem_filter.mp hA₂).2.1
            have heq1 : B_pts = A₁.val \ {x} :=
              Finset.eq_of_subset_of_card_le (hdisj_contain A₁ hA₁) (by
                rw [hB_pts_card, hEq3, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx1),
                  A₁.property, Finset.card_singleton])
            have heq2 : B_pts = A₂.val \ {x} :=
              Finset.eq_of_subset_of_card_le (hdisj_contain A₂ hA₂) (by
                rw [hB_pts_card, hEq3, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx2),
                  A₂.property, Finset.card_singleton])
            apply Subtype.ext
            rw [← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx1),
                ← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx2),
                ← heq1, ← heq2]
          have hdisj_V1 : (F_disj.filter fun A => A.val ⊆ V).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans hdisj1
          omega
    exact (Finset.card_le_card hsub_ex).trans ((Finset.card_union_le _ _).trans hbound)
  have hcap_V : ∀ (V : Finset (Fin m)), 10 ≤ V.card → x ∈ V → R ⊆ V →
      (fam.filter fun A => A.val ⊆ V).card ≤ K4.Sieve.general V.card := by
    intro V hV10 hxV hRV
    have hV15 : V.card ≤ 15 := (Finset.card_le_univ V).trans (by rw [Fintype.card_fin]; exact hm15)
    let BaseV := baseStar.filter fun A => A.val ⊆ V
    let ExV := (fam.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)).filter fun A => A.val ⊆ V
    have hsub : fam.filter (fun A => A.val ⊆ V) ⊆ BaseV ∪ ExV := by
      intro A hAf
      obtain ⟨hA_fam, hAV⟩ := Finset.mem_filter.mp hAf
      by_cases hb : A ∈ baseStar
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hAV⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA_fam, ?_⟩, hAV⟩
        intro k hk
        exact hb ((hbase_iff A).mpr ⟨k, hk⟩)
    have hBaseV : BaseV.card ≤ (V.card - 1).choose 3 - (V.card - 4).choose 3 := by
      have hVx_card : (V \ {x}).card = V.card - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxV), Finset.card_singleton]
      have h3 : ((V \ {x}) ∩ R).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hR])
      have hb := K4.Shape.hit_bound BaseV {x} (V \ {x}) R 3 3 (by simp) h3
        (Finset.disjoint_singleton_left.mpr hxR)
        (fun A hA => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1)
        (fun A hA => Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hA).2 (Finset.Subset.refl _))
        (fun A hA => (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2)
      rw [hVx_card, show V.card - 1 - 3 = V.card - 4 by omega] at hb
      exact hb
    have hExV := hextra_V V hV10 hxV hRV
    calc
      (fam.filter fun A => A.val ⊆ V).card
        ≤ (BaseV ∪ ExV).card := Finset.card_le_card hsub
      _ ≤ BaseV.card + ExV.card := Finset.card_union_le BaseV ExV
      _ ≤ ((V.card - 1).choose 3 - (V.card - 4).choose 3) + (V.card - 4) :=
          Nat.add_le_add hBaseV hExV
      _ ≤ K4.Sieve.general V.card := general_star_ident hV10 hV15
  refine ⟨{
    family := fam
    isIntersecting := ?_
    edges := edges
    edge_card := hedge_card
    edge_inj := hedge_inj
    edge_meet := hedge_meet
    family_le := ?_
    pair_star := fun k A hsub => Finset.mem_union_left _ ((hbase_iff A).mpr ⟨k, hsub⟩)
    extra_le := ?_
    ord_cap := ?_
  }, Finset.subset_union_right⟩
  · intro A₁ A₂ hA₁ hA₂ hd
    rcases Finset.mem_union.mp hA₁ with hb₁ | hf₁ <;> rcases Finset.mem_union.mp hA₂ with hb₂ | hf₂
    · exact (Finset.disjoint_left.mp hd (Finset.mem_filter.mp hb₁).2.1
        (Finset.mem_filter.mp hb₂).2.1).elim
    · by_cases hx₂ : x ∈ A₂.val
      · exact (Finset.disjoint_left.mp hd (Finset.mem_filter.mp hb₁).2.1 hx₂).elim
      · have hR₂ := hall A₂ hf₂ hx₂
        exact ((Finset.mem_filter.mp hb₁).2.2 (hd.mono_right hR₂)).elim
    · by_cases hx₁ : x ∈ A₁.val
      · exact (Finset.disjoint_left.mp hd hx₁ (Finset.mem_filter.mp hb₂).2.1).elim
      · have hR₁ := hall A₁ hf₁ hx₁
        exact ((Finset.mem_filter.mp hb₂).2.2 ((hd.mono_left hR₁).symm)).elim
    · exact hi hf₁ hf₂ hd
  · have huniv : (fam.filter fun A => A.val ⊆ Finset.univ) = fam :=
      Finset.filter_true_of_mem fun A _ => Finset.subset_univ A.val
    rw [← huniv]
    have h10 : 10 ≤ (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hgen := hcap_V Finset.univ h10 (Finset.mem_univ x) (Finset.subset_univ R)
    rwa [Finset.card_univ, Fintype.card_fin] at hgen
  · have huniv : ((fam.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)).filter
        fun A => A.val ⊆ Finset.univ) =
        (fam.filter fun A => ∀ k : Fin 3, ¬ (edges k ⊆ A.val)) :=
      Finset.filter_true_of_mem fun A _ => Finset.subset_univ A.val
    rw [← huniv]
    have h10 : 10 ≤ (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hex := hextra_V Finset.univ h10 (Finset.mem_univ x) (Finset.subset_univ R)
    rwa [Finset.card_univ, Fintype.card_fin] at hex
  · intro V hV10 hedgesV
    have hxV : x ∈ V := hedgesV 0 (by simp [edges])
    have hRV : R ⊆ V := by
      intro y hy
      obtain ⟨k, rfl⟩ := hR_surj y hy
      exact hedgesV k (by simp [edges])
    exact hcap_V V hV10 hxV hRV

/-- Small eccentricity. Any intersecting 4-family `F` on `12 ≤ m ≤ 15` points
above the threshold `general m - (m - 5)` having a point `x` with `2 ≤ μ ≤ m - 4` eccentric members
is contained in an `EdgeTemplate m`. -/
theorem small_eccentric_template {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (F : ColorFamily m) (hi : IsIntersecting F)
    (hlarge : K4.Sieve.general m - (m - 5) < F.card)
    (x : Fin m)
    (hmu2 : 2 ≤ (F.filter fun A => x ∉ A.val).card)
    (hmu_hi : (F.filter fun A => x ∉ A.val).card ≤ m - 4) :
    ∃ T : EdgeTemplate m, F ⊆ T.family := by
  classical
  set F_in := F.filter fun A => x ∈ A.val
  set F_out := F.filter fun A => x ∉ A.val
  have hF_part : F_in.card + F_out.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A.val)
  let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)) \ {x}
  have hS_card : S.card = m - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]
  have hB_sub_S : ∀ B ∈ F_out, B.val ⊆ S := by
    intro B hB z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
      Finset.notMem_singleton.mpr fun e => (Finset.mem_filter.mp hB).2 (e ▸ hz)⟩
  have hC_card : ∀ B ∈ F_out, (S \ B.val).card = m - 5 := by
    intro B hB
    rw [Finset.card_sdiff_of_subset (hB_sub_S B hB), hS_card, B.property]
    omega
  have hforbid_bound : ∀ (Forb : Finset (Finset (Fin m))),
      Forb ⊆ S.powersetCard 3 →
      (∀ W ∈ Forb, ∀ A ∈ F_in, A.val \ {x} ≠ W) →
      F_in.card + Forb.card ≤ (m - 1).choose 3 := by
    intro Forb hForb_sub hForb_disj
    let G := F_in.image fun A => A.val \ {x}
    have hG_card : G.card = F_in.card := by
      apply Finset.card_image_of_injOn
      intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hA₁).2),
          ← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hA₂).2),
          heq]
    have hG_sub : G ⊆ S.powersetCard 3 := by
      intro W hW
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hW
      have hxA : x ∈ A.val := (Finset.mem_filter.mp hA).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxA), A.property, Finset.card_singleton]
    have hd : Disjoint G Forb := by
      refine Finset.disjoint_left.mpr fun W hWG hWF => ?_
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hWG
      exact hForb_disj (A.val \ {x}) hWF A hA rfl
    rw [← hG_card, ← Finset.card_union_of_disjoint hd]
    calc
      (G ∪ Forb).card ≤ (S.powersetCard 3).card :=
        Finset.card_le_card (Finset.union_subset hG_sub hForb_sub)
      _ = (m - 1).choose 3 := by rw [Finset.card_powersetCard, hS_card]
  have hB_forbid : ∀ B ∈ F_out, ∀ W ∈ (S \ B.val).powersetCard 3, ∀ A ∈ F_in, A.val \ {x} ≠ W := by
    intro B hB W hW A hA heq
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    have hW_sub : A.val \ {x} ⊆ S \ B.val := heq ▸ (Finset.mem_powersetCard.mp hW).1
    have hd : Disjoint A.val B.val := by
      refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
      by_cases hzx : z = x
      · exact hxB (hzx ▸ hzB)
      · have hz_sdiff : z ∈ A.val \ {x} :=
          Finset.mem_sdiff.mpr ⟨hzA, Finset.notMem_singleton.mpr hzx⟩
        exact (Finset.mem_sdiff.mp (hW_sub hz_sdiff)).2 hzB
    have hAB := hi hAF hBF hd
    exact hxB (hAB ▸ hxA)
  have hpow_inter : ∀ (X Y : Finset (Fin m)),
      X.powersetCard 3 ∩ Y.powersetCard 3 = (X ∩ Y).powersetCard 3 := by
    intro X Y
    ext W
    simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  -- Case 1: there exist B₁, B₂ ∈ F_out meeting in ≤ 2 points
  by_cases hle2 : ∃ B₁ ∈ F_out, ∃ B₂ ∈ F_out, (B₁.val ∩ B₂.val).card ≤ 2
  · obtain ⟨B₁, hB₁, B₂, hB₂, hint_le2⟩ := hle2
    let C₁ := S \ B₁.val
    let C₂ := S \ B₂.val
    let E₁ := C₁.powersetCard 3
    let E₂ := C₂.powersetCard 3
    have hE₁_card : E₁.card = (m - 5).choose 3 := by
      rw [Finset.card_powersetCard, hC_card B₁ hB₁]
    have hE₂_card : E₂.card = (m - 5).choose 3 := by
      rw [Finset.card_powersetCard, hC_card B₂ hB₂]
    have hU12_card : 6 ≤ (B₁.val ∪ B₂.val).card := by
      have h := Finset.card_union_add_card_inter B₁.val B₂.val
      rw [B₁.property, B₂.property] at h
      omega
    have hC12_eq : C₁ ∩ C₂ = S \ (B₁.val ∪ B₂.val) := by
      ext z
      simp [C₁, C₂, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      tauto
    have hC12_card : (C₁ ∩ C₂).card ≤ m - 7 := by
      rw [hC12_eq, Finset.card_sdiff_of_subset (Finset.union_subset (hB_sub_S B₁ hB₁) (hB_sub_S B₂ hB₂)), hS_card]
      omega
    have hE12_inter : (E₁ ∩ E₂).card ≤ (m - 7).choose 3 := by
      change (C₁.powersetCard 3 ∩ C₂.powersetCard 3).card ≤ _
      rw [hpow_inter, Finset.card_powersetCard]
      exact Nat.choose_le_choose 3 hC12_card
    have hE12_union : 2 * (m - 5).choose 3 ≤ (E₁ ∪ E₂).card + (m - 7).choose 3 := by
      have hu := Finset.card_union_add_card_inter E₁ E₂
      rw [hE₁_card, hE₂_card] at hu
      omega
    have hE12_sub : E₁ ∪ E₂ ⊆ S.powersetCard 3 :=
      Finset.union_subset (Finset.powersetCard_mono Finset.sdiff_subset)
        (Finset.powersetCard_mono Finset.sdiff_subset)
    by_cases hmu_eq2 : F_out.card = 2
    · have hf := hforbid_bound (E₁ ∪ E₂) hE12_sub (fun W hW A hA => by
        rcases Finset.mem_union.mp hW with h1 | h2
        · exact hB_forbid B₁ hB₁ W h1 A hA
        · exact hB_forbid B₂ hB₂ W h2 A hA)
      have harith := small_ecc_P2_le hm12 hm15
      omega
    · have hmu3 : 3 ≤ F_out.card := by omega
      have hne_rem : ((F_out.erase B₁).erase B₂).Nonempty := by
        apply Finset.card_pos.mp
        have h1 : (F_out.erase B₁).card = F_out.card - 1 := Finset.card_erase_of_mem hB₁
        by_cases hm2 : B₂ ∈ F_out.erase B₁
        · rw [Finset.card_erase_of_mem hm2, h1]; omega
        · rw [Finset.erase_eq_of_notMem hm2, h1]; omega
      obtain ⟨B₃, hB₃_er⟩ := hne_rem
      have hB₃_ne2 : B₃ ≠ B₂ := (Finset.mem_erase.mp hB₃_er).1
      have hB₃_er1 : B₃ ∈ F_out.erase B₁ := (Finset.mem_erase.mp hB₃_er).2
      have hB₃_ne1 : B₃ ≠ B₁ := (Finset.mem_erase.mp hB₃_er1).1
      have hB₃ : B₃ ∈ F_out := (Finset.mem_erase.mp hB₃_er1).2
      have hex_diff : ∀ {U V : Vertex m}, U ≠ V → (U.val \ V.val).Nonempty := by
        intro U V hne
        apply Finset.nonempty_iff_ne_empty.mpr
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hemp (by rw [U.property, V.property])))
      obtain ⟨u₁, hu₁⟩ := hex_diff hB₃_ne1.symm
      obtain ⟨u₂, hu₂⟩ := hex_diff hB₃_ne2.symm
      obtain ⟨hu₁B₁, hu₁_not3⟩ := Finset.mem_sdiff.mp hu₁
      obtain ⟨hu₂B₂, hu₂_not3⟩ := Finset.mem_sdiff.mp hu₂
      let C₃ := S \ B₃.val
      have hu₁C₃ : u₁ ∈ C₃ := Finset.mem_sdiff.mpr ⟨hB_sub_S B₁ hB₁ hu₁B₁, hu₁_not3⟩
      have hu₂C₃ : u₂ ∈ C₃ := Finset.mem_sdiff.mpr ⟨hB_sub_S B₂ hB₂ hu₂B₂, hu₂_not3⟩
      let P_u : Finset (Fin m) := {u₁, u₂}
      have hPu_sub : P_u ⊆ C₃ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu₁C₃
        · exact (Finset.mem_singleton.mp hz') ▸ hu₂C₃
      let E_new := (C₃.powersetCard 3).filter fun W => P_u ⊆ W
      have hEnew_disj : Disjoint (E₁ ∪ E₂) E_new := by
        refine Finset.disjoint_left.mpr fun W hW12 hWn => ?_
        have hPW : P_u ⊆ W := (Finset.mem_filter.mp hWn).2
        have hu₁W : u₁ ∈ W := hPW (by simp [P_u])
        have hu₂W : u₂ ∈ W := hPW (by simp [P_u])
        rcases Finset.mem_union.mp hW12 with h1 | h2
        · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h1).1 hu₁W)).2 hu₁B₁
        · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h2).1 hu₂W)).2 hu₂B₂
      have hEnew_card : m - 7 ≤ E_new.card := by
        have hPu_le3 : P_u.card ≤ 3 :=
          (Finset.card_insert_le u₁ {u₂}).trans (by rw [Finset.card_singleton]; decide)
        have hc := Finset.card_filter_powersetCard_subset P_u C₃ 3 hPu_sub hPu_le3
        change E_new.card = (C₃.card - P_u.card).choose (3 - P_u.card) at hc
        rw [hc, hC_card B₃ hB₃]
        by_cases heq_u : u₁ = u₂
        · have hP1 : P_u.card = 1 := by simp [P_u, heq_u]
          rw [hP1]
          rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide
        · have hP2 : P_u.card = 2 := Finset.card_pair heq_u
          rw [hP2]
          rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide
      have hf := hforbid_bound ((E₁ ∪ E₂) ∪ E_new)
        (Finset.union_subset hE12_sub ((Finset.filter_subset _ _).trans
          (Finset.powersetCard_mono Finset.sdiff_subset)))
        (fun W hW A hA => by
          rcases Finset.mem_union.mp hW with h12 | hn
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact hB_forbid B₁ hB₁ W h1 A hA
            · exact hB_forbid B₂ hB₂ W h2 A hA
          · exact hB_forbid B₃ hB₃ W (Finset.mem_filter.mp hn).1 A hA)
      rw [Finset.card_union_of_disjoint hEnew_disj] at hf
      have harith := small_ecc_P3_le hm12 hm15
      omega
  -- Case 2: every two distinct eccentric members meet in exactly 3 points
  · push Not at hle2
    have h3 : ∀ B₁ ∈ F_out, ∀ B₂ ∈ F_out, B₁ ≠ B₂ → (B₁.val ∩ B₂.val).card = 3 := by
      intro B₁ hB₁ B₂ hB₂ hne
      have hgt2 : 3 ≤ (B₁.val ∩ B₂.val).card := hle2 B₁ hB₁ B₂ hB₂
      have hlt4 : (B₁.val ∩ B₂.val).card < 4 := by
        by_contra hge4
        have hsub : B₁.val ⊆ B₂.val := by
          have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := B₁.val) (s₂ := B₂.val))
            (by rw [B₁.property]; omega)
          rw [← heq]
          exact Finset.inter_subset_right
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [B₁.property, B₂.property])))
      omega
    obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < F_out.card by omega)
    by_cases hall_R : ∀ D ∈ F_out, B₁.val ∩ B₂.val ⊆ D.val
    · let R := B₁.val ∩ B₂.val
      have hR_card : R.card = 3 := h3 B₁ hB₁ B₂ hB₂ hne12
      have hxR : x ∉ R := fun hx =>
        (Finset.mem_filter.mp hB₁).2 (Finset.mem_inter.mp hx).1
      exact commonTripleTemplate hm12 hm15 F hi x R hR_card hxR hmu2 hmu_hi
        (fun B hBF hxB => hall_R B (Finset.mem_filter.mpr ⟨hBF, hxB⟩))
    · rcases K4.Shape.triple_or_five F_out h3 hB₁ hB₂ hne12 with hleft | ⟨hU5_card, hall_U5, hmu_le5⟩
      · exact (hall_R hleft).elim
      · push Not at hall_R
        obtain ⟨B₃, hB₃, hnot_sub3⟩ := hall_R
        have hne13 : B₁ ≠ B₃ := fun e => hnot_sub3 (e ▸ Finset.inter_subset_left)
        have hne23 : B₂ ≠ B₃ := fun e => hnot_sub3 (e ▸ Finset.inter_subset_right)
        let U₅ := B₁.val ∪ B₂.val
        have hU₅_sub_S : U₅ ⊆ S := Finset.union_subset (hB_sub_S B₁ hB₁) (hB_sub_S B₂ hB₂)
        let R₀ := S \ U₅
        have hR₀_card : R₀.card = m - 6 := by
          rw [Finset.card_sdiff_of_subset hU₅_sub_S, hS_card, hU5_card]
          omega
        have hunion_eq_U5 : ∀ {X Y : Vertex m}, X ∈ F_out → Y ∈ F_out → X ≠ Y →
            X.val ∪ Y.val = U₅ := by
          intro X Y hX hY hne
          apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hall_U5 X hX) (hall_U5 Y hY))
          have hu := Finset.card_union_add_card_inter X.val Y.val
          rw [X.property, Y.property, h3 X hX Y hY hne] at hu
          rw [hU5_card]
          omega
        have hsdiff_inter : ∀ {X Y : Vertex m}, X ∈ F_out → Y ∈ F_out → X ≠ Y →
            (S \ X.val) ∩ (S \ Y.val) = R₀ := by
          intro X Y hX hY hne
          have hu := hunion_eq_U5 hX hY hne
          ext z
          simp only [R₀, ← hu, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
          tauto
        let E₁ := (S \ B₁.val).powersetCard 3
        let E₂ := (S \ B₂.val).powersetCard 3
        let E₃ := (S \ B₃.val).powersetCard 3
        have hE1 : E₁.card = (m - 5).choose 3 := by rw [Finset.card_powersetCard, hC_card B₁ hB₁]
        have hE2 : E₂.card = (m - 5).choose 3 := by rw [Finset.card_powersetCard, hC_card B₂ hB₂]
        have hE3 : E₃.card = (m - 5).choose 3 := by rw [Finset.card_powersetCard, hC_card B₃ hB₃]
        have hI12 : E₁ ∩ E₂ = R₀.powersetCard 3 := by
          change (S \ B₁.val).powersetCard 3 ∩ (S \ B₂.val).powersetCard 3 = _
          rw [hpow_inter, hsdiff_inter hB₁ hB₂ hne12]
        have hI13 : E₁ ∩ E₃ = R₀.powersetCard 3 := by
          change (S \ B₁.val).powersetCard 3 ∩ (S \ B₃.val).powersetCard 3 = _
          rw [hpow_inter, hsdiff_inter hB₁ hB₃ hne13]
        have hI23 : E₂ ∩ E₃ = R₀.powersetCard 3 := by
          change (S \ B₂.val).powersetCard 3 ∩ (S \ B₃.val).powersetCard 3 = _
          rw [hpow_inter, hsdiff_inter hB₂ hB₃ hne23]
        have hR0_pow : (R₀.powersetCard 3).card = (m - 6).choose 3 := by
          rw [Finset.card_powersetCard, hR₀_card]
        have hu12 := Finset.card_union_add_card_inter E₁ E₂
        rw [hE1, hE2, hI12, hR0_pow] at hu12
        have hI_12_3 : (E₁ ∪ E₂) ∩ E₃ = R₀.powersetCard 3 := by
          rw [Finset.union_inter_distrib_right, hI13, hI23, Finset.union_idempotent]
        have hu123 := Finset.card_union_add_card_inter (E₁ ∪ E₂) E₃
        rw [hE3, hI_12_3, hR0_pow] at hu123
        have hf := hforbid_bound ((E₁ ∪ E₂) ∪ E₃)
          (Finset.union_subset
            (Finset.union_subset (Finset.powersetCard_mono Finset.sdiff_subset)
              (Finset.powersetCard_mono Finset.sdiff_subset))
            (Finset.powersetCard_mono Finset.sdiff_subset))
          (fun W hW A hA => by
            rcases Finset.mem_union.mp hW with h12 | h3'
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact hB_forbid B₁ hB₁ W h1 A hA
              · exact hB_forbid B₂ hB₂ W h2 A hA
            · exact hB_forbid B₃ hB₃ W h3' A hA)
        have harith := small_ecc_P5_le hm12 hm15
        omega

/-- Upper bound `b_r` on the number of ordinary
4-sets inside an `EdgeTemplate m` having `r` ordinary designated edges on an ordinary set of size `v`. -/
def bBound (m v : ℕ) : ℕ → ℕ
  | 0 => m - 4
  | 1 => (v - 2).choose 2 + (m - 4)
  | 2 => 2 * (v - 2).choose 2 - (v - 3) + (m - 4)
  | _ => K4.Sieve.general v

/-- Every `T : EdgeTemplate m` has at most `bBound m V.card r` members inside `V` (`10 ≤ V.card`),
where `r` is the number of designated edges of `T` contained in `V`. -/
theorem EdgeTemplate.ord_card_le {m : ℕ} (T : EdgeTemplate m)
    (V : Finset (Fin m)) (hV10 : 10 ≤ V.card) :
    (T.family.filter fun A => A.val ⊆ V).card ≤
      bBound m V.card (((Finset.univ : Finset (Fin 3)).filter fun k => T.edges k ⊆ V).card) := by
  classical
  let K_ord := (Finset.univ : Finset (Fin 3)).filter fun k => T.edges k ⊆ V
  have hr_le3 : K_ord.card ≤ 3 :=
    (Finset.card_le_univ K_ord).trans (by decide)
  by_cases hr3 : K_ord.card = 3
  · rw [hr3]
    change (T.family.filter fun A => A.val ⊆ V).card ≤ K4.Sieve.general V.card
    have hall : K_ord = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hr3]; decide)
    refine T.ord_cap V hV10 fun k => ?_
    have hk : k ∈ K_ord := by rw [hall]; exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hk).2
  · let OrdT := T.family.filter fun A => A.val ⊆ V
    let OrdEx := OrdT.filter fun A => ∀ k : Fin 3, ¬ (T.edges k ⊆ A.val)
    let OrdSt := OrdT.filter fun A => ¬ (∀ k : Fin 3, ¬ (T.edges k ⊆ A.val))
    have hpart : OrdEx.card + OrdSt.card = OrdT.card :=
      Finset.card_filter_add_card_filter_not (s := OrdT) _
    have hEx_le : OrdEx.card ≤ m - 4 := by
      have hsub : OrdEx ⊆ T.family.filter fun A => ∀ k : Fin 3, ¬ (T.edges k ⊆ A.val) := by
        intro A hA
        obtain ⟨hAo, hall⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAo).1, hall⟩
      exact (Finset.card_le_card hsub).trans T.extra_le
    let StarV : Fin 3 → Finset (Finset (Fin m)) :=
      fun k => (V.powersetCard 4).filter fun X => T.edges k ⊆ X
    have hStarV_card : ∀ k ∈ K_ord, (StarV k).card = (V.card - 2).choose 2 := by
      intro k hk
      have hkV : T.edges k ⊆ V := (Finset.mem_filter.mp hk).2
      have hc := Finset.card_filter_powersetCard_subset (T.edges k) V 4 hkV
        (by rw [T.edge_card k]; decide)
      change (StarV k).card = (V.card - (T.edges k).card).choose (4 - (T.edges k).card) at hc
      rw [T.edge_card k] at hc
      exact hc
    have hSt_sub : OrdSt.image Subtype.val ⊆ K_ord.biUnion StarV := by
      intro X hX
      obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hAo, hnot_all⟩ := Finset.mem_filter.mp hAs
      push Not at hnot_all
      obtain ⟨k, hkA⟩ := hnot_all
      have hAV : A.val ⊆ V := (Finset.mem_filter.mp hAo).2
      have hkK : k ∈ K_ord := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkA.trans hAV⟩
      exact Finset.mem_biUnion.mpr ⟨k, hkK,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hAV, A.property⟩, hkA⟩⟩
    have hSt_img_card : (OrdSt.image Subtype.val).card = OrdSt.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rcases (show K_ord.card = 0 ∨ K_ord.card = 1 ∨ K_ord.card = 2 by omega) with h0 | h1 | h2
    · rw [h0]
      have hK_emp : K_ord = ∅ := Finset.card_eq_zero.mp h0
      have hSt0 : OrdSt.card = 0 := by
        have hc := Finset.card_le_card hSt_sub
        rw [hSt_img_card, hK_emp, Finset.biUnion_empty, Finset.card_empty] at hc
        omega
      change OrdT.card ≤ m - 4
      omega
    · rw [h1]
      obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp h1
      have hk₀_mem : k₀ ∈ K_ord := by rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
      have hSt1 : OrdSt.card ≤ (V.card - 2).choose 2 := by
        have hc := Finset.card_le_card hSt_sub
        rw [hSt_img_card, hk₀_eq, Finset.singleton_biUnion, hStarV_card k₀ hk₀_mem] at hc
        exact hc
      change OrdT.card ≤ (V.card - 2).choose 2 + (m - 4)
      omega
    · rw [h2]
      obtain ⟨k₁, k₂, hne12, hk12_eq⟩ := Finset.card_eq_two.mp h2
      have hk₁_mem : k₁ ∈ K_ord := by rw [hk12_eq]; simp
      have hk₂_mem : k₂ ∈ K_ord := by rw [hk12_eq]; simp
      have hbi : K_ord.biUnion StarV = StarV k₁ ∪ StarV k₂ := by
        rw [hk12_eq]; ext X; simp
      have hU_sub : T.edges k₁ ∪ T.edges k₂ ⊆ V :=
        Finset.union_subset (Finset.mem_filter.mp hk₁_mem).2 (Finset.mem_filter.mp hk₂_mem).2
      have hU_card : (T.edges k₁ ∪ T.edges k₂).card = 3 := by
        obtain ⟨z₀, hz₀1, hz₀2⟩ := Finset.not_disjoint_iff.mp (T.edge_meet k₁ k₂)
        have hi_pos : 1 ≤ (T.edges k₁ ∩ T.edges k₂).card :=
          Finset.card_pos.mpr ⟨z₀, Finset.mem_inter.mpr ⟨hz₀1, hz₀2⟩⟩
        have hi_lt2 : (T.edges k₁ ∩ T.edges k₂).card < 2 := by
          by_contra hge2
          have hsub12 : T.edges k₁ ⊆ T.edges k₂ := by
            have heq := Finset.eq_of_subset_of_card_le
              (Finset.inter_subset_left (s₁ := T.edges k₁) (s₂ := T.edges k₂))
              (by rw [T.edge_card k₁]; omega)
            rw [← heq]; exact Finset.inter_subset_right
          have heq12 := Finset.eq_of_subset_of_card_le hsub12
            (by rw [T.edge_card k₁, T.edge_card k₂])
          exact hne12 (T.edge_inj heq12)
        have hu := Finset.card_union_add_card_inter (T.edges k₁) (T.edges k₂)
        rw [T.edge_card k₁, T.edge_card k₂] at hu
        omega
      have hInter_eq : StarV k₁ ∩ StarV k₂ =
          (V.powersetCard 4).filter (fun X => T.edges k₁ ∪ T.edges k₂ ⊆ X) := by
        ext X
        simp only [StarV, Finset.mem_inter, Finset.mem_filter, Finset.union_subset_iff]
        tauto
      have hInter_card : (StarV k₁ ∩ StarV k₂).card = V.card - 3 := by
        rw [hInter_eq]
        have hc := Finset.card_filter_powersetCard_subset (T.edges k₁ ∪ T.edges k₂) V 4
          hU_sub (by rw [hU_card]; decide)
        rw [hU_card] at hc
        simpa using hc
      have hu := Finset.card_union_add_card_inter (StarV k₁) (StarV k₂)
      rw [hStarV_card k₁ hk₁_mem, hStarV_card k₂ hk₂_mem, hInter_card] at hu
      have hSt2 : OrdSt.card ≤ (StarV k₁ ∪ StarV k₂).card := by
        have hc := Finset.card_le_card hSt_sub
        rwa [hSt_img_card, hbi] at hc
      change OrdT.card ≤ 2 * (V.card - 2).choose 2 - (V.card - 3) + (m - 4)
      omega

/-- Counting ordinary leaves. If `x ≠ y` are two heavy points, `V = {x, y}ᶜ`,
and all 3 designated edges of `T : EdgeTemplate m` are mixed edges (neither contained in `V`
nor equal to `{x, y}`), then `T` touches 3 distinct ordinary leaves in `V`. -/
theorem EdgeTemplate.three_mixed_leaves {m : ℕ} (T : EdgeTemplate m)
    (x y : Fin m) (_hxy : x ≠ y)
    (hnot_ord : ∀ k : Fin 3, ¬ (T.edges k ⊆ ({x, y} : Finset (Fin m))ᶜ))
    (hnot_xy : ∀ k : Fin 3, ¬ (T.edges k ⊆ ({x, y} : Finset (Fin m)))) :
    ((({x, y} : Finset (Fin m))ᶜ).filter fun u => ∃ k : Fin 3, u ∈ T.edges k).card = 3 := by
  classical
  let H : Finset (Fin m) := {x, y}
  let V : Finset (Fin m) := Hᶜ
  have hsplit : ∀ k : Fin 3, ∃ w ∈ H, ∃ u ∈ V, T.edges k = {w, u} := by
    intro k
    have hpart : (T.edges k ∩ H) ∪ (T.edges k ∩ V) = T.edges k := by
      ext z
      simp [V]
    have hd : Disjoint (T.edges k ∩ H) (T.edges k ∩ V) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hsum : (T.edges k ∩ H).card + (T.edges k ∩ V).card = 2 := by
      rw [← Finset.card_union_of_disjoint hd, hpart, T.edge_card k]
    have hH_ne0 : (T.edges k ∩ H).card ≠ 0 := by
      intro h0
      have hemp := Finset.card_eq_zero.mp h0
      apply hnot_ord k
      intro z hz
      apply Finset.mem_compl.mpr
      intro hzH
      have hmem : z ∈ T.edges k ∩ H := Finset.mem_inter.mpr ⟨hz, hzH⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty z hmem
    have hV_ne0 : (T.edges k ∩ V).card ≠ 0 := by
      intro h0
      have hemp := Finset.card_eq_zero.mp h0
      apply hnot_xy k
      intro z hz
      by_contra hzH
      have hmem : z ∈ T.edges k ∩ V := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzH⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty z hmem
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (show (T.edges k ∩ H).card = 1 by omega)
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show (T.edges k ∩ V).card = 1 by omega)
    have hwH : w ∈ H := (Finset.mem_inter.mp (by rw [hw_eq]; exact Finset.mem_singleton_self w)).2
    have huV : u ∈ V := (Finset.mem_inter.mp (by rw [hu_eq]; exact Finset.mem_singleton_self u)).2
    refine ⟨w, hwH, u, huV, ?_⟩
    rw [← hpart, hw_eq, hu_eq]
    ext z; simp
  choose w hwH u huV hedge_eq using hsplit
  have hu_inj : Function.Injective u := by
    intro j k hjk_u
    by_contra hjk
    have hw_ne : w j ≠ w k := fun hw_eq =>
      hjk (T.edge_inj (by rw [hedge_eq j, hedge_eq k, hw_eq, hjk_u]))
    obtain ⟨l, hlj, hlk⟩ := exists_other_fin3 j k
    have hH_two : ∀ z ∈ H, z = x ∨ z = y := by
      intro z hz; simpa [H] using hz
    have hwl_eq : w l = w j ∨ w l = w k := by
      rcases hH_two (w j) (hwH j) with hjx | hjy <;>
        rcases hH_two (w k) (hwH k) with hkx | hky <;>
        rcases hH_two (w l) (hwH l) with hlx | hly
      all_goals
        first
        | exact (hw_ne (hjx.trans hkx.symm)).elim
        | exact (hw_ne (hjy.trans hky.symm)).elim
        | exact Or.inl (hlx.trans hjx.symm)
        | exact Or.inl (hly.trans hjy.symm)
        | exact Or.inr (hlx.trans hkx.symm)
        | exact Or.inr (hly.trans hky.symm)
    rcases hwl_eq with hlj_w | hlk_w
    · have hul_ne : u l ≠ u j := fun hu_eq =>
        hlj (T.edge_inj (by rw [hedge_eq l, hedge_eq j, hlj_w, hu_eq]))
      apply T.edge_meet l k
      rw [hedge_eq l, hedge_eq k, hlj_w, ← hjk_u]
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
        rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hw_ne h2
      · exact (Finset.mem_compl.mp (huV j)) ((Finset.mem_singleton.mp hz2') ▸ hwH j)
      · have heq := (Finset.mem_singleton.mp hz1').symm.trans h2
        exact (Finset.mem_compl.mp (huV l)) (heq ▸ hwH k)
      · exact hul_ne ((Finset.mem_singleton.mp hz1').symm.trans (Finset.mem_singleton.mp hz2'))
    · have hul_ne : u l ≠ u k := fun hu_eq =>
        hlk (T.edge_inj (by rw [hedge_eq l, hedge_eq k, hlk_w, hu_eq]))
      apply T.edge_meet l j
      rw [hedge_eq l, hedge_eq j, hlk_w, hjk_u]
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
        rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hw_ne h2.symm
      · exact (Finset.mem_compl.mp (huV k)) ((Finset.mem_singleton.mp hz2') ▸ hwH k)
      · have heq := (Finset.mem_singleton.mp hz1').symm.trans h2
        exact (Finset.mem_compl.mp (huV l)) (heq ▸ hwH j)
      · exact hul_ne ((Finset.mem_singleton.mp hz1').symm.trans (Finset.mem_singleton.mp hz2'))
  have hleaf_eq : (V.filter fun z => ∃ k : Fin 3, z ∈ T.edges k) = Finset.univ.image u := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzV, k, hzk⟩
      rw [hedge_eq k] at hzk
      rcases Finset.mem_insert.mp hzk with rfl | hzu
      · exact ((Finset.mem_compl.mp hzV) (hwH k)).elim
      · exact ⟨k, (Finset.mem_singleton.mp hzu).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨huV k, k, by rw [hedge_eq k]; simp⟩
  rw [hleaf_eq, Finset.card_image_of_injective _ hu_inj]
  decide

end K4.Double

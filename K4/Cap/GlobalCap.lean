import K4.Cap.CrossThree
import K4.Cap.Shifting
import K4.Eleven.ShadowBounds
import K4.Double.LargeEccentric

namespace K4.Cap

/-!
# Unconditional Proof of `K4.Shape.GlobalBound` for All `k ≥ 9`

Combines:
1. Base range `9 ≤ k ≤ 15` (`K4.Eleven.general_9_11` for `9 ≤ k ≤ 11`, and
   `K4.Double.large_color_in_template` + `EdgeTemplate.family_le` for `12 ≤ k ≤ 15`);
2. Case B (`case_b_collapse_bound`): for `16 ≤ k`, if some `(i, j)`-shift (`i < j`) breaks
   `K4.Shape.General`, fiber decomposition on `U = univ \ {i, j}` (`|U| = k - 2 ≥ 14`) via
   `cross_three_disjoint_bound` (Subcase B1) and `cross_three_one_overlap_bound` (Subcase B2)
   yields `F.card ≤ general k`;
3. Case C (`case_c_shifted_step`): for `k = n + 1 ≥ 16`, if `F` is completely left-shifted,
   splitting at `Fin.last n` applies the outer induction hypothesis to `F₀` on `Fin n` and
   `shifted_three_link_bound` to the 3-uniform link `ℱ₁`, yielding `F.card ≤ general (n + 1)`;
4. Nested strong induction on `(k, familyWeight F)` to obtain `global_general_bound : K4.Shape.GlobalBound`.
-/

/-! ## Section 1: Base Range `9 ≤ k ≤ 15` -/

theorem general_base_9_15 {k : ℕ} (hk9 : 9 ≤ k) (hk15 : k ≤ 15)
    (F : ColorFamily k) (hi : IsIntersecting F) (hg : K4.Shape.General F) :
    F.card ≤ K4.Sieve.general k := by
  by_cases hk11 : k ≤ 11
  · exact K4.Eleven.general_9_11 hk9 hk11 F hi hg
  · by_cases hlarge : K4.Sieve.general k - (k - 5) < F.card
    · obtain ⟨T, hFT⟩ :=
        K4.Double.large_color_in_template (by omega) hk15 F hi hg hlarge
      exact (Finset.card_le_card hFT).trans T.family_le
    · omega

/-! ## Section 2: Case B — Collapse of `Shape.General` Under a Single `(i, j)`-Shift -/

theorem case_b_collapse_bound {k : ℕ} (hk16 : 16 ≤ k)
    (F : ColorFamily k) (hi : IsIntersecting F) (hg : K4.Shape.General F)
    {i j : Fin k} (hlt : i < j)
    (hbad : ¬ K4.Shape.General (shiftFamily i j F)) :
    F.card ≤ K4.Sieve.general k := by
  have hij : i ≠ j := ne_of_lt hlt
  have hno_disj : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val := by
    intro A hA B hB hd
    have heq := hi hA hB hd
    subst heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
    exact Finset.disjoint_left.mp hd hx hx
  -- 1. Only vertex i can violate `2 ≤ outside` after `shiftFamily i j F`
  have hout_i_le1 : ((shiftFamily i j F).filter fun X => i ∉ X.val).card ≤ 1 := by
    unfold K4.Shape.General at hbad
    push Not at hbad
    obtain ⟨x, hx_lt⟩ := hbad
    by_cases hxi : x = i
    · subst hxi; omega
    · have hge := (hg x).trans (outside_le_shiftFamily_of_ne (j := j) hxi F)
      omega
  -- 2. Partition F on {i, j} and project fibers onto U = (univ.erase i).erase j (card k - 2 ≥ 14)
  let U : Finset (Fin k) := (Finset.univ.erase i).erase j
  have hU_card : U.card = k - 2 := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hm14 : 14 ≤ U.card := by omega
  let F_ni := F.filter fun A => i ∉ A.val
  let F_in := F.filter fun A => i ∈ A.val
  have hF_split_i : F_in.card + F_ni.card = F.card :=
    Finset.card_filter_add_card_filter_not (fun A : Vertex k => i ∈ A.val)
  let F_01 := F_ni.filter fun A => j ∈ A.val
  let F_00 := F_ni.filter fun A => j ∉ A.val
  have hF_ni_split : F_01.card + F_00.card = F_ni.card :=
    Finset.card_filter_add_card_filter_not (fun A : Vertex k => j ∈ A.val)
  let F_11 := F_in.filter fun A => j ∈ A.val
  let F_10 := F_in.filter fun A => j ∉ A.val
  have hF_in_split : F_11.card + F_10.card = F_in.card :=
    Finset.card_filter_add_card_filter_not (fun A : Vertex k => j ∈ A.val)
  have h_out_i2 : 2 ≤ F_01.card + F_00.card := by
    have := hg i
    change 2 ≤ F_ni.card at this
    omega
  have h_out_j2 : 2 ≤ F_10.card + F_00.card := by
    let F_nj := F.filter fun A => j ∉ A.val
    have hj2 : 2 ≤ F_nj.card := hg j
    have hnj_split : (F_nj.filter fun A => i ∈ A.val).card +
        (F_nj.filter fun A => i ∉ A.val).card = F_nj.card :=
      Finset.card_filter_add_card_filter_not (fun A : Vertex k => i ∈ A.val)
    have he10 : (F_nj.filter fun A => i ∈ A.val) = F_10 := by
      ext A; simp only [F_nj, F_10, F_in, Finset.mem_filter]; tauto
    have he00 : (F_nj.filter fun A => i ∉ A.val) = F_00 := by
      ext A; simp only [F_nj, F_00, F_ni, Finset.mem_filter]; tauto
    rw [he10, he00] at hnj_split
    omega
  -- Projections onto U
  let ℒ : Finset (Finset (Fin k)) := F_00.image Subtype.val
  let 𝒯 : Finset (Finset (Fin k)) := F_01.image fun A => A.val.erase j
  let 𝒮 : Finset (Finset (Fin k)) := F_10.image fun A => A.val.erase i
  let 𝒞 : Finset (Finset (Fin k)) := F_11.image fun A => (A.val.erase i).erase j
  have hℒ_card : ℒ.card = F_00.card :=
    Finset.card_image_of_injOn (Subtype.val_injective.injOn)
  have h𝒯_card : 𝒯.card = F_01.card := by
    refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
    have hjA : j ∈ A.val := (Finset.mem_filter.mp hA).2
    have hjB : j ∈ B.val := (Finset.mem_filter.mp hB).2
    apply Subtype.ext
    rw [← Finset.insert_erase hjA, ← Finset.insert_erase hjB, heq]
  have h𝒮_card : 𝒮.card = F_10.card := by
    refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
    have hiA : i ∈ A.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hiB : i ∈ B.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    apply Subtype.ext
    rw [← Finset.insert_erase hiA, ← Finset.insert_erase hiB, heq]
  have h𝒞_card : 𝒞.card = F_11.card := by
    refine Finset.card_image_of_injOn fun A hA B hB heq => ?_
    have hiA : i ∈ A.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hjA : j ∈ A.val := (Finset.mem_filter.mp hA).2
    have hiB : i ∈ B.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    have hjB : j ∈ B.val := (Finset.mem_filter.mp hB).2
    have hjAe : j ∈ A.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjA⟩
    have hjBe : j ∈ B.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjB⟩
    apply Subtype.ext
    rw [← Finset.insert_erase hiA, ← Finset.insert_erase hjAe,
      ← Finset.insert_erase hiB, ← Finset.insert_erase hjBe, heq]
  have hℒ_sub : ℒ ⊆ U.powersetCard 4 := by
    intro L hL
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hAni, hjA⟩ := Finset.mem_filter.mp hA
    have hiA : i ∉ A.val := (Finset.mem_filter.mp hAni).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, A.property⟩
    exact Finset.mem_erase.mpr ⟨fun h => hjA (h ▸ hx),
      Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ hx), Finset.mem_univ x⟩⟩
  have h𝒯_sub : 𝒯 ⊆ U.powersetCard 3 := by
    intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hAni, hjA⟩ := Finset.mem_filter.mp hA
    have hiA : i ∉ A.val := (Finset.mem_filter.mp hAni).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨hxj, hxA⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ hxA), Finset.mem_univ x⟩⟩
    · rw [Finset.card_erase_of_mem hjA, A.property]
  have h𝒮_sub : 𝒮 ⊆ U.powersetCard 3 := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hAin, hjA⟩ := Finset.mem_filter.mp hA
    have hiA : i ∈ A.val := (Finset.mem_filter.mp hAin).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨hxi, hxA⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hjA (h ▸ hxA), Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
    · rw [Finset.card_erase_of_mem hiA, A.property]
  have h𝒞_sub : 𝒞 ⊆ U.powersetCard 2 := by
    intro E hE
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hAin, hjA⟩ := Finset.mem_filter.mp hA
    have hiA : i ∈ A.val := (Finset.mem_filter.mp hAin).2
    have hjAe : j ∈ A.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjA⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨hxj, hx1⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxi, _⟩ := Finset.mem_erase.mp hx1
      exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
    · rw [Finset.card_erase_of_mem hjAe, Finset.card_erase_of_mem hiA, A.property]
  -- Cross-intersection of 𝒮 and 𝒯
  have hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T := by
    intro S hS T hT hd
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hAin, hjA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAF, hiA⟩ := Finset.mem_filter.mp hAin
    obtain ⟨hBni, hjB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBF, hiB⟩ := Finset.mem_filter.mp hBni
    apply hno_disj A hAF B hBF
    rw [← Finset.insert_erase hiA, ← Finset.insert_erase hjB]
    refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
    · simp [hij, hiB]
    · refine Finset.disjoint_insert_right.mpr ⟨?_, hd⟩
      exact fun h => hjA (Finset.mem_of_mem_erase h)
  -- 3. Bound ℒ.card + (𝒮 ∩ 𝒯).card ≤ 1 from hout_i_le1
  let Out_i := (shiftFamily i j F).filter fun X => i ∉ X.val
  let Out_00 := Out_i.filter fun X => j ∉ X.val
  let Out_01 := Out_i.filter fun X => j ∈ X.val
  have hOut_split : Out_01.card + Out_00.card = Out_i.card :=
    Finset.card_filter_add_card_filter_not (fun X : Vertex k => j ∈ X.val)
  have hF00_le_Out00 : F_00.card ≤ Out_00.card := by
    refine Finset.card_le_card fun A hA => ?_
    obtain ⟨hAni, hjA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAF, hiA⟩ := Finset.mem_filter.mp hAni
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(mem_shiftFamily_neither F hiA hjA).mpr hAF, hiA⟩, hjA⟩
  have hST_le_Out01 : (𝒮 ∩ 𝒯).card ≤ Out_01.card := by
    let Out_01_proj : Finset (Finset (Fin k)) := Out_01.image fun X => X.val.erase j
    have hproj_card : Out_01_proj.card = Out_01.card := by
      refine Finset.card_image_of_injOn fun X hX Y hY heq => ?_
      apply Subtype.ext
      rw [← Finset.insert_erase (Finset.mem_filter.mp hX).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hY).2, heq]
    rw [← hproj_card]
    refine Finset.card_le_card fun T hT => ?_
    obtain ⟨hT𝒮, hT𝒯⟩ := Finset.mem_inter.mp hT
    obtain ⟨A, hA, hAT⟩ := Finset.mem_image.mp hT𝒮
    obtain ⟨B, hB, hBT⟩ := Finset.mem_image.mp hT𝒯
    obtain ⟨hAin, hjA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAF, hiA⟩ := Finset.mem_filter.mp hAin
    obtain ⟨hBni, hjB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBF, hiB⟩ := Finset.mem_filter.mp hBni
    have hswBA : swapVertex i j B = A := by
      apply Subtype.ext
      rw [swapVertex_val_eq_insert_erase hjB hiB, hBT, ← hAT, Finset.insert_erase hiA]
    have hB_sh : B ∈ shiftFamily i j F :=
      (mem_shiftFamily_right_only F hiB hjB).mpr ⟨hBF, hswBA ▸ hAF⟩
    exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB_sh, hiB⟩, hjB⟩, hBT⟩
  have hL_ST_le1 : ℒ.card + (𝒮 ∩ 𝒯).card ≤ 1 := by
    have : Out_i.card ≤ 1 := hout_i_le1
    omega
  -- 4. Split into Subcase B1 (ℒ.card = 1) and Subcase B2 (ℒ.card = 0)
  by_cases hL1 : ℒ.card = 1
  · -- Subcase B1: ℒ.card = 1 and 𝒮 ∩ 𝒯 = ∅
    have hov0 : (𝒮 ∩ 𝒯).card = 0 := by omega
    have hdisjST : Disjoint 𝒮 𝒯 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hov0)
    have h𝒮1 : 1 ≤ 𝒮.card := by omega
    have h𝒯1 : 1 ≤ 𝒯.card := by omega
    have hST_bound := cross_three_disjoint_bound U hm14 𝒮 𝒯 h𝒮_sub h𝒯_sub h𝒮1 h𝒯1 hdisjST hcross
    obtain ⟨A₀, hA₀_sing⟩ := Finset.card_eq_one.mp (show F_00.card = 1 by omega)
    have hA₀ : A₀ ∈ F_00 := hA₀_sing ▸ Finset.mem_singleton_self A₀
    obtain ⟨hA₀ni, hjA₀⟩ := Finset.mem_filter.mp hA₀
    obtain ⟨hA₀F, hiA₀⟩ := Finset.mem_filter.mp hA₀ni
    have hA₀U : A₀.val ⊆ U := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hjA₀ (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h => hiA₀ (h ▸ hx), Finset.mem_univ x⟩⟩
    have h𝒞_hit : ∀ E ∈ 𝒞, ¬ Disjoint E A₀.val := by
      intro E hE hd
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hCin, hjC⟩ := Finset.mem_filter.mp hC
      obtain ⟨hCF, hiC⟩ := Finset.mem_filter.mp hCin
      have hjCe : j ∈ C.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjC⟩
      apply hno_disj C hCF A₀ hA₀F
      rw [← Finset.insert_erase hiC, ← Finset.insert_erase hjCe]
      exact Finset.disjoint_insert_left.mpr ⟨hiA₀, Finset.disjoint_insert_left.mpr ⟨hjA₀, hd⟩⟩
    have h𝒞_bound := hit_set_two_bound U A₀.val hA₀U 𝒞 h𝒞_sub h𝒞_hit
    rw [hU_card, A₀.property, show k - 2 - 4 = k - 6 by omega] at h𝒞_bound
    rw [hU_card, show k - 2 - 3 = k - 5 by omega] at hST_bound
    have hid := b1_binom_ident hk16
    omega
  · -- Subcase B2: ℒ.card = 0 and (𝒮 ∩ 𝒯).card ≤ 1
    have hL0 : ℒ.card = 0 := by omega
    have hov1 : (𝒮 ∩ 𝒯).card ≤ 1 := by omega
    have h𝒮2 : 2 ≤ 𝒮.card := by omega
    have h𝒯2 : 2 ≤ 𝒯.card := by omega
    have hST_bound := cross_three_one_overlap_bound U hm14 𝒮 𝒯 h𝒮_sub h𝒯_sub h𝒮2 h𝒯2 hov1 hcross
    have h𝒞_bound : 𝒞.card ≤ (k - 2).choose 2 := by
      have hc := Finset.card_le_card h𝒞_sub
      rwa [Finset.card_powersetCard, hU_card] at hc
    rw [hU_card, show k - 2 - 1 = k - 3 by omega] at hST_bound
    have hid := b2_binom_ident hk16
    omega

/-! ## Section 3: Case C — Completely Left-Shifted Step (`n → n + 1`) -/

private def liftCast {n : ℕ} (A : Vertex n) : Vertex (n + 1) :=
  ⟨A.val.map Fin.castSuccEmb, by rw [Finset.card_map, A.property]⟩

private theorem liftCast_injective {n : ℕ} : Function.Injective (@liftCast n) := by
  intro A B h
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  exact Finset.map_injective Fin.castSuccEmb hv

private theorem mem_liftCast_iff {n : ℕ} (A : Vertex n) (x : Fin n) :
    x.castSucc ∈ (liftCast A).val ↔ x ∈ A.val := by
  change x.castSucc ∈ A.val.map Fin.castSuccEmb ↔ x ∈ A.val
  simp

private theorem last_notMem_liftCast {n : ℕ} (A : Vertex n) :
    Fin.last n ∉ (liftCast A).val := by
  change Fin.last n ∉ A.val.map Fin.castSuccEmb
  rw [Finset.mem_map]
  rintro ⟨x, _, hx⟩
  exact Fin.castSucc_ne_last x hx

private theorem swapVertex_liftCast {n : ℕ} (x y : Fin n) (A : Vertex n) :
    swapVertex x.castSucc y.castSucc (liftCast A) = liftCast (swapVertex x y A) := by
  apply Subtype.ext
  ext z
  rw [mem_swapVertex_iff]
  change Equiv.swap x.castSucc y.castSucc z ∈ A.val.map Fin.castSuccEmb ↔
    z ∈ (swapVertex x y A).val.map Fin.castSuccEmb
  by_cases hz : z = Fin.last n
  · subst hz
    have h1 : Fin.last n ≠ x.castSucc := (Fin.castSucc_ne_last x).symm
    have h2 : Fin.last n ≠ y.castSucc := (Fin.castSucc_ne_last y).symm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    constructor
    · intro h; exact (last_notMem_liftCast A h).elim
    · intro h; exact (last_notMem_liftCast (swapVertex x y A) h).elim
  · have hlt : z.val < n := by
      have := z.isLt
      have hne : z.val ≠ n := fun h => hz (Fin.ext h)
      omega
    let z' : Fin n := ⟨z.val, hlt⟩
    have hz_eq : z = z'.castSucc := Fin.ext rfl
    rw [hz_eq]
    have hsw_comm : Equiv.swap x.castSucc y.castSucc z'.castSucc =
        (Equiv.swap x y z').castSucc := by
      by_cases hzx : z' = x
      · subst hzx; simp [Equiv.swap_apply_left]
      · by_cases hzy : z' = y
        · subst hzy; simp [Equiv.swap_apply_right]
        · have h1 : z'.castSucc ≠ x.castSucc := fun h => hzx (Fin.castSucc_inj.mp h)
          have h2 : z'.castSucc ≠ y.castSucc := fun h => hzy (Fin.castSucc_inj.mp h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    rw [hsw_comm]
    change (Equiv.swap x y z').castSucc ∈ (liftCast A).val ↔
      z'.castSucc ∈ (liftCast (swapVertex x y A)).val
    rw [mem_liftCast_iff, mem_liftCast_iff, mem_swapVertex_iff]

private theorem liftCast_v1234 {n : ℕ} (hn : 6 ≤ n) :
    liftCast (v1234 hn) = v1234 (show 6 ≤ n + 1 by omega) := by
  apply Subtype.ext
  ext x
  change x ∈ (v1234 hn).val.map Fin.castSuccEmb ↔ x ∈ (v1234 (show 6 ≤ n + 1 by omega)).val
  simp only [v1234, Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]
  constructor
  · rintro ⟨a, ha, hax⟩
    rcases ha with ha | ha | ha | ha <;> omega
  · intro hx
    rcases hx with hx | hx | hx | hx
    · exact ⟨⟨1, by omega⟩, by simp, hx.symm⟩
    · exact ⟨⟨2, by omega⟩, by simp, hx.symm⟩
    · exact ⟨⟨3, by omega⟩, by simp, hx.symm⟩
    · exact ⟨⟨4, by omega⟩, by simp, hx.symm⟩

private theorem liftCast_v1235 {n : ℕ} (hn : 6 ≤ n) :
    liftCast (v1235 hn) = v1235 (show 6 ≤ n + 1 by omega) := by
  apply Subtype.ext
  ext x
  change x ∈ (v1235 hn).val.map Fin.castSuccEmb ↔ x ∈ (v1235 (show 6 ≤ n + 1 by omega)).val
  simp only [v1235, Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]
  constructor
  · rintro ⟨a, ha, hax⟩
    rcases ha with ha | ha | ha | ha <;> omega
  · intro hx
    rcases hx with hx | hx | hx | hx
    · exact ⟨⟨1, by omega⟩, by simp, hx.symm⟩
    · exact ⟨⟨2, by omega⟩, by simp, hx.symm⟩
    · exact ⟨⟨3, by omega⟩, by simp, hx.symm⟩
    · exact ⟨⟨5, by omega⟩, by simp, hx.symm⟩

private def linkVertex {n : ℕ} (T : Finset (Fin n)) (hT : T.card = 3) : Vertex (n + 1) :=
  ⟨insert (Fin.last n) (T.map Fin.castSuccEmb), by
    have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
      rw [Finset.mem_map]
      rintro ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hT]⟩

theorem case_c_shifted_step {n : ℕ} (hn15 : 15 ≤ n)
    (ih_n : ∀ G : ColorFamily n, IsIntersecting G → K4.Shape.General G →
      G.card ≤ K4.Sieve.general n)
    (F : ColorFamily (n + 1)) (hi : IsIntersecting F) (hg : K4.Shape.General F)
    (hsh : IsLeftShifted F) :
    F.card ≤ K4.Sieve.general (n + 1) := by
  have hno_disj : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val := by
    intro A hA B hB hd
    have heq := hi hA hB hd
    subst heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
    exact Finset.disjoint_left.mp hd hx hx
  -- Partition F at Fin.last n
  let F_in := F.filter fun B => Fin.last n ∈ B.val
  let F_out := F.filter fun B => Fin.last n ∉ B.val
  have hF_split : F_in.card + F_out.card = F.card :=
    Finset.card_filter_add_card_filter_not (fun B : Vertex (n + 1) => Fin.last n ∈ B.val)
  -- Both {1,2,3,4} and {1,2,3,5} lie in F
  obtain ⟨hv4_F, hv5_F⟩ := mem_1234_and_1235_of_shifted (by omega) hsh (hg ⟨0, by omega⟩)
  -- 1. Build F₀ : ColorFamily n and bound F₀.card ≤ general n via ih_n
  let F₀ : ColorFamily n := Finset.univ.filter fun A => liftCast A ∈ F
  have hF₀_card : F₀.card = F_out.card := by
    refine Finset.card_bij (fun A _ => liftCast A) ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).2, last_notMem_liftCast A⟩
    · intro A₁ _ A₂ _ heq
      exact liftCast_injective heq
    · intro B hB
      obtain ⟨hBF, hlastB⟩ := Finset.mem_filter.mp hB
      let X : Finset (Fin n) := Finset.univ.filter fun x => x.castSucc ∈ B.val
      have hX_map : X.map Fin.castSuccEmb = B.val := by
        ext y
        rw [Finset.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        · intro hyB
          have hne : y ≠ Fin.last n := fun h => hlastB (h ▸ hyB)
          have hlt : y.val < n := by
            have := y.isLt
            have : y.val ≠ n := fun h => hne (Fin.ext h)
            omega
          let x : Fin n := ⟨y.val, hlt⟩
          have hxy : x.castSucc = y := Fin.ext rfl
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.symm ▸ hyB⟩, hxy⟩
      let A : Vertex n := ⟨X, by rw [← Finset.card_map Fin.castSuccEmb, hX_map, B.property]⟩
      have hlift : liftCast A = B := Subtype.ext hX_map
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hlift.symm ▸ hBF⟩, hlift⟩
  have hF₀_int : IsIntersecting F₀ := by
    intro A B hA hB hd
    have hAF : liftCast A ∈ F := (Finset.mem_filter.mp hA).2
    have hBF : liftCast B ∈ F := (Finset.mem_filter.mp hB).2
    have hd' : Disjoint (liftCast A).val (liftCast B).val :=
      (Finset.disjoint_map Fin.castSuccEmb).mpr hd
    exact liftCast_injective (hi hAF hBF hd')
  have hF₀_gen : K4.Shape.General F₀ := by
    let z₀ : Fin n := ⟨0, by omega⟩
    have hv4_0 : v1234 (by omega) ∈ F₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [liftCast_v1234 (by omega)]; exact hv4_F
    have hv5_0 : v1235 (by omega) ∈ F₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [liftCast_v1235 (by omega)]; exact hv5_F
    have hz₀_out4 : z₀ ∉ (v1234 (by omega)).val := by
      simp [z₀, v1234, Fin.ext_iff]
    have hz₀_out5 : z₀ ∉ (v1235 (by omega)).val := by
      simp [z₀, v1235, Fin.ext_iff]
    have h45_ne : (v1234 (by omega) : Vertex n) ≠ v1235 (by omega) := by
      intro h
      have hm : (⟨4, by omega⟩ : Fin n) ∈ (v1234 (by omega)).val := by simp [v1234]
      rw [h] at hm
      simp [v1235, Fin.ext_iff] at hm
    have hout_z₀ : 2 ≤ (F₀.filter fun A => z₀ ∉ A.val).card := by
      have hsub : ({v1234 (by omega), v1235 (by omega)} : Finset (Vertex n)) ⊆
          F₀.filter fun A => z₀ ∉ A.val := by
        intro X hX
        rcases Finset.mem_insert.mp hX with hX4 | hX5
        · rw [hX4]; exact Finset.mem_filter.mpr ⟨hv4_0, hz₀_out4⟩
        · rw [Finset.mem_singleton.mp hX5]; exact Finset.mem_filter.mpr ⟨hv5_0, hz₀_out5⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair h45_ne] at hc
    intro x
    by_cases hxz : x = z₀
    · subst hxz; exact hout_z₀
    · have hlt : z₀ < x := Nat.pos_of_ne_zero fun h => hxz (Fin.ext h)
      have hlt_cast : z₀.castSucc < x.castSucc := hlt
      let g : Vertex n → Vertex n := fun A => if x ∈ A.val then swapVertex z₀ x A else A
      refine hout_z₀.trans (Finset.card_le_card_of_injOn g ?_ ?_)
      · intro A hA
        obtain ⟨hAF₀, hzA⟩ := Finset.mem_filter.mp hA
        have hAF : liftCast A ∈ F := (Finset.mem_filter.mp hAF₀).2
        by_cases hxA : x ∈ A.val
        · have hg_eq : g A = swapVertex z₀ x A := by simp [g, hxA]
          rw [hg_eq]
          have hsw_in : liftCast (swapVertex z₀ x A) ∈ F := by
            rw [← swapVertex_liftCast]
            exact mem_swap_of_shifted hsh hlt_cast hAF
              ((mem_liftCast_iff A x).mpr hxA)
              (fun h => hzA ((mem_liftCast_iff A z₀).mp h))
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw_in⟩, ?_⟩
          rw [mem_swapVertex_iff, Equiv.swap_apply_right]
          exact hzA
        · have hg_eq : g A = A := by simp [g, hxA]
          rw [hg_eq]
          exact Finset.mem_filter.mpr ⟨hAF₀, hxA⟩
      · intro A hA B hB heq
        obtain ⟨_, hzA⟩ := Finset.mem_filter.mp hA
        obtain ⟨_, hzB⟩ := Finset.mem_filter.mp hB
        dsimp only [g] at heq
        by_cases hxA : x ∈ A.val
        · simp only [hxA, ↓reduceIte] at heq
          by_cases hxB : x ∈ B.val
          · simp only [hxB, ↓reduceIte] at heq
            exact swapVertex_injective z₀ x heq
          · simp only [hxB, ↓reduceIte] at heq
            have hz_in : z₀ ∈ B.val := by
              rw [← heq, mem_swapVertex_iff, Equiv.swap_apply_left]; exact hxA
            exact (hzB hz_in).elim
        · simp only [hxA, ↓reduceIte] at heq
          by_cases hxB : x ∈ B.val
          · simp only [hxB, ↓reduceIte] at heq
            have hz_in : z₀ ∈ A.val := by
              rw [heq, mem_swapVertex_iff, Equiv.swap_apply_left]; exact hxB
            exact (hzA hz_in).elim
          · simp only [hxB, ↓reduceIte] at heq
            exact heq
  have hF₀_bound : F₀.card ≤ K4.Sieve.general n := ih_n F₀ hF₀_int hF₀_gen
  -- 2. Build 3-uniform link ℱ₁ on Fin n and apply `shifted_three_link_bound`
  let ℱ₁ : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun T =>
      ∃ hT : T.card = 3, linkVertex T hT ∈ F
  have hℱ₁_sub : ℱ₁ ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 :=
    Finset.filter_subset _ _
  have hℱ₁_mem_iff : ∀ (T : Finset (Fin n)) (hT : T.card = 3),
      T ∈ ℱ₁ ↔ linkVertex T hT ∈ F := by
    intro T hT
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, hF⟩⟩; exact hF
    · intro hF
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, ⟨hT, hF⟩⟩
  have hℱ₁_card : ℱ₁.card = F_in.card := by
    symm
    refine Finset.card_bij
      (fun B _ => Finset.univ.filter fun x : Fin n => x.castSucc ∈ B.val) ?_ ?_ ?_
    · intro B hB
      obtain ⟨hBF, hlastB⟩ := Finset.mem_filter.mp hB
      let T : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.castSucc ∈ B.val
      have hmap_eq : T.map Fin.castSuccEmb = B.val.erase (Fin.last n) := by
        ext y
        rw [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Fin.castSucc_ne_last x, (Finset.mem_filter.mp hx).2⟩
        · rintro ⟨hne, hyB⟩
          have hlt : y.val < n := by
            have := y.isLt
            have : y.val ≠ n := fun h => hne (Fin.ext h)
            omega
          let x : Fin n := ⟨y.val, hlt⟩
          have hxy : x.castSucc = y := Fin.ext rfl
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.symm ▸ hyB⟩, hxy⟩
      have hTc : T.card = 3 := by
        rw [← Finset.card_map Fin.castSuccEmb, hmap_eq, Finset.card_erase_of_mem hlastB, B.property]
      have hlink : linkVertex T hTc = B := by
        apply Subtype.ext
        change insert (Fin.last n) (T.map Fin.castSuccEmb) = B.val
        rw [hmap_eq, Finset.insert_erase hlastB]
      exact (hℱ₁_mem_iff T hTc).mpr (hlink.symm ▸ hBF)
    · intro B₁ hB₁ B₂ hB₂ heq
      have hl1 : Fin.last n ∈ B₁.val := (Finset.mem_filter.mp hB₁).2
      have hl2 : Fin.last n ∈ B₂.val := (Finset.mem_filter.mp hB₂).2
      apply Subtype.ext
      ext y
      by_cases hy : y = Fin.last n
      · subst hy; simp [hl1, hl2]
      · have hlt : y.val < n := by
          have := y.isLt
          have : y.val ≠ n := fun h => hy (Fin.ext h)
          omega
        let x : Fin n := ⟨y.val, hlt⟩
        have hxy : y = x.castSucc := Fin.ext rfl
        rw [hxy]
        have hx_iff := Finset.ext_iff.mp heq x
        simpa using hx_iff
    · intro T hT
      have hTc : T.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁_sub hT)).2
      have hTF : linkVertex T hTc ∈ F := (hℱ₁_mem_iff T hTc).mp hT
      refine ⟨linkVertex T hTc,
        Finset.mem_filter.mpr ⟨hTF, Finset.mem_insert_self _ _⟩, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change x.castSucc ∈ insert (Fin.last n) (T.map Fin.castSuccEmb) ↔ x ∈ T
      simp [Fin.castSucc_ne_last]
  -- Verify intersecting, 0-shift, and hitting {1,2,3,4}/{1,2,3,5} for ℱ₁
  have hℱ₁_int : ∀ T₁ ∈ ℱ₁, ∀ T₂ ∈ ℱ₁, ¬ Disjoint T₁ T₂ := by
    intro T₁ hT₁ T₂ hT₂ hd
    have hTc₁ : T₁.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁_sub hT₁)).2
    have hTc₂ : T₂.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁_sub hT₂)).2
    have hF₁ : linkVertex T₁ hTc₁ ∈ F := (hℱ₁_mem_iff T₁ hTc₁).mp hT₁
    have hF₂ : linkVertex T₂ hTc₂ ∈ F := (hℱ₁_mem_iff T₂ hTc₂).mp hT₂
    have hrem_pos : 0 < ((Finset.univ : Finset (Fin n)) \ (T₁ ∪ T₂)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hu_le : (T₁ ∪ T₂).card ≤ 6 := (Finset.card_union_le T₁ T₂).trans (by omega)
      omega
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hrem_pos
    have hu_not : u ∉ T₁ ∪ T₂ := (Finset.mem_sdiff.mp hu_mem).2
    have huT₁ : u ∉ T₁ := fun h => hu_not (Finset.mem_union_left _ h)
    have huT₂ : u ∉ T₂ := fun h => hu_not (Finset.mem_union_right _ h)
    have hlt_u : u.castSucc < Fin.last n := u.isLt
    have hlast_in : Fin.last n ∈ (linkVertex T₁ hTc₁).val := Finset.mem_insert_self _ _
    have hu_notin : u.castSucc ∉ (linkVertex T₁ hTc₁).val := by
      change u.castSucc ∉ insert (Fin.last n) (T₁.map Fin.castSuccEmb)
      simp [Fin.castSucc_ne_last, huT₁]
    have hsw_F : swapVertex u.castSucc (Fin.last n) (linkVertex T₁ hTc₁) ∈ F :=
      mem_swap_of_shifted hsh hlt_u hF₁ hlast_in hu_notin
    have hdisj_sw : Disjoint
        (swapVertex u.castSucc (Fin.last n) (linkVertex T₁ hTc₁)).val
        (linkVertex T₂ hTc₂).val := by
      rw [swapVertex_val_eq_insert_erase hlast_in hu_notin]
      have hnot_last : Fin.last n ∉ T₁.map Fin.castSuccEmb := by
        rw [Finset.mem_map]; rintro ⟨x, _, hx⟩; exact Fin.castSucc_ne_last x hx
      have her_eq : (linkVertex T₁ hTc₁).val.erase (Fin.last n) = T₁.map Fin.castSuccEmb :=
        Finset.erase_insert hnot_last
      rw [her_eq]
      change Disjoint (insert u.castSucc (T₁.map Fin.castSuccEmb))
        (insert (Fin.last n) (T₂.map Fin.castSuccEmb))
      refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
      · simp [Fin.castSucc_ne_last, huT₂]
      · refine Finset.disjoint_insert_right.mpr ⟨hnot_last, ?_⟩
        exact (Finset.disjoint_map Fin.castSuccEmb).mpr hd
    exact hno_disj _ hsw_F _ hF₂ hdisj_sw
  let z₀ : Fin n := ⟨0, by omega⟩
  have hℱ₁_sh0 : ∀ B ∈ ℱ₁, z₀ ∉ B → ∀ w ∈ B, insert z₀ (B.erase w) ∈ ℱ₁ := by
    intro B hB hz₀B w hwB
    have hBc : B.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁_sub hB)).2
    have hBF : linkVertex B hBc ∈ F := (hℱ₁_mem_iff B hBc).mp hB
    have hw_ne : w ≠ z₀ := fun h => hz₀B (h ▸ hwB)
    have hlt_w : z₀.castSucc < w.castSucc :=
      Nat.pos_of_ne_zero fun h => hw_ne (Fin.ext h)
    have hw_in : w.castSucc ∈ (linkVertex B hBc).val :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hwB, rfl⟩)
    have hz₀_notin : z₀.castSucc ∉ (linkVertex B hBc).val := by
      change z₀.castSucc ∉ insert (Fin.last n) (B.map Fin.castSuccEmb)
      simp [Fin.castSucc_ne_last, hz₀B]
    have hsw_F : swapVertex z₀.castSucc w.castSucc (linkVertex B hBc) ∈ F :=
      mem_swap_of_shifted hsh hlt_w hBF hw_in hz₀_notin
    have hz₀_er : z₀ ∉ B.erase w := fun h => hz₀B (Finset.mem_of_mem_erase h)
    have hB'c : (insert z₀ (B.erase w)).card = 3 := by
      rw [Finset.card_insert_of_notMem hz₀_er, Finset.card_erase_of_mem hwB, hBc]
    have hlink_eq : linkVertex (insert z₀ (B.erase w)) hB'c =
        swapVertex z₀.castSucc w.castSucc (linkVertex B hBc) := by
      apply Subtype.ext
      rw [swapVertex_val_eq_insert_erase hw_in hz₀_notin]
      ext y
      change y ∈ insert (Fin.last n) ((insert z₀ (B.erase w)).map Fin.castSuccEmb) ↔
        y ∈ insert z₀.castSucc ((insert (Fin.last n) (B.map Fin.castSuccEmb)).erase w.castSucc)
      by_cases hy : y = Fin.last n
      · subst hy; simp [(Fin.castSucc_ne_last w).symm]
      · have hlt_y : y.val < n := by
          have := y.isLt
          have : y.val ≠ n := fun h => hy (Fin.ext h)
          omega
        let x : Fin n := ⟨y.val, hlt_y⟩
        have hxy : y = x.castSucc := Fin.ext rfl
        rw [hxy]
        simp [Fin.castSucc_ne_last]
    exact (hℱ₁_mem_iff _ hB'c).mpr (hlink_eq.symm ▸ hsw_F)
  let C : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  let u₁ : Fin n := ⟨4, by omega⟩
  let u₂ : Fin n := ⟨5, by omega⟩
  have hCc : C.card = 3 := by
    have h1 : (⟨1, by omega⟩ : Fin n) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) := by
      simp [Fin.ext_iff]
    have h2 : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  have hhit₁ : ∀ T ∈ ℱ₁, ¬ Disjoint T (insert u₁ C) := by
    intro T hT hd
    have hTc : T.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁_sub hT)).2
    have hTF : linkVertex T hTc ∈ F := (hℱ₁_mem_iff T hTc).mp hT
    apply hno_disj (linkVertex T hTc) hTF (v1234 (by omega)) hv4_F
    rw [← liftCast_v1234 (show 6 ≤ n by omega)]
    change Disjoint (insert (Fin.last n) (T.map Fin.castSuccEmb))
      ((v1234 (show 6 ≤ n by omega)).val.map Fin.castSuccEmb)
    refine Finset.disjoint_insert_left.mpr ⟨last_notMem_liftCast _, ?_⟩
    rw [Finset.disjoint_map]
    have heq_set : (v1234 (show 6 ≤ n by omega)).val = insert u₁ C := by
      ext x
      simp only [v1234, u₁, C, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rwa [heq_set]
  have hhit₂ : ∀ T ∈ ℱ₁, ¬ Disjoint T (insert u₂ C) := by
    intro T hT hd
    have hTc : T.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁_sub hT)).2
    have hTF : linkVertex T hTc ∈ F := (hℱ₁_mem_iff T hTc).mp hT
    apply hno_disj (linkVertex T hTc) hTF (v1235 (by omega)) hv5_F
    rw [← liftCast_v1235 (show 6 ≤ n by omega)]
    change Disjoint (insert (Fin.last n) (T.map Fin.castSuccEmb))
      ((v1235 (show 6 ≤ n by omega)).val.map Fin.castSuccEmb)
    refine Finset.disjoint_insert_left.mpr ⟨last_notMem_liftCast _, ?_⟩
    rw [Finset.disjoint_map]
    have heq_set : (v1235 (show 6 ≤ n by omega)).val = insert u₂ C := by
      ext x
      simp only [v1235, u₂, C, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rwa [heq_set]
  have hℱ₁_bound := shifted_three_link_bound hn15 z₀ C u₁ u₂
    (by simp [z₀, C, Fin.ext_iff]) hCc
    (by simp [u₁, z₀, Fin.ext_iff]) (by simp [u₂, z₀, Fin.ext_iff])
    (by simp [u₁, C, Fin.ext_iff]) (by simp [u₂, C, Fin.ext_iff])
    (by simp [u₁, u₂, Fin.ext_iff])
    ℱ₁ hℱ₁_sub hℱ₁_int hℱ₁_sh0 hhit₁ hhit₂
  have hid := case_c_binom_ident (k := n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
    show n + 1 - 5 = n - 4 by omega] at hid
  omega

/-! ## Section 4: Master Induction for `K4.Shape.GlobalBound` -/

private theorem global_general_bound_aux (k : ℕ) :
    9 ≤ k → ∀ (w : ℕ) (F : ColorFamily k),
      familyWeight F = w → IsIntersecting F → K4.Shape.General F →
      F.card ≤ K4.Sieve.general k := by
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
    intro hk9
    by_cases hk15 : k ≤ 15
    · intro _ F _ hi hg
      exact general_base_9_15 hk9 hk15 F hi hg
    · have hk16 : 16 ≤ k := by omega
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih_w =>
        intro F hw hi hg
        by_cases hex_sh : ∃ i j : Fin k, i < j ∧ shiftFamily i j F ≠ F
        · obtain ⟨i, j, hlt, hne⟩ := hex_sh
          by_cases hgen' : K4.Shape.General (shiftFamily i j F)
          · -- Case A: strict weight decrease while preserving `Shape.General`
            have hw_lt : familyWeight (shiftFamily i j F) < w := by
              rw [← hw]; exact shiftFamily_weight_lt hlt F hne
            have hle := ih_w _ hw_lt (shiftFamily i j F) rfl
              (shiftFamily_isIntersecting i j F hi) hgen'
            rwa [shiftFamily_card] at hle
          · -- Case B: `(i, j)`-shift collapses `Shape.General`
            exact case_b_collapse_bound hk16 F hi hg hlt hgen'
        · -- Case C: completely left-shifted on `k = (k - 1) + 1`
          push Not at hex_sh
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          exact case_c_shifted_step (by omega)
            (fun G hGi hGg => ih_k n (by omega) (by omega) (familyWeight G) G rfl hGi hGg)
            F hi hg hex_sh

/-- **Unconditional Global General-Family Bound**: for ALL `k ≥ 9`, every intersecting
four-uniform family `F` on `k` points with `K4.Shape.General F` (`∀ x, 2 ≤ outside x`)
satisfies `F.card ≤ K4.Sieve.general k`. -/
theorem global_general_bound : K4.Shape.GlobalBound :=
  fun hk F hi hg => global_general_bound_aux _ hk (familyWeight F) F rfl hi hg

end K4.Cap

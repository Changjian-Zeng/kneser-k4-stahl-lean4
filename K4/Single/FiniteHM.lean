import K4.Eleven.ShadowBounds

/-!
# Unconditional Four-Uniform Hilton–Milner Theorem (`k ≥ 10`)

This module proves the four-uniform Hilton–Milner inequality unconditionally for all `k ≥ 10`
(and hence `finite_hm_unconditional : K4.Stahl.FiniteHM` on `10 ≤ k ≤ 182`) via elementary
`(i, j)`-left shifting combined with `K4.Eleven.hm_ten` and `K4.Eleven.hm_eleven`.
-/

namespace K4.Single

open K4.Sieve

/-- Replace `j` by `i` in `A` when `j ∈ A.val` and `i ∉ A.val`; otherwise leave `A` unchanged. -/
def swapVertex {k : ℕ} (i j : Fin k) (A : Vertex k) : Vertex k :=
  if h : j ∈ A.val ∧ i ∉ A.val then
    ⟨insert i (A.val.erase j), by
      rw [Finset.card_insert_of_notMem (fun hi => h.2 (Finset.mem_of_mem_erase hi)),
          Finset.card_erase_of_mem h.1, A.property]⟩
  else A

/-- Standard `(i, j)`-compression action on a member `A` of `F`. -/
def shiftMember {k : ℕ} (i j : Fin k) (F : ColorFamily k) (A : Vertex k) : Vertex k :=
  if j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F then swapVertex i j A else A

/-- `(i, j)`-compressed family. -/
def shiftFamily {k : ℕ} (i j : Fin k) (F : ColorFamily k) : ColorFamily k :=
  F.image (shiftMember i j F)

private theorem swapVertex_eq_of_mem {k : ℕ} (i j : Fin k) (A : Vertex k)
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    (swapVertex i j A).val = insert i (A.val.erase j) := by
  have h : j ∈ A.val ∧ i ∉ A.val := ⟨hj, hi⟩
  simp [swapVertex, h]

private theorem swapVertex_invol {k : ℕ} (i j : Fin k) (A : Vertex k)
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    insert j (((swapVertex i j A).val).erase i) = A.val := by
  rw [swapVertex_eq_of_mem i j A hj hi,
      Finset.erase_insert (fun h => hi (Finset.mem_of_mem_erase h)),
      Finset.insert_erase hj]

private theorem shiftMember_injOn {k : ℕ} (i j : Fin k) (_hij : i ≠ j) (F : ColorFamily k) :
    Set.InjOn (shiftMember i j F) ↑F := by
  intro A₁ hA₁ A₂ hA₂ heq
  dsimp [shiftMember] at heq
  split_ifs at heq with h1 h2 h2
  · apply Subtype.ext
    rw [← swapVertex_invol i j A₁ h1.1 h1.2.1,
        ← swapVertex_invol i j A₂ h2.1 h2.2.1, heq]
  · exact (h1.2.2 (heq ▸ hA₂)).elim
  · exact (h2.2.2 (heq.symm ▸ hA₁)).elim
  · exact heq

private theorem shiftFamily_card {k : ℕ} (i j : Fin k) (hij : i ≠ j) (F : ColorFamily k) :
    (shiftFamily i j F).card = F.card :=
  Finset.card_image_of_injOn (shiftMember_injOn i j hij F)

private theorem vertex_not_disjoint_self {k : ℕ} (A : Vertex k) : ¬ Disjoint A.val A.val := by
  intro hd
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
  exact Finset.disjoint_left.mp hd hx hx

private theorem shiftFamily_isIntersecting {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (F : ColorFamily k) (hiF : IsIntersecting F) :
    IsIntersecting (shiftFamily i j F) := by
  intro A' B' hA' hB' hdisj
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
  change Disjoint (shiftMember i j F A).val (shiftMember i j F B).val at hdisj
  dsimp [shiftMember] at hdisj
  split_ifs at hdisj with h1 h2 h2
  · exfalso
    rw [swapVertex_eq_of_mem i j A h1.1 h1.2.1,
        swapVertex_eq_of_mem i j B h2.1 h2.2.1] at hdisj
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i _) (Finset.mem_insert_self i _)
  · exfalso
    rw [swapVertex_eq_of_mem i j A h1.1 h1.2.1] at hdisj
    have hiB : i ∉ B.val := fun hib => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i _) hib
    have hd_er : Disjoint (A.val.erase j) B.val :=
      hdisj.mono_left (Finset.subset_insert i _)
    have hjB : j ∈ B.val := by
      by_contra hjb
      have hdAB : Disjoint A.val B.val := by
        rw [← Finset.insert_erase h1.1]
        exact Finset.disjoint_insert_left.mpr ⟨hjb, hd_er⟩
      exact vertex_not_disjoint_self A ((hiF hA hB hdAB) ▸ hdAB)
    have hswapB : swapVertex i j B ∈ F := by
      by_contra hnot
      exact h2 ⟨hjB, hiB, hnot⟩
    have hd_swap : Disjoint A.val (swapVertex i j B).val := by
      rw [← Finset.insert_erase h1.1, swapVertex_eq_of_mem i j B hjB hiB]
      refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
      · simp [hij.symm]
      · refine Finset.disjoint_insert_right.mpr ⟨fun hi_er => h1.2.1 (Finset.mem_of_mem_erase hi_er), ?_⟩
        exact hd_er.mono_right (Finset.erase_subset j B.val)
    have heq := hiF hA hswapB hd_swap
    exact vertex_not_disjoint_self A (heq ▸ hd_swap)
  · exfalso
    rw [swapVertex_eq_of_mem i j B h2.1 h2.2.1] at hdisj
    have hiA : i ∉ A.val := fun hia =>
      Finset.disjoint_right.mp hdisj (Finset.mem_insert_self i _) hia
    have hd_er : Disjoint A.val (B.val.erase j) :=
      hdisj.mono_right (Finset.subset_insert i _)
    have hjA : j ∈ A.val := by
      by_contra hja
      have hdAB : Disjoint A.val B.val := by
        rw [← Finset.insert_erase h2.1]
        exact Finset.disjoint_insert_right.mpr ⟨hja, hd_er⟩
      exact vertex_not_disjoint_self A ((hiF hA hB hdAB) ▸ hdAB)
    have hswapA : swapVertex i j A ∈ F := by
      by_contra hnot
      exact h1 ⟨hjA, hiA, hnot⟩
    have hd_swap : Disjoint (swapVertex i j A).val B.val := by
      rw [← Finset.insert_erase h2.1, swapVertex_eq_of_mem i j A hjA hiA]
      refine Finset.disjoint_insert_right.mpr ⟨?_, ?_⟩
      · simp [hij.symm]
      · refine Finset.disjoint_insert_left.mpr ⟨fun hi_er => h2.2.1 (Finset.mem_of_mem_erase hi_er), ?_⟩
        exact hd_er.mono_left (Finset.erase_subset j A.val)
    have heq := hiF hswapA hB hd_swap
    exact vertex_not_disjoint_self B (heq.symm ▸ hd_swap)
  · exact (vertex_not_disjoint_self A ((hiF hA hB hdisj) ▸ hdisj)).elim

/-- Total coordinate weight of a 4-family, strictly decreased by any non-trivial `(i < j)` shift. -/
def familyWeight {k : ℕ} (F : ColorFamily k) : ℕ :=
  ∑ A ∈ F, ∑ x ∈ A.val, x.val

private theorem shiftMember_weight_le {k : ℕ} (i j : Fin k) (hij : i < j)
    (F : ColorFamily k) (A : Vertex k) :
    (∑ x ∈ (shiftMember i j F A).val, x.val) ≤ ∑ x ∈ A.val, x.val := by
  dsimp [shiftMember]
  split_ifs with h
  · rw [swapVertex_eq_of_mem i j A h.1 h.2.1,
        Finset.sum_insert (fun hi => h.2.1 (Finset.mem_of_mem_erase hi))]
    have hs := Finset.add_sum_erase A.val (fun x : Fin k => x.val) h.1
    have hlt : i.val < j.val := hij
    omega
  · exact le_rfl

private theorem shiftMember_weight_lt_of_ne {k : ℕ} (i j : Fin k) (hij : i < j)
    (F : ColorFamily k) (A : Vertex k) (hne : shiftMember i j F A ≠ A) :
    (∑ x ∈ (shiftMember i j F A).val, x.val) < ∑ x ∈ A.val, x.val := by
  dsimp [shiftMember] at hne ⊢
  split_ifs at hne ⊢ with h
  · rw [swapVertex_eq_of_mem i j A h.1 h.2.1,
        Finset.sum_insert (fun hi => h.2.1 (Finset.mem_of_mem_erase hi))]
    have hs := Finset.add_sum_erase A.val (fun x : Fin k => x.val) h.1
    have hlt : i.val < j.val := hij
    omega
  · exact (hne rfl).elim

private theorem shiftFamily_weight_lt {k : ℕ} (i j : Fin k) (hij : i < j)
    (F : ColorFamily k) (hne : shiftFamily i j F ≠ F) :
    familyWeight (shiftFamily i j F) < familyWeight F := by
  have hex : ∃ A ∈ F, shiftMember i j F A ≠ A := by
    by_contra! hall
    apply hne
    unfold shiftFamily
    calc
      F.image (shiftMember i j F) = F.image id :=
        Finset.image_congr fun A hA => hall A hA
      _ = F := Finset.image_id
  obtain ⟨A₀, hA₀, hne₀⟩ := hex
  unfold familyWeight shiftFamily
  rw [Finset.sum_image (shiftMember_injOn i j (ne_of_lt hij) F)]
  exact Finset.sum_lt_sum (fun A _ => shiftMember_weight_le i j hij F A)
    ⟨A₀, hA₀, shiftMember_weight_lt_of_ne i j hij F A₀ hne₀⟩

private theorem shiftFamily_outside_other {k : ℕ} (i j x : Fin k) (hxi : x ≠ i)
    (F : ColorFamily k) (hx : 1 ≤ (F.filter fun A => x ∉ A.val).card) :
    1 ≤ ((shiftFamily i j F).filter fun A => x ∉ A.val).card := by
  obtain ⟨A, hAF⟩ := Finset.card_pos.mp hx
  obtain ⟨hA, hxA⟩ := Finset.mem_filter.mp hAF
  refine Finset.card_pos.mpr ⟨shiftMember i j F A, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image_of_mem _ hA
  · dsimp [shiftMember]
    split_ifs with h
    · rw [swapVertex_eq_of_mem i j A h.1 h.2.1]
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨hxi, fun hx' => hxA hx'.2⟩
    · exact hxA

/-- Polynomial comparison `C(m, 2) + 54 + 16*(m - 8) ≤ hm (m + 2)` for all `m ≥ 10`. -/
private theorem cross_poly_le_hm {m : ℕ} (hm10 : 10 ≤ m) :
    m.choose 2 + (54 + 16 * (m - 8)) ≤ hm (m + 2) := by
  have hsub : (m - 3).choose 3 ≤ (m + 1).choose 3 := Nat.choose_le_choose 3 (by omega)
  have h6 : 6 * (m.choose 2 + (54 + 16 * (m - 8))) + 6 * (m - 3).choose 3 ≤
      6 * (m + 1).choose 3 + 6 := by
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      have hd := (Nat.descFactorial_eq_factorial_mul_choose m 2).symm
      simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at hd
      exact hd.trans (by ring)
    have hm2 : 6 * m.choose 2 = 3 * (m * (m - 1)) := by omega
    have hp1 := p3_eq (m + 1)
    have hp2 := p3_eq (m - 3)
    rw [Nat.mul_add, hm2, ← hp1, ← hp2]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm10
    unfold p3
    rw [show 10 + d + 1 - 1 = 10 + d by omega,
        show 10 + d + 1 - 2 = 9 + d by omega,
        show 10 + d - 8 = 2 + d by omega,
        show 10 + d - 3 = 7 + d by omega,
        show 7 + d - 1 = 6 + d by omega,
        show 7 + d - 2 = 5 + d by omega,
        show 10 + d - 1 = 9 + d by omega]
    ring_nf
    omega
  unfold hm K4.Sieve.star
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 5 = m - 3 by omega]
  omega

/-- Key cross-intersection bound for disjoint nonempty 3-uniform families `𝒮, 𝒯 ⊆ U_base.powersetCard 3`
on `m = U_base.card ≥ 10` points: `C(m, 2) + 𝒮.card + 𝒯.card ≤ hm (m + 2)`. -/
private theorem cross_disjoint_three_bound {k : ℕ} (U_base : Finset (Fin k))
    (hm10 : 10 ≤ U_base.card)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮_sub : 𝒮 ⊆ U_base.powersetCard 3) (h𝒯_sub : 𝒯 ⊆ U_base.powersetCard 3)
    (h𝒮_ne : 𝒮.Nonempty) (h𝒯_ne : 𝒯.Nonempty)
    (hdisj : Disjoint 𝒮 𝒯)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    U_base.card.choose 2 + 𝒮.card + 𝒯.card ≤ hm (U_base.card + 2) := by
  classical
  set m := U_base.card
  have single_hit : ∀ X₀ : Finset (Fin k), X₀ ∈ U_base.powersetCard 3 →
      (∀ W ∈ 𝒮 ∪ 𝒯, ¬ Disjoint W X₀) →
      m.choose 2 + 𝒮.card + 𝒯.card ≤ hm (m + 2) := by
    intro X₀ hX₀ hhit
    obtain ⟨hX₀S, hX₀3⟩ := Finset.mem_powersetCard.mp hX₀
    have hsub : 𝒮 ∪ 𝒯 ⊆ U_base.powersetCard 3 \ (U_base \ X₀).powersetCard 3 := by
      intro W hW
      refine Finset.mem_sdiff.mpr ⟨(Finset.union_subset h𝒮_sub h𝒯_sub) hW, ?_⟩
      intro hmiss
      have hWS := (Finset.mem_powersetCard.mp hmiss).1
      exact hhit W hW (Finset.disjoint_left.mpr fun x hxW hxX =>
        (Finset.mem_sdiff.mp (hWS hxW)).2 hxX)
    have hcard_u : (𝒮 ∪ 𝒯).card ≤ m.choose 3 - (m - 3).choose 3 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono Finset.sdiff_subset),
          Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset hX₀S, hX₀3] at hle
      exact hle
    rw [Finset.card_union_of_disjoint hdisj] at hcard_u
    have hpascal : m.choose 2 + m.choose 3 = (m + 1).choose 3 := by
      simpa [Nat.add_comm] using (Nat.choose_succ_succ m 2).symm
    have hsub3 : (m - 3).choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 (by omega)
    unfold hm K4.Sieve.star
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 5 = m - 3 by omega]
    omega
  by_cases h𝒯_int : ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, ¬ Disjoint T₁ T₂
  · obtain ⟨T₀, hT₀⟩ := h𝒯_ne
    refine single_hit T₀ (h𝒯_sub hT₀) fun W hW => ?_
    rcases Finset.mem_union.mp hW with hWS | hWT
    · exact hcross W hWS T₀ hT₀
    · exact h𝒯_int W hWT T₀ hT₀
  · by_cases h𝒮_int : ∀ S₁ ∈ 𝒮, ∀ S₂ ∈ 𝒮, ¬ Disjoint S₁ S₂
    · obtain ⟨S₀, hS₀⟩ := h𝒮_ne
      refine single_hit S₀ (h𝒮_sub hS₀) fun W hW => ?_
      rcases Finset.mem_union.mp hW with hWS | hWT
      · exact h𝒮_int W hWS S₀ hS₀
      · exact fun hd => hcross S₀ hS₀ W hWT hd.symm
    · push Not at h𝒯_int h𝒮_int
      obtain ⟨T₁, hT₁, T₂, hT₂, hdT⟩ := h𝒯_int
      obtain ⟨A₁, hA₁, A₂, hA₂, hdA⟩ := h𝒮_int
      obtain ⟨hT₁U, hT₁3⟩ := Finset.mem_powersetCard.mp (h𝒯_sub hT₁)
      obtain ⟨hT₂U, hT₂3⟩ := Finset.mem_powersetCard.mp (h𝒯_sub hT₂)
      obtain ⟨hA₁U, hA₁3⟩ := Finset.mem_powersetCard.mp (h𝒮_sub hA₁)
      obtain ⟨hA₂U, hA₂3⟩ := Finset.mem_powersetCard.mp (h𝒮_sub hA₂)
      obtain ⟨a, haA₁, haT₁⟩ := Finset.not_disjoint_iff.mp (hcross A₁ hA₁ T₁ hT₁)
      obtain ⟨b, hbA₂, hbT₂⟩ := Finset.not_disjoint_iff.mp (hcross A₂ hA₂ T₂ hT₂)
      obtain ⟨a', ha'A₁, ha'T₂⟩ := Finset.not_disjoint_iff.mp (hcross A₁ hA₁ T₂ hT₂)
      obtain ⟨b', hb'A₂, hb'T₁⟩ := Finset.not_disjoint_iff.mp (hcross A₂ hA₂ T₁ hT₁)
      have ha_ne_a' : a ≠ a' := fun e => Finset.disjoint_left.mp hdT haT₁ (e ▸ ha'T₂)
      have hb_ne_b' : b ≠ b' := fun e => Finset.disjoint_left.mp hdT hb'T₁ (e ▸ hbT₂)
      have ha_ne_b : a ≠ b := fun e => Finset.disjoint_left.mp hdT haT₁ (e ▸ hbT₂)
      have ha'_ne_b' : a' ≠ b' := fun e => Finset.disjoint_left.mp hdT hb'T₁ (e ▸ ha'T₂)
      have ha_ne_b' : a ≠ b' := fun e => Finset.disjoint_left.mp hdA haA₁ (e ▸ hb'A₂)
      let U_raw := (T₁ ∪ T₂) ∪ (A₁ ∪ A₂)
      have hU_sub : U_raw ⊆ U_base :=
        Finset.union_subset (Finset.union_subset hT₁U hT₂U) (Finset.union_subset hA₁U hA₂U)
      have hT12_card : (T₁ ∪ T₂).card = 6 := by
        rw [Finset.card_union_of_disjoint hdT, hT₁3, hT₂3]
      have hU_le8 : U_raw.card ≤ 8 := by
        have hA1_diff : (A₁ \ (T₁ ∪ T₂)).card ≤ 1 := by
          have hsub_aa' : ({a, a'} : Finset (Fin k)) ⊆ A₁ ∩ (T₁ ∪ T₂) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨haA₁, Finset.mem_union_left _ haT₁⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_inter.mpr ⟨ha'A₁, Finset.mem_union_right _ ha'T₂⟩
          have h2 : 2 ≤ (A₁ ∩ (T₁ ∪ T₂)).card := by
            rw [← Finset.card_pair ha_ne_a']; exact Finset.card_le_card hsub_aa'
          have he := Finset.card_sdiff_add_card_inter A₁ (T₁ ∪ T₂)
          omega
        have hA2_diff : (A₂ \ (T₁ ∪ T₂)).card ≤ 1 := by
          have hsub_bb' : ({b, b'} : Finset (Fin k)) ⊆ A₂ ∩ (T₁ ∪ T₂) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨hbA₂, Finset.mem_union_right _ hbT₂⟩
            · rw [Finset.mem_singleton.mp hx']
              exact Finset.mem_inter.mpr ⟨hb'A₂, Finset.mem_union_left _ hb'T₁⟩
          have h2 : 2 ≤ (A₂ ∩ (T₁ ∪ T₂)).card := by
            rw [← Finset.card_pair hb_ne_b']; exact Finset.card_le_card hsub_bb'
          have he := Finset.card_sdiff_add_card_inter A₂ (T₁ ∪ T₂)
          omega
        have hsub_u : U_raw ⊆ (T₁ ∪ T₂) ∪ (A₁ \ (T₁ ∪ T₂)) ∪ (A₂ \ (T₁ ∪ T₂)) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hT | hA
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hT)
          · by_cases hxT : x ∈ T₁ ∪ T₂
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxT)
            · rcases Finset.mem_union.mp hA with hx1 | hx2
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx1, hxT⟩))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx2, hxT⟩)
        have hle1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        have hle2 := Finset.card_union_le (T₁ ∪ T₂) (A₁ \ (T₁ ∪ T₂))
        omega
      obtain ⟨U₀, hU_in, hU₀_sub, hU₀8⟩ :=
        Finset.exists_subsuperset_card_eq hU_sub hU_le8 (show 8 ≤ m by omega)
      have hT₁_U₀ : T₁ ⊆ U₀ := Finset.Subset.trans (Finset.subset_union_left.trans Finset.subset_union_left) hU_in
      have hT₂_U₀ : T₂ ⊆ U₀ := Finset.Subset.trans (Finset.subset_union_right.trans Finset.subset_union_left) hU_in
      have hA₁_U₀ : A₁ ⊆ U₀ := Finset.Subset.trans (Finset.subset_union_left.trans Finset.subset_union_right) hU_in
      have hA₂_U₀ : A₂ ⊆ U₀ := Finset.Subset.trans (Finset.subset_union_right.trans Finset.subset_union_right) hU_in
      set 𝒰 := 𝒮 ∪ 𝒯
      set 𝒰₃ := 𝒰.filter fun X => X ⊆ U₀
      set 𝒰₂ := 𝒰.filter fun X => ¬ X ⊆ U₀
      have h𝒰_part : 𝒰₃.card + 𝒰₂.card = 𝒰.card :=
        Finset.card_filter_add_card_filter_not (s := 𝒰) (fun X => X ⊆ U₀)
      -- Part 1: 𝒰₃.card ≤ 54
      have h𝒰₃_le : 𝒰₃.card ≤ 54 := by
        have hAT1_le5 : (A₁ ∪ T₁).card ≤ 5 := by
          have he := Finset.card_union_add_card_inter A₁ T₁
          have h1 : 1 ≤ (A₁ ∩ T₁).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haA₁, haT₁⟩⟩
          omega
        have hAT2_le5 : (A₁ ∪ T₂).card ≤ 5 := by
          have he := Finset.card_union_add_card_inter A₁ T₂
          have h1 : 1 ≤ (A₁ ∩ T₂).card := Finset.card_pos.mpr ⟨a', Finset.mem_inter.mpr ⟨ha'A₁, ha'T₂⟩⟩
          omega
        have hdiff1 : 3 ≤ (U₀ \ (A₁ ∪ T₁)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hA₁_U₀ hT₁_U₀), hU₀8]; omega
        have hdiff2 : 3 ≤ (U₀ \ (A₁ ∪ T₂)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.union_subset hA₁_U₀ hT₂_U₀), hU₀8]; omega
        obtain ⟨Z₁, hZ₁_sub, hZ₁3⟩ := Finset.exists_subset_card_eq hdiff1
        obtain ⟨Z₂, hZ₂_sub, hZ₂3⟩ := Finset.exists_subset_card_eq hdiff2
        have hZne : Z₁ ≠ Z₂ := by
          intro heq
          have hZ_out : Z₁ ⊆ U₀ \ (T₁ ∪ T₂) := by
            intro x hx
            have hx1 := Finset.mem_sdiff.mp (hZ₁_sub hx)
            have hx2 := Finset.mem_sdiff.mp (hZ₂_sub (heq ▸ hx))
            exact Finset.mem_sdiff.mpr ⟨hx1.1, Finset.notMem_union.mpr
              ⟨(Finset.notMem_union.mp hx1.2).2, (Finset.notMem_union.mp hx2.2).2⟩⟩
          have hle := Finset.card_le_card hZ_out
          rw [hZ₁3, Finset.card_sdiff_of_subset (Finset.union_subset hT₁_U₀ hT₂_U₀),
              hU₀8, hT12_card] at hle
          omega
        have hZ₁_pow : Z₁ ∈ U₀.powersetCard 3 :=
          Finset.mem_powersetCard.mpr ⟨hZ₁_sub.trans Finset.sdiff_subset, hZ₁3⟩
        have hZ₂_pow : Z₂ ∈ U₀.powersetCard 3 :=
          Finset.mem_powersetCard.mpr ⟨hZ₂_sub.trans Finset.sdiff_subset, hZ₂3⟩
        have hZ_sub_pow : ({Z₁, Z₂} : Finset (Finset (Fin k))) ⊆ U₀.powersetCard 3 := by
          intro Z hZ
          rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact hZ₁_pow
          · exact (Finset.mem_singleton.mp hZ') ▸ hZ₂_pow
        have h𝒰₃_sub : 𝒰₃ ⊆ U₀.powersetCard 3 \ {Z₁, Z₂} := by
          intro X hX
          obtain ⟨hX𝒰, hXU₀⟩ := Finset.mem_filter.mp hX
          have hX3 : X.card = 3 := (Finset.mem_powersetCard.mp ((Finset.union_subset h𝒮_sub h𝒯_sub) hX𝒰)).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hXU₀, hX3⟩, ?_⟩
          intro hbad
          rcases Finset.mem_insert.mp hbad with hXZ₁ | hZ'
          · rw [hXZ₁] at hX𝒰
            rcases Finset.mem_union.mp hX𝒰 with hXS | hXT
            · exact hcross Z₁ hXS T₁ hT₁ (Finset.disjoint_left.mpr fun x hxZ hxT =>
                (Finset.notMem_union.mp (Finset.mem_sdiff.mp (hZ₁_sub hxZ)).2).2 hxT)
            · exact hcross A₁ hA₁ Z₁ hXT (Finset.disjoint_right.mpr fun x hxZ hxA =>
                (Finset.notMem_union.mp (Finset.mem_sdiff.mp (hZ₁_sub hxZ)).2).1 hxA)
          · rw [Finset.mem_singleton.mp hZ'] at hX𝒰
            rcases Finset.mem_union.mp hX𝒰 with hXS | hXT
            · exact hcross Z₂ hXS T₂ hT₂ (Finset.disjoint_left.mpr fun x hxZ hxT =>
                (Finset.notMem_union.mp (Finset.mem_sdiff.mp (hZ₂_sub hxZ)).2).2 hxT)
            · exact hcross A₁ hA₁ Z₂ hXT (Finset.disjoint_right.mpr fun x hxZ hxA =>
                (Finset.notMem_union.mp (Finset.mem_sdiff.mp (hZ₂_sub hxZ)).2).1 hxA)
        have hle := Finset.card_le_card h𝒰₃_sub
        rw [Finset.card_sdiff_of_subset hZ_sub_pow, Finset.card_powersetCard,
            hU₀8, Finset.card_pair hZne] at hle
        exact hle.trans (by decide)
      -- Part 2: 𝒰₂.card ≤ 16 * (m - 8)
      have h𝒰₂_le : 𝒰₂.card ≤ 16 * (m - 8) := by
        let CP := fun (X Y : Finset (Fin k)) =>
          (X ×ˢ Y).image fun p => ({p.1, p.2} : Finset (Fin k))
        have hCP_T : (CP T₁ T₂).card ≤ 9 :=
          Finset.card_image_le.trans (by rw [Finset.card_product, hT₁3, hT₂3])
        have hCP_A : (CP A₁ A₂).card ≤ 9 :=
          Finset.card_image_le.trans (by rw [Finset.card_product, hA₁3, hA₂3])
        let P₁ : Finset (Fin k) := {a, b}
        let P₂ : Finset (Fin k) := {a', b'}
        have hPne : P₁ ≠ P₂ := by
          intro heq
          have hm_in : a ∈ P₂ := heq ▸ (by simp [P₁])
          simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hm_in
          rcases hm_in with h1 | h2
          · exact ha_ne_a' h1
          · exact ha_ne_b' h2
        have hP_inter : ({P₁, P₂} : Finset (Finset (Fin k))) ⊆ CP T₁ T₂ ∩ CP A₁ A₂ := by
          intro P hP
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haT₁, hbT₂⟩, rfl⟩
            · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haA₁, hbA₂⟩, rfl⟩
          · rw [Finset.mem_singleton.mp hP']
            refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨(b', a'), Finset.mem_product.mpr ⟨hb'T₁, ha'T₂⟩,
                by simp [P₂, Finset.pair_comm]⟩
            · exact Finset.mem_image.mpr ⟨(a', b'), Finset.mem_product.mpr ⟨ha'A₁, hb'A₂⟩, rfl⟩
        have hCP_inter_ge : 2 ≤ (CP T₁ T₂ ∩ CP A₁ A₂).card := by
          rw [← Finset.card_pair hPne]; exact Finset.card_le_card hP_inter
        set P_good := CP T₁ T₂ ∪ CP A₁ A₂
        have hP_good_le : P_good.card ≤ 16 := by
          have he := Finset.card_union_add_card_inter (CP T₁ T₂) (CP A₁ A₂)
          change P_good.card + (CP T₁ T₂ ∩ CP A₁ A₂).card = (CP T₁ T₂).card + (CP A₁ A₂).card at he
          omega
        let Cand := P_good ×ˢ (U_base \ U₀).powersetCard 1
        have hCand_le : Cand.card ≤ 16 * (m - 8) := by
          rw [Finset.card_product, Finset.card_powersetCard,
              Finset.card_sdiff_of_subset hU₀_sub, hU₀8, Nat.choose_one_right]
          exact Nat.mul_le_mul_right (m - 8) hP_good_le
        have hinj : 𝒰₂.card ≤ Cand.card := by
          refine Finset.card_le_card_of_injOn (fun X => (X ∩ U₀, X \ U₀)) ?_ ?_
          · intro X hX
            obtain ⟨hX𝒰, hXnot⟩ := Finset.mem_filter.mp hX
            obtain ⟨hXU_base, hX3⟩ := Finset.mem_powersetCard.mp
              ((Finset.union_subset h𝒮_sub h𝒯_sub) hX𝒰)
            have hlt3 : (X ∩ U₀).card < 3 := by
              rw [← hX3]
              exact Finset.card_lt_card ⟨Finset.inter_subset_left,
                fun hs => hXnot (hs.trans Finset.inter_subset_right)⟩
            have hge2_and_mem : 2 ≤ (X ∩ U₀).card ∧ X ∩ U₀ ∈ P_good := by
              rcases Finset.mem_union.mp hX𝒰 with hXS | hXT
              · obtain ⟨u, huX, huT₁⟩ := Finset.not_disjoint_iff.mp (hcross X hXS T₁ hT₁)
                obtain ⟨v, hvX, hvT₂⟩ := Finset.not_disjoint_iff.mp (hcross X hXS T₂ hT₂)
                have huv : u ≠ v := fun e => Finset.disjoint_left.mp hdT huT₁ (e ▸ hvT₂)
                have hsub : ({u, v} : Finset (Fin k)) ⊆ X ∩ U₀ := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_inter.mpr ⟨huX, hT₁_U₀ huT₁⟩
                  · rw [Finset.mem_singleton.mp hz']
                    exact Finset.mem_inter.mpr ⟨hvX, hT₂_U₀ hvT₂⟩
                have h2 : 2 ≤ (X ∩ U₀).card := by
                  rw [← Finset.card_pair huv]; exact Finset.card_le_card hsub
                have heq : X ∩ U₀ = {u, v} :=
                  (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; omega)).symm
                refine ⟨h2, Finset.mem_union_left _ ?_⟩
                rw [heq]
                exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huT₁, hvT₂⟩, rfl⟩
              · obtain ⟨u, huA₁, huX⟩ := Finset.not_disjoint_iff.mp (hcross A₁ hA₁ X hXT)
                obtain ⟨v, hvA₂, hvX⟩ := Finset.not_disjoint_iff.mp (hcross A₂ hA₂ X hXT)
                have huv : u ≠ v := fun e => Finset.disjoint_left.mp hdA huA₁ (e ▸ hvA₂)
                have hsub : ({u, v} : Finset (Fin k)) ⊆ X ∩ U₀ := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_inter.mpr ⟨huX, hA₁_U₀ huA₁⟩
                  · rw [Finset.mem_singleton.mp hz']
                    exact Finset.mem_inter.mpr ⟨hvX, hA₂_U₀ hvA₂⟩
                have h2 : 2 ≤ (X ∩ U₀).card := by
                  rw [← Finset.card_pair huv]; exact Finset.card_le_card hsub
                have heq : X ∩ U₀ = {u, v} :=
                  (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; omega)).symm
                refine ⟨h2, Finset.mem_union_right _ ?_⟩
                rw [heq]
                exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huA₁, hvA₂⟩, rfl⟩
            refine Finset.mem_product.mpr ⟨hge2_and_mem.2, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · exact Finset.sdiff_subset_sdiff hXU_base (Finset.Subset.refl _)
            · have he := Finset.card_sdiff_add_card_inter X U₀
              have hi2 : (X ∩ U₀).card = 2 := by
                have hge2 := hge2_and_mem.1
                omega
              rw [hX3, hi2] at he
              exact Nat.add_right_cancel he
          · intro X₁ _ X₂ _ heq
            have h1 : X₁ ∩ U₀ = X₂ ∩ U₀ := congrArg Prod.fst heq
            have h2 : X₁ \ U₀ = X₂ \ U₀ := congrArg Prod.snd heq
            rw [← Finset.sdiff_union_inter X₁ U₀, ← Finset.sdiff_union_inter X₂ U₀, h1, h2]
        exact hinj.trans hCand_le
      have h𝒰_le : 𝒮.card + 𝒯.card ≤ 54 + 16 * (m - 8) := by
        rw [← Finset.card_union_of_disjoint hdisj]
        change 𝒰.card ≤ 54 + 16 * (m - 8)
        rw [← h𝒰_part]
        omega
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left h𝒰_le (m.choose 2)).trans (cross_poly_le_hm hm10)

/-- Boundary branch of `(i, j)`-shifting (`k ≥ 12`): if `shiftFamily i j F` gains `i` as a
common point, then `F.card ≤ hm k`. -/
private theorem hm_of_shift_creates_center {k : ℕ} (hk12 : 12 ≤ k)
    (F : ColorFamily k) (hiF : IsIntersecting F)
    (hn : ∀ x : Fin k, 1 ≤ (F.filter fun A => x ∉ A.val).card)
    (i j : Fin k) (hij : i ≠ j)
    (hcenter : ∀ A' ∈ shiftFamily i j F, i ∈ A'.val) :
    F.card ≤ hm k := by
  classical
  have hall_ij : ∀ A ∈ F, i ∈ A.val ∨ j ∈ A.val := by
    intro A hA
    by_contra! hneither
    obtain ⟨hiA, hjA⟩ := hneither
    have hmem : shiftMember i j F A ∈ shiftFamily i j F := Finset.mem_image_of_mem _ hA
    have hi_in := hcenter _ hmem
    have hnot : ¬ (j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F) := fun h => hjA h.1
    dsimp [shiftMember] at hi_in
    simp only [hnot, ↓reduceIte] at hi_in
    exact hiA hi_in
  have hmoved : ∀ B ∈ F, i ∉ B.val → j ∈ B.val → swapVertex i j B ∉ F := by
    intro B hB hiB hjB hswap_in
    have hmem : shiftMember i j F B ∈ shiftFamily i j F := Finset.mem_image_of_mem _ hB
    have hi_in := hcenter _ hmem
    have hnot : ¬ (j ∈ B.val ∧ i ∉ B.val ∧ swapVertex i j B ∉ F) := fun h => h.2.2 hswap_in
    dsimp [shiftMember] at hi_in
    simp only [hnot, ↓reduceIte] at hi_in
    exact hiB hi_in
  by_cases hout_i : (F.filter fun A => i ∉ A.val).card = 1
  · exact one_exception F hiF i hout_i
  · by_cases hout_j : (F.filter fun A => j ∉ A.val).card = 1
    · exact one_exception F hiF j hout_j
    · set F_ij := F.filter fun A => i ∈ A.val ∧ j ∈ A.val
      set F_i := F.filter fun A => i ∈ A.val ∧ j ∉ A.val
      set F_j := F.filter fun A => i ∉ A.val ∧ j ∈ A.val
      have hFi_eq : F.filter (fun A => j ∉ A.val) = F_i := by
        ext A
        simp only [F_i, Finset.mem_filter]
        exact ⟨fun ⟨hA, hjA⟩ => ⟨hA, (hall_ij A hA).resolve_right hjA, hjA⟩,
               fun ⟨hA, _, hjA⟩ => ⟨hA, hjA⟩⟩
      have hFj_eq : F.filter (fun A => i ∉ A.val) = F_j := by
        ext A
        simp only [F_j, Finset.mem_filter]
        exact ⟨fun ⟨hA, hiA⟩ => ⟨hA, hiA, (hall_ij A hA).resolve_left hiA⟩,
               fun ⟨hA, hiA, _⟩ => ⟨hA, hiA⟩⟩
      have hFi_ge2 : 2 ≤ F_i.card := by
        have h1 := hn j; rw [hFi_eq] at h1 hout_j; omega
      have hFj_ge2 : 2 ≤ F_j.card := by
        have h1 := hn i; rw [hFj_eq] at h1 hout_i; omega
      have hF_part : F.card = F_ij.card + F_i.card + F_j.card := by
        have hp1 := Finset.card_filter_add_card_filter_not (s := F) (fun A => i ∈ A.val)
        have hp2 := Finset.card_filter_add_card_filter_not
          (s := F.filter fun A => i ∈ A.val) (fun A => j ∈ A.val)
        simp only [Finset.filter_filter] at hp2
        change F_ij.card + F_i.card = (F.filter fun A => i ∈ A.val).card at hp2
        rw [hFj_eq] at hp1
        omega
      let U_base := (Finset.univ : Finset (Fin k)) \ {i, j}
      have hU_card : U_base.card = k - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hij]
      have hFij_le : F_ij.card ≤ U_base.card.choose 2 := by
        rw [← Finset.card_powersetCard]
        refine Finset.card_le_card_of_injOn (fun A : Vertex k => A.val \ {i, j}) ?_ ?_
        · intro A hA
          obtain ⟨_, hiA, hjA⟩ := Finset.mem_filter.mp hA
          have hsub : ({i, j} : Finset (Fin k)) ⊆ A.val := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hiA
            · exact (Finset.mem_singleton.mp hx') ▸ hjA
          refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
          rw [Finset.card_sdiff_of_subset hsub, A.property, Finset.card_pair hij]
        · intro A₁ hA₁ A₂ hA₂ heq
          dsimp only at heq
          have hs1 : ({i, j} : Finset (Fin k)) ⊆ A₁.val := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (Finset.mem_filter.mp hA₁).2.1
            · exact (Finset.mem_singleton.mp hx') ▸ (Finset.mem_filter.mp hA₁).2.2
          have hs2 : ({i, j} : Finset (Fin k)) ⊆ A₂.val := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (Finset.mem_filter.mp hA₂).2.1
            · exact (Finset.mem_singleton.mp hx') ▸ (Finset.mem_filter.mp hA₂).2.2
          apply Subtype.ext
          rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
      let 𝒮 := F_i.image fun A => A.val.erase i
      let 𝒯 := F_j.image fun B => B.val.erase j
      have h𝒮_card : 𝒮.card = F_i.card := by
        refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq => ?_
        apply Subtype.ext
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.1,
            ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.1, heq]
      have h𝒯_card : 𝒯.card = F_j.card := by
        refine Finset.card_image_of_injOn fun B₁ hB₁ B₂ hB₂ heq => ?_
        apply Subtype.ext
        rw [← Finset.insert_erase (Finset.mem_filter.mp hB₁).2.2,
            ← Finset.insert_erase (Finset.mem_filter.mp hB₂).2.2, heq]
      have h𝒮_sub : 𝒮 ⊆ U_base.powersetCard 3 := by
        intro S hS
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨_, hiA, hjA⟩ := Finset.mem_filter.mp hA
        refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hiA, A.property]⟩
        intro x hx
        obtain ⟨hxi, hxA⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxi, fun e => hjA (e ▸ hxA)⟩
      have h𝒯_sub : 𝒯 ⊆ U_base.powersetCard 3 := by
        intro T hT
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨_, hiB, hjB⟩ := Finset.mem_filter.mp hB
        refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hjB, B.property]⟩
        intro x hx
        obtain ⟨hxj, hxB⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hiB (e ▸ hxB), hxj⟩
      have hdisj_ST : Disjoint 𝒮 𝒯 := by
        refine Finset.disjoint_left.mpr fun S hS hT => ?_
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨B, hB, heq⟩ := Finset.mem_image.mp hT
        obtain ⟨hAF, hiA, _⟩ := Finset.mem_filter.mp hA
        obtain ⟨hBF, hiB, hjB⟩ := Finset.mem_filter.mp hB
        have hswap_eq : swapVertex i j B = A := by
          apply Subtype.ext
          rw [swapVertex_eq_of_mem i j B hjB hiB, heq, Finset.insert_erase hiA]
        exact hmoved B hBF hiB hjB (hswap_eq ▸ hAF)
      have hcross_ST : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T := by
        intro S hS T hT hd
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨hAF, hiA, hjA⟩ := Finset.mem_filter.mp hA
        obtain ⟨hBF, hiB, hjB⟩ := Finset.mem_filter.mp hB
        have hdAB : Disjoint A.val B.val := by
          rw [← Finset.insert_erase hiA, ← Finset.insert_erase hjB]
          refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨hij, fun h => hiB h.2⟩
          · refine Finset.disjoint_insert_right.mpr ⟨fun h => hjA (Finset.mem_of_mem_erase h), hd⟩
        exact hiB ((hiF hAF hBF hdAB) ▸ hiA)
      have hbound := cross_disjoint_three_bound U_base (by omega) 𝒮 𝒯 h𝒮_sub h𝒯_sub
        (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hdisj_ST hcross_ST
      rw [hU_card, show k - 2 + 2 = k by omega, h𝒮_card, h𝒯_card] at hbound
      rw [hU_card] at hFij_le
      omega

private theorem shifted_mem_swap {k : ℕ} (F : ColorFamily k)
    (hsh : ∀ i j : Fin k, i < j → shiftFamily i j F = F)
    {A : Vertex k} (hA : A ∈ F) {i j : Fin k} (hij : i < j)
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    swapVertex i j A ∈ F := by
  by_contra hnot
  have hmem : shiftMember i j F A ∈ shiftFamily i j F := Finset.mem_image_of_mem _ hA
  rw [hsh i j hij] at hmem
  have hcond : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F := ⟨hj, hi, hnot⟩
  dsimp [shiftMember] at hmem
  simp only [hcond, and_self] at hmem
  exact hnot hmem

/-- In any completely shifted centerless 4-family on `k ≥ 6` points, every 4-subset
`{0, 1, 2, 3, 4} \ {r}` (`r < 5`) belongs to `F`. -/
private theorem five_core_four_sets_mem {k : ℕ} (hk6 : 6 ≤ k) (F : ColorFamily k)
    (hsh : ∀ i j : Fin k, i < j → shiftFamily i j F = F)
    (hn : ∀ x : Fin k, 1 ≤ (F.filter fun A => x ∉ A.val).card)
    (r : Fin k) (hr5 : r.val < 5) :
    let Cr := ((Finset.univ : Finset (Fin k)).filter fun z => z.val < 5).erase r
    ∃ E ∈ F, E.val = Cr := by
  classical
  intro Cr
  have hCr_card : Cr.card = 4 := by
    have h5_eq : ((Finset.univ : Finset (Fin k)).filter fun z => z.val < 5) =
        (Finset.univ : Finset (Fin 5)).map (Fin.castLEEmb (by omega : 5 ≤ k)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.castLE]
      exact ⟨fun hz => ⟨⟨z.val, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.isLt⟩
    have hr_mem : r ∈ ((Finset.univ : Finset (Fin k)).filter fun z => z.val < 5) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr5⟩
    rw [Finset.card_erase_of_mem hr_mem, h5_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have step_up : ∀ t ≤ 4, ∃ B ∈ F, r ∉ B.val ∧ t ≤ (B.val ∩ Cr).card := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨B, hBF⟩ := Finset.card_pos.mp (hn r)
      obtain ⟨hB, hrB⟩ := Finset.mem_filter.mp hBF
      exact ⟨B, hB, hrB, Nat.zero_le _⟩
    | succ t ih =>
      intro ht
      obtain ⟨B, hB, hrB, hcard⟩ := ih (by omega)
      by_cases hge : t + 1 ≤ (B.val ∩ Cr).card
      · exact ⟨B, hB, hrB, hge⟩
      · have hlt4 : (B.val ∩ Cr).card < 4 := by omega
        have hBsdiff : (B.val \ Cr).Nonempty := by
          apply Finset.card_pos.mp
          have he := Finset.card_sdiff_add_card_inter B.val Cr
          rw [B.property] at he; omega
        have hCrsdiff : (Cr \ B.val).Nonempty := by
          apply Finset.card_pos.mp
          have he := Finset.card_sdiff_add_card_inter Cr B.val
          rw [hCr_card, Finset.inter_comm] at he; omega
        obtain ⟨y, hy⟩ := hBsdiff
        obtain ⟨s, hs⟩ := hCrsdiff
        obtain ⟨hyB, hyCr⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨hsCr, hsB⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hsr, hs_filt⟩ := Finset.mem_erase.mp hsCr
        have hs5 : s.val < 5 := (Finset.mem_filter.mp hs_filt).2
        have hy5 : 5 ≤ y.val := by
          by_contra! hylt5
          have hyr : y ≠ r := fun e => hrB (e ▸ hyB)
          exact hyCr (Finset.mem_erase.mpr ⟨hyr, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hylt5⟩⟩)
        have hsy : s < y := Fin.lt_def.mpr (by omega)
        have hB' : swapVertex s y B ∈ F := shifted_mem_swap F hsh hB hsy hyB hsB
        refine ⟨swapVertex s y B, hB', ?_, ?_⟩
        · rw [swapVertex_eq_of_mem s y B hyB hsB]
          simp only [Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨hsr.symm, fun h => hrB h.2⟩
        · rw [swapVertex_eq_of_mem s y B hyB hsB]
          have hsub : insert s (B.val ∩ Cr) ⊆ insert s (B.val.erase y) ∩ Cr := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hzs | hz'
            · rw [hzs]; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self s _, hsCr⟩
            · obtain ⟨hzB, hzCr⟩ := Finset.mem_inter.mp hz'
              have hzy : z ≠ y := fun e => hyCr (e ▸ hzCr)
              exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hzB⟩), hzCr⟩
          have hs_not : s ∉ B.val ∩ Cr := fun h => hsB (Finset.mem_inter.mp h).1
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hs_not] at hle
          omega
  obtain ⟨E, hEF, _, h4⟩ := step_up 4 le_rfl
  have heq : E.val ∩ Cr = E.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [E.property]; exact h4)
  have heq2 : E.val ∩ Cr = Cr :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCr_card]; exact h4)
  exact ⟨E, hEF, heq.symm.trans heq2⟩

private theorem castSucc_mk_lt {m : ℕ} (y : Fin (m + 1)) (hlt : y.val < m) :
    (⟨y.val, hlt⟩ : Fin m).castSucc = y :=
  Fin.ext rfl

private theorem castLE_mk_lt {m n : ℕ} (h : n ≤ m) (z : Fin m) (hlt : z.val < n) :
    Fin.castLE h ⟨z.val, hlt⟩ = z :=
  Fin.ext rfl

/-- Completely shifted inductive step (`k = m + 1 ≥ 12`): assuming HM holds on `m = k - 1`,
every completely shifted centerless intersecting 4-family on `Fin (m + 1)` has `card ≤ hm (m + 1)`. -/
private theorem hm_of_completely_shifted {m : ℕ} (hm11 : 11 ≤ m)
    (ih_m : ∀ F₀ : ColorFamily m, IsIntersecting F₀ →
      (∀ x : Fin m, 1 ≤ (F₀.filter fun A => x ∉ A.val).card) → F₀.card ≤ hm m)
    (F : ColorFamily (m + 1)) (hiF : IsIntersecting F)
    (hn : ∀ x : Fin (m + 1), 1 ≤ (F.filter fun A => x ∉ A.val).card)
    (hsh : ∀ i j : Fin (m + 1), i < j → shiftFamily i j F = F) :
    F.card ≤ hm (m + 1) := by
  classical
  let last : Fin (m + 1) := Fin.last m
  have hcast_ne_last : ∀ z : Fin m, z.castSucc ≠ last :=
    fun z => (Fin.castSucc_lt_last z).ne
  let F_out := F.filter fun A => last ∉ A.val
  let F_in := F.filter fun A => last ∈ A.val
  have hF_part : F_in.card + F_out.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => last ∈ A.val)
  -- 1. Project F_out to ColorFamily m
  let lift0 : Vertex m ↪ Vertex (m + 1) := liftVertex (Fin.castSuccEmb)
  let F₀ : ColorFamily m := Finset.univ.filter fun A => lift0 A ∈ F
  have hF₀_map : F₀.map lift0 = F_out := by
    ext B
    simp only [F₀, F_out, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hAF, rfl⟩
      refine ⟨hAF, ?_⟩
      change last ∉ A.val.map Fin.castSuccEmb
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
      exact hcast_ne_last x hx
    · rintro ⟨hBF, hlast⟩
      let X : Finset (Fin m) := Finset.univ.filter fun x => x.castSucc ∈ B.val
      have hXmap : X.map Fin.castSuccEmb = B.val := by
        ext y
        simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hne : y ≠ last := fun e => hlast (e ▸ hy)
          have hlt : y.val < m := by have := y.isLt; have : last.val = m := rfl; omega
          exact ⟨⟨y.val, hlt⟩, (castSucc_mk_lt y hlt).symm ▸ hy, castSucc_mk_lt y hlt⟩
      let A : Vertex m := ⟨X, by rw [← Finset.card_map Fin.castSuccEmb, hXmap, B.property]⟩
      have hl : lift0 A = B := Subtype.ext hXmap
      exact ⟨A, hl.symm ▸ hBF, hl⟩
  have hF₀_card : F₀.card = F_out.card := by
    rw [← hF₀_map, Finset.card_map]
  have hF₀_int : IsIntersecting F₀ := by
    intro A₁ A₂ h1 h2 hd
    have hd' : KneserAdj (lift0 A₁) (lift0 A₂) := (Finset.disjoint_map Fin.castSuccEmb).mpr hd
    exact lift0.injective (hiF (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hd')
  have hF₀_no_center : ∀ x : Fin m, 1 ≤ (F₀.filter fun A => x ∉ A.val).card := by
    intro x
    obtain ⟨B, hBF⟩ := Finset.card_pos.mp (hn x.castSucc)
    obtain ⟨hB, hxB⟩ := Finset.mem_filter.mp hBF
    suffices hex : ∃ C ∈ F_out, x.castSucc ∉ C.val by
      obtain ⟨C, hC_out, hxC⟩ := hex
      rw [← hF₀_map] at hC_out
      obtain ⟨A, hAF₀, rfl⟩ := Finset.mem_map.mp hC_out
      refine Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF₀, fun hxA => hxC ?_⟩⟩
      exact Finset.mem_map_of_mem Fin.castSuccEmb hxA
    by_cases hlastB : last ∉ B.val
    · exact ⟨B, Finset.mem_filter.mpr ⟨hB, hlastB⟩, hxB⟩
    · push Not at hlastB
      let Avoid := insert x.castSucc B.val
      have hAv_lt : Avoid.card < (Finset.univ : Finset (Fin (m + 1))).card := by
        rw [Finset.card_insert_of_notMem hxB, B.property, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hAv_lt
      simp only [Avoid, Finset.mem_insert, not_or] at hu_not
      obtain ⟨hux, huB⟩ := hu_not
      have hulast : u ≠ last := fun e => huB (e ▸ hlastB)
      have hult : u < last := Fin.lt_def.mpr (by have := u.isLt; have : last.val = m := rfl; omega)
      have hC := shifted_mem_swap F hsh hB hult hlastB huB
      refine ⟨swapVertex u last B, Finset.mem_filter.mpr ⟨hC, ?_⟩, ?_⟩
      · rw [swapVertex_eq_of_mem u last B hlastB huB]
        simp [hulast.symm]
      · rw [swapVertex_eq_of_mem u last B hlastB huB]
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨Ne.symm hux, fun h => hxB h.2⟩
  have hF₀_le : F_out.card ≤ hm m := by
    rw [← hF₀_card]; exact ih_m F₀ hF₀_int hF₀_no_center
  -- 2. Bound F_in via its 3-uniform link 𝒢 on Fin m
  let pull3 : Finset (Fin (m + 1)) → Finset (Fin m) :=
    fun X => Finset.univ.filter fun x => x.castSucc ∈ X
  have pull3_map : ∀ X : Finset (Fin (m + 1)),
      (pull3 X).map Fin.castSuccEmb = X.erase last := by
    intro X
    ext y
    simp only [pull3, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hcast_ne_last x, hx⟩
    · rintro ⟨hne, hy⟩
      have hlt : y.val < m := by have := y.isLt; have : last.val = m := rfl; omega
      exact ⟨⟨y.val, hlt⟩, (castSucc_mk_lt y hlt).symm ▸ hy, castSucc_mk_lt y hlt⟩
  have pull3_card : ∀ {X : Finset (Fin (m + 1))}, last ∈ X → X.card = 4 → (pull3 X).card = 3 := by
    intro X hlast hX4
    rw [← Finset.card_map Fin.castSuccEmb, pull3_map X, Finset.card_erase_of_mem hlast, hX4]
  let 𝒢 : Finset (Finset (Fin m)) := F_in.image fun A => pull3 A.val
  have h𝒢_card : 𝒢.card = F_in.card := by
    refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ heq => ?_
    apply Subtype.ext
    rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2,
        ← pull3_map A₁.val, ← pull3_map A₂.val, heq]
  have h𝒢_sized : ∀ T ∈ 𝒢, T.card = 3 := by
    intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    exact pull3_card (Finset.mem_filter.mp hA).2 A.property
  have h𝒢_mem_iff : ∀ T : Finset (Fin m), T.card = 3 →
      (T ∈ 𝒢 ↔ ∃ A ∈ F, A.val = insert last (T.map Fin.castSuccEmb)) := by
    intro T _
    constructor
    · intro hT
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hAF, hlastA⟩ := Finset.mem_filter.mp hA
      exact ⟨A, hAF, by rw [pull3_map A.val, Finset.insert_erase hlastA]⟩
    · rintro ⟨A, hAF, hAval⟩
      refine Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hAval ▸ Finset.mem_insert_self _ _⟩, ?_⟩
      ext x
      simp [pull3, hAval, hcast_ne_last x]
  have h𝒢_int : ∀ T₁ ∈ 𝒢, ∀ T₂ ∈ 𝒢, ¬ Disjoint T₁ T₂ := by
    intro T₁ hT₁ T₂ hT₂ hd
    have h13 := h𝒢_sized T₁ hT₁
    have h23 := h𝒢_sized T₂ hT₂
    obtain ⟨A₁, hA₁F, hA₁val⟩ := (h𝒢_mem_iff T₁ h13).mp hT₁
    obtain ⟨A₂, hA₂F, hA₂val⟩ := (h𝒢_mem_iff T₂ h23).mp hT₂
    have hlt_u : (T₁ ∪ T₂).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_union_of_disjoint hd, h13, h23, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_u
    obtain ⟨huT₁, huT₂⟩ := Finset.notMem_union.mp hu_not
    have huA₁ : u.castSucc ∉ A₁.val := by
      rw [hA₁val]
      simp [huT₁, hcast_ne_last u]
    have hlastA₁ : last ∈ A₁.val := hA₁val ▸ Finset.mem_insert_self _ _
    have hswap := shifted_mem_swap F hsh hA₁F (Fin.castSucc_lt_last u) hlastA₁ huA₁
    have hd_A : Disjoint (swapVertex u.castSucc last A₁).val A₂.val := by
      rw [swapVertex_eq_of_mem u.castSucc last A₁ hlastA₁ huA₁, hA₁val,
          Finset.erase_insert (fun hm => by
            obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm
            exact hcast_ne_last z hz),
          hA₂val]
      refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
      · simp [huT₂, hcast_ne_last u]
      · refine Finset.disjoint_insert_right.mpr ⟨fun hm => by
          obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm
          exact hcast_ne_last z hz,
          (Finset.disjoint_map Fin.castSuccEmb).mpr hd⟩
    have heq := hiF hswap hA₂F hd_A
    exact vertex_not_disjoint_self A₂ (heq ▸ hd_A)
  have h𝒢_shift : ∀ (i j : Fin m), i < j → ∀ T ∈ 𝒢, j ∈ T → i ∉ T →
      insert i (T.erase j) ∈ 𝒢 := by
    intro i j hij T hT hjT hiT
    have hT3 := h𝒢_sized T hT
    obtain ⟨A, hAF, hAval⟩ := (h𝒢_mem_iff T hT3).mp hT
    have hjA : j.castSucc ∈ A.val := by rw [hAval]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hjT)
    have hiA : i.castSucc ∉ A.val := by rw [hAval]; simp [hiT, hcast_ne_last i]
    have hlt' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
    have hA' := shifted_mem_swap F hsh hAF hlt' hjA hiA
    have hT'3 : (insert i (T.erase j)).card = 3 := by
      rw [Finset.card_insert_of_notMem (fun h => hiT (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hjT, hT3]
    refine (h𝒢_mem_iff _ hT'3).mpr ⟨swapVertex i.castSucc j.castSucc A, hA', ?_⟩
    rw [swapVertex_eq_of_mem i.castSucc j.castSucc A hjA hiA, hAval]
    ext y
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro (rfl | ⟨hyj, rfl | ⟨z, hzT, rfl⟩⟩)
      · exact Or.inr ⟨i, Or.inl rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, Or.inr ⟨fun e => hyj (e ▸ rfl), hzT⟩, rfl⟩
    · rintro (rfl | ⟨z, rfl | ⟨hzj, hzT⟩, rfl⟩)
      · exact Or.inr ⟨(Fin.castSucc_lt_last j).ne.symm, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h => hzj (Fin.castSucc_inj.mp h), Or.inr ⟨z, hzT, rfl⟩⟩
  -- Every T ∈ 𝒢 meets Core5 = {z : Fin m | z.val < 5} in ≥ 2 points
  let Core5 : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun z => z.val < 5
  have hCore5_card : Core5.card = 5 := by
    have heq : Core5 = (Finset.univ : Finset (Fin 5)).map (Fin.castLEEmb (by omega : 5 ≤ m)) := by
      ext z
      simp only [Core5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.castLE]
      exact ⟨fun hz => ⟨⟨z.val, hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h𝒢_core2 : ∀ T ∈ 𝒢, 2 ≤ (T ∩ Core5).card := by
    intro T hT
    by_contra! hlt2
    have hT3 := h𝒢_sized T hT
    obtain ⟨A, hAF, hAval⟩ := (h𝒢_mem_iff T hT3).mp hT
    have hex_r : ∃ r : Fin m, r ∈ Core5 ∧ Disjoint T (Core5.erase r) := by
      rcases (show (T ∩ Core5).card = 0 ∨ (T ∩ Core5).card = 1 by omega) with h0 | h1
      · refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 5 by decide⟩, ?_⟩
        have hd : Disjoint T Core5 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
        exact hd.mono_right (Finset.erase_subset _ _)
      · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
        have hr_in : r ∈ T ∩ Core5 := hr_eq ▸ Finset.mem_singleton_self r
        refine ⟨r, (Finset.mem_inter.mp hr_in).2, Finset.disjoint_left.mpr fun z hzT hzCr => ?_⟩
        obtain ⟨hzne, hzC⟩ := Finset.mem_erase.mp hzCr
        have hzin : z ∈ T ∩ Core5 := Finset.mem_inter.mpr ⟨hzT, hzC⟩
        rw [hr_eq] at hzin
        exact hzne (Finset.mem_singleton.mp hzin)
    obtain ⟨r, hrC, hd_r⟩ := hex_r
    have hr5 : r.castSucc.val < 5 := (Finset.mem_filter.mp hrC).2
    obtain ⟨E, hEF, hEval⟩ := five_core_four_sets_mem (by omega) F hsh hn r.castSucc hr5
    have hd_AE : Disjoint A.val E.val := by
      rw [hAval, hEval]
      refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _; change ¬ (m < 5); omega
      · refine Finset.disjoint_left.mpr fun y hyT hyE => ?_
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hyT
        obtain ⟨hxr, hxfilt⟩ := Finset.mem_erase.mp hyE
        have hx5 : x.val < 5 := (Finset.mem_filter.mp hxfilt).2
        have hxr' : x ≠ r := fun e => hxr (e ▸ rfl)
        exact Finset.disjoint_left.mp hd_r hxT
          (Finset.mem_erase.mpr ⟨hxr', Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx5⟩⟩)
    exact vertex_not_disjoint_self A ((hiF hAF hEF hd_AE) ▸ hd_AE)
  -- Bound 𝒢.card ≤ 4*(m + 1) - 18 = 4*m - 14 using p5 = 5, p6 = 6
  let p5 : Fin m := ⟨5, by omega⟩
  let p6 : Fin m := ⟨6, by omega⟩
  have hp5_not : p5 ∉ Core5 := by simp [Core5, p5]
  have hp6_not : p6 ∉ Core5 := by simp [Core5, p6]
  have hp56 : p5 < p6 := Fin.lt_def.mpr (show (5 : ℕ) < 6 by decide)
  let Pairs5 := Core5.powersetCard 2
  have hPairs5_card : Pairs5.card = 10 := by
    rw [Finset.card_powersetCard, hCore5_card]; decide
  let ℰ₁ := Pairs5.filter fun P => insert p5 P ∈ 𝒢
  let ℰ₂ := Pairs5.filter fun P => insert p6 P ∈ 𝒢
  have hℰ₂_sub : ℰ₂ ⊆ ℰ₁ := by
    intro P hP
    obtain ⟨hPP, hp6_in⟩ := Finset.mem_filter.mp hP
    have hPC : P ⊆ Core5 := (Finset.mem_powersetCard.mp hPP).1
    have hp5P : p5 ∉ insert p6 P := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hp56.ne, fun h => hp5_not (hPC h)⟩
    have hsh5 := h𝒢_shift p5 p6 hp56 (insert p6 P) hp6_in (Finset.mem_insert_self _ _) hp5P
    rw [Finset.erase_insert (fun h => hp6_not (hPC h))] at hsh5
    exact Finset.mem_filter.mpr ⟨hPP, hsh5⟩
  have hba : ℰ₂.card ≤ ℰ₁.card := Finset.card_le_card hℰ₂_sub
  have ha10 : ℰ₁.card ≤ 10 := (Finset.card_filter_le _ _).trans hPairs5_card.le
  -- Bound ℰ₂.card ≤ 4 via Finset.erdos_ko_rado on Fin 5
  have hb4 : ℰ₂.card ≤ 4 := by
    have hℰ₂_int : ∀ P₁ ∈ ℰ₂, ∀ P₂ ∈ ℰ₂, ¬ Disjoint P₁ P₂ := by
      intro P₁ h1 P₂ h2 hdP
      have h1_6 : insert p6 P₁ ∈ 𝒢 := (Finset.mem_filter.mp h1).2
      have h2_5 : insert p5 P₂ ∈ 𝒢 := (Finset.mem_filter.mp (hℰ₂_sub h2)).2
      have hP1C : P₁ ⊆ Core5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
      have hP2C : P₂ ⊆ Core5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1
      apply h𝒢_int _ h1_6 _ h2_5
      refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hp56.ne.symm, fun h => hp6_not (hP2C h)⟩
      · exact Finset.disjoint_insert_right.mpr ⟨fun h => hp5_not (hP1C h), hdP⟩
    let pull5 : Finset (Fin m) → Finset (Fin 5) :=
      fun P => Finset.univ.filter fun i => (Fin.castLE (by omega : 5 ≤ m) i) ∈ P
    have pull5_map : ∀ {P : Finset (Fin m)}, P ⊆ Core5 →
        (pull5 P).map (Fin.castLEEmb (by omega : 5 ≤ m)) = P := by
      intro P hPC
      ext z
      simp only [pull5, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castLEEmb_apply]
      refine ⟨fun ⟨i, hi, hiz⟩ => hiz ▸ hi, fun hz => ?_⟩
      have hz5 : z.val < 5 := (Finset.mem_filter.mp (hPC hz)).2
      have hcast := castLE_mk_lt (by omega : 5 ≤ m) z hz5
      exact ⟨⟨z.val, hz5⟩, hcast.symm ▸ hz, hcast⟩
    let 𝒜₅ : Finset (Finset (Fin 5)) := ℰ₂.image pull5
    have h𝒜₅_card : 𝒜₅.card = ℰ₂.card := by
      refine Finset.card_image_of_injOn fun P₁ h1 P₂ h2 heq => ?_
      have hc1 : P₁ ⊆ Core5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
      have hc2 : P₂ ⊆ Core5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1
      rw [← pull5_map hc1, ← pull5_map hc2, heq]
    have h𝒜₅_sz : (𝒜₅ : Set (Finset (Fin 5))).Sized 2 := by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨hPC, hP2⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1
      rw [← Finset.card_map (Fin.castLEEmb (by omega : 5 ≤ m)), pull5_map hPC, hP2]
    have h𝒜₅_int : (𝒜₅ : Set (Finset (Fin 5))).Intersecting := by
      intro Q₁ h1 Q₂ h2 hdQ
      obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp h2
      have hc1 : P₁ ⊆ Core5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP₁).1).1
      have hc2 : P₂ ⊆ Core5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP₂).1).1
      apply hℰ₂_int P₁ hP₁ P₂ hP₂
      rw [← pull5_map hc1, ← pull5_map hc2]
      exact (Finset.disjoint_map _).mpr hdQ
    have hekr := Finset.erdos_ko_rado h𝒜₅_int h𝒜₅_sz (by decide : 2 ≤ 5 / 2)
    rw [h𝒜₅_card] at hekr
    exact hekr.trans (by decide)
  -- Split 𝒢 into 𝒢₃ (inside Core5) and 𝒢₂ (2 pts in Core5, 1 pt outside)
  let 𝒢₃ := 𝒢.filter fun T => T ⊆ Core5
  let 𝒢₂ := 𝒢.filter fun T => ¬ T ⊆ Core5
  have h𝒢_part : 𝒢₃.card + 𝒢₂.card = 𝒢.card :=
    Finset.card_filter_add_card_filter_not (s := 𝒢) (fun T => T ⊆ Core5)
  have h𝒢₃_le : 𝒢₃.card + ℰ₁.card ≤ 10 := by
    let compMap : Finset (Fin m) → Finset (Fin m) := fun T => Core5 \ T
    have hdisj_img : Disjoint (𝒢₃.image compMap) ℰ₁ := by
      refine Finset.disjoint_left.mpr fun P hP_img hP_E1 => ?_
      obtain ⟨T, hT3, rfl⟩ := Finset.mem_image.mp hP_img
      obtain ⟨hT𝒢, hTC⟩ := Finset.mem_filter.mp hT3
      have hp5_in : insert p5 (Core5 \ T) ∈ 𝒢 := (Finset.mem_filter.mp hP_E1).2
      apply h𝒢_int T hT𝒢 _ hp5_in
      refine Finset.disjoint_insert_right.mpr ⟨fun h => hp5_not (hTC h), ?_⟩
      exact Finset.disjoint_sdiff
    have hsub_P5 : 𝒢₃.image compMap ∪ ℰ₁ ⊆ Pairs5 := by
      refine Finset.union_subset ?_ (Finset.filter_subset _ _)
      intro P hP
      obtain ⟨T, hT3, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hT𝒢, hTC⟩ := Finset.mem_filter.mp hT3
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hTC, hCore5_card, h𝒢_sized T hT𝒢]
    have hinj : (𝒢₃.image compMap).card = 𝒢₃.card := by
      refine Finset.card_image_of_injOn fun T₁ h1 T₂ h2 heq => ?_
      dsimp [compMap] at heq
      have hc1 : T₁ ⊆ Core5 := (Finset.mem_filter.mp h1).2
      have hc2 : T₂ ⊆ Core5 := (Finset.mem_filter.mp h2).2
      rw [← Finset.sdiff_sdiff_eq_self hc1, ← Finset.sdiff_sdiff_eq_self hc2, heq]
    have hle := Finset.card_le_card hsub_P5
    rw [Finset.card_union_of_disjoint hdisj_img, hinj, hPairs5_card] at hle
    exact hle
  have h𝒢₂_le : 𝒢₂.card ≤ (ℰ₁.card - ℰ₂.card) + ℰ₂.card * (m - 5) := by
    let Out5 := (Finset.univ : Finset (Fin m)) \ Core5
    have hOut5_card : Out5.card = m - 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hCore5_card]
    let ValidPairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
      ((ℰ₁ \ ℰ₂) ×ˢ ({({p5} : Finset (Fin m))} : Finset (Finset (Fin m)))) ∪
      (ℰ₂ ×ˢ Out5.powersetCard 1)
    have hVP_le : ValidPairs.card ≤ (ℰ₁.card - ℰ₂.card) + ℰ₂.card * (m - 5) := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_sdiff_of_subset hℰ₂_sub,
          Finset.card_singleton, Nat.mul_one, Finset.card_powersetCard, hOut5_card,
          Nat.choose_one_right]
    refine (Finset.card_le_card_of_injOn (fun T => (T ∩ Core5, T \ Core5)) ?_ ?_).trans hVP_le
    · intro T hT
      obtain ⟨hT𝒢, hTnot⟩ := Finset.mem_filter.mp hT
      have hT3 := h𝒢_sized T hT𝒢
      have hge2 := h𝒢_core2 T hT𝒢
      have hlt3 : (T ∩ Core5).card < 3 := by
        rw [← hT3]
        exact Finset.card_lt_card ⟨Finset.inter_subset_left,
          fun hs => hTnot (hs.trans Finset.inter_subset_right)⟩
      have hP2 : (T ∩ Core5).card = 2 := by omega
      have hPP : T ∩ Core5 ∈ Pairs5 :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hP2⟩
      have hdiff1 : (T \ Core5).card = 1 := by
        have he := Finset.card_sdiff_add_card_inter T Core5; omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hu_in : u ∈ T \ Core5 := hu_eq ▸ Finset.mem_singleton_self u
      obtain ⟨huT, huC⟩ := Finset.mem_sdiff.mp hu_in
      have hu5 : 5 ≤ u.val := by
        by_contra! hlt5
        exact huC (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt5⟩)
      have hT_eq : T = insert u (T ∩ Core5) := by
        have hpart := (Finset.sdiff_union_inter T Core5).symm
        rw [hu_eq, Finset.singleton_union] at hpart
        exact hpart
      have her : T.erase u = T ∩ Core5 := by
        have hnot_in : u ∉ T ∩ Core5 := fun h => huC (Finset.mem_inter.mp h).2
        exact (congrArg (fun X => X.erase u) hT_eq).trans (Finset.erase_insert hnot_in)
      by_cases hP_E2 : T ∩ Core5 ∈ ℰ₂
      · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hP_E2, ?_⟩)
        refine Finset.mem_powersetCard.mpr ⟨?_, hdiff1⟩
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
      · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hP_E2⟩, ?_⟩)
        · refine Finset.mem_filter.mpr ⟨hPP, ?_⟩
          by_cases hup5 : u = p5
          · rw [← hup5, ← hT_eq]; exact hT𝒢
          · have hp5_lt_u : p5 < u := Fin.lt_def.mpr (by
              have hne_val : u.val ≠ 5 := fun e => hup5 (Fin.ext e)
              change 5 < u.val; omega)
            have hp5_not_T : p5 ∉ T := fun h => hp5_not (by
              have : p5 ∈ T \ Core5 := Finset.mem_sdiff.mpr ⟨h, hp5_not⟩
              rw [hu_eq] at this
              exact (hup5 (Finset.mem_singleton.mp this).symm).elim)
            have hsh5 := h𝒢_shift p5 u hp5_lt_u T hT𝒢 huT hp5_not_T
            rw [her] at hsh5
            exact hsh5
        · simp only [Finset.mem_singleton]
          by_cases hup5 : u = p5
          · rw [hu_eq, hup5]
          · exfalso
            have huv_ne5 : u.val ≠ 5 := fun e => hup5 (Fin.ext e)
            by_cases hup6 : u = p6
            · apply hP_E2
              refine Finset.mem_filter.mpr ⟨hPP, ?_⟩
              rw [← hup6, ← hT_eq]; exact hT𝒢
            · have huv_ne6 : u.val ≠ 6 := fun e => hup6 (Fin.ext e)
              have hp6_lt_u : p6 < u := Fin.lt_def.mpr (by change 6 < u.val; omega)
              have hp6_not_T : p6 ∉ T := fun h => by
                have : p6 ∈ T \ Core5 := Finset.mem_sdiff.mpr ⟨h, hp6_not⟩
                rw [hu_eq] at this
                exact hup6 (Finset.mem_singleton.mp this).symm
              have hsh6 := h𝒢_shift p6 u hp6_lt_u T hT𝒢 huT hp6_not_T
              rw [her] at hsh6
              exact hP_E2 (Finset.mem_filter.mpr ⟨hPP, hsh6⟩)
    · intro T₁ _ T₂ _ heq
      have h1 : T₁ ∩ Core5 = T₂ ∩ Core5 := congrArg Prod.fst heq
      have h2 : T₁ \ Core5 = T₂ \ Core5 := congrArg Prod.snd heq
      rw [← Finset.sdiff_union_inter T₁ Core5, ← Finset.sdiff_union_inter T₂ Core5, h1, h2]
  have h𝒢_bound : F_in.card ≤ 4 * m - 14 := by
    rw [← h𝒢_card]
    have hlin : (10 - ℰ₁.card) + ((ℰ₁.card - ℰ₂.card) + ℰ₂.card * (m - 5)) ≤ 4 * m - 14 := by
      have hmul : ℰ₂.card * (m - 6) ≤ 4 * (m - 6) := Nat.mul_le_mul_right (m - 6) hb4
      have hexp : ℰ₂.card * (m - 5) = ℰ₂.card * (m - 6) + ℰ₂.card := by
        rw [show m - 5 = (m - 6) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    omega
  -- Combine hm m + (4*m - 14) = hm (m + 1)
  have hhm_step : hm m + (4 * m - 14) = hm (m + 1) := by
    have hp1 : m.choose 3 = (m - 1).choose 2 + (m - 1).choose 3 := by
      simpa [show (m - 1) + 1 = m by omega] using Nat.choose_succ_succ (m - 1) 2
    have hp2 : (m - 4).choose 3 = (m - 5).choose 2 + (m - 5).choose 3 := by
      simpa [show (m - 5) + 1 = m - 4 by omega] using Nat.choose_succ_succ (m - 5) 2
    have hdiff2 : (m - 1).choose 2 - (m - 5).choose 2 = 4 * m - 14 := by
      have hc1 : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
        have hd := (Nat.descFactorial_eq_factorial_mul_choose (m - 1) 2).symm
        simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at hd
        rw [show m - 1 - 1 = m - 2 by omega] at hd
        exact hd.trans (by ring)
      have hc2 : 2 * (m - 5).choose 2 = (m - 5) * (m - 6) := by
        have hd := (Nat.descFactorial_eq_factorial_mul_choose (m - 5) 2).symm
        simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at hd
        rw [show m - 5 - 1 = m - 6 by omega] at hd
        exact hd.trans (by ring)
      have hle2 : (m - 5).choose 2 ≤ (m - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm11
      rw [show 11 + d - 1 = 10 + d by omega] at hc1 hle2 ⊢
      rw [show 11 + d - 2 = 9 + d by omega] at hc1
      rw [show 11 + d - 5 = 6 + d by omega] at hc2 hle2 ⊢
      rw [show 11 + d - 6 = 5 + d by omega] at hc2
      have hsub_id : (6 + d) * (5 + d) + 2 * (4 * (11 + d) - 14) = (10 + d) * (9 + d) := by
        rw [show 4 * (11 + d) - 14 = 30 + 4 * d by omega]
        ring
      omega
    have hsub_m : (m - 5).choose 3 ≤ (m - 1).choose 3 := Nat.choose_le_choose 3 (by omega)
    have hsub_m1 : (m - 4).choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 (by omega)
    have hle2 : (m - 5).choose 2 ≤ (m - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    unfold hm K4.Sieve.star
    rw [show m + 1 - 1 = m by omega, show m + 1 - 5 = m - 4 by omega]
    omega
  omega

/-- For fixed `k ≥ 12` (given HM on `k - 1`), strong induction on `familyWeight F` proves HM on `k`. -/
private theorem hm_step_by_weight {m : ℕ} (hm11 : 11 ≤ m)
    (ih_m : ∀ F₀ : ColorFamily m, IsIntersecting F₀ →
      (∀ x : Fin m, 1 ≤ (F₀.filter fun A => x ∉ A.val).card) → F₀.card ≤ hm m) :
    ∀ (W : ℕ) (F : ColorFamily (m + 1)), familyWeight F ≤ W →
      IsIntersecting F →
      (∀ x : Fin (m + 1), 1 ≤ (F.filter fun A => x ∉ A.val).card) →
      F.card ≤ hm (m + 1) := by
  classical
  intro W
  induction W with
  | zero =>
    intro F hW0 hiF hn
    by_cases hsh : ∀ i j : Fin (m + 1), i < j → shiftFamily i j F = F
    · exact hm_of_completely_shifted hm11 ih_m F hiF hn hsh
    · push Not at hsh
      obtain ⟨i, j, hij, hne⟩ := hsh
      have hlt := shiftFamily_weight_lt i j hij F hne
      omega
  | succ W ihW =>
    intro F hW hiF hn
    by_cases hbad_ctr : ∃ i j : Fin (m + 1), i < j ∧
        ((shiftFamily i j F).filter fun A => i ∉ A.val).card = 0
    · obtain ⟨i, j, hij, hzero⟩ := hbad_ctr
      have hcenter : ∀ A' ∈ shiftFamily i j F, i ∈ A'.val := by
        intro A' hA'
        by_contra hni
        have hpos : 0 < ((shiftFamily i j F).filter fun A => i ∉ A.val).card :=
          Finset.card_pos.mpr ⟨A', Finset.mem_filter.mpr ⟨hA', hni⟩⟩
        omega
      exact hm_of_shift_creates_center (by omega) F hiF hn i j (ne_of_lt hij) hcenter
    · by_cases hsh : ∀ i j : Fin (m + 1), i < j → shiftFamily i j F = F
      · exact hm_of_completely_shifted hm11 ih_m F hiF hn hsh
      · push Not at hbad_ctr hsh
        obtain ⟨i, j, hij, hne⟩ := hsh
        have hlt := shiftFamily_weight_lt i j hij F hne
        have hn' : ∀ x : Fin (m + 1), 1 ≤ ((shiftFamily i j F).filter fun A => x ∉ A.val).card := by
          intro x
          by_cases hxi : x = i
          · subst hxi
            have hnz := hbad_ctr x j hij
            omega
          · exact shiftFamily_outside_other i j x hxi F (hn x)
        rw [← shiftFamily_card i j (ne_of_lt hij) F]
        exact ihW (shiftFamily i j F) (by omega)
          (shiftFamily_isIntersecting i j (ne_of_lt hij) F hiF) hn'

/-- Unconditional four-uniform Hilton–Milner inequality for every `k ≥ 10`. -/
theorem hm_ge_ten {k : ℕ} (hk : 10 ≤ k) (F : ColorFamily k) (hi : IsIntersecting F)
    (hn : ∀ x : Fin k, 1 ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card ≤ hm k := by
  have main : ∀ d : ℕ, ∀ (F : ColorFamily (10 + d)), IsIntersecting F →
      (∀ x : Fin (10 + d), 1 ≤ (F.filter fun A => x ∉ A.val).card) →
      F.card ≤ hm (10 + d) := by
    intro d
    induction d with
    | zero => exact fun F hi hn => K4.Eleven.hm_ten F hi hn
    | succ d ih =>
      rcases d with _ | d'
      · exact fun F hi hn => K4.Eleven.hm_eleven F hi hn
      · exact fun F hi hn =>
          hm_step_by_weight (m := 10 + (d' + 1)) (by omega) ih (familyWeight F) F le_rfl hi hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact main d F hi hn

/-- Unconditional resolution of `K4.Stahl.FiniteHM` (`10 ≤ k ≤ 182`). -/
theorem finite_hm_unconditional : K4.Stahl.FiniteHM :=
  fun hk _ F hi hn => hm_ge_ten hk F hi hn

end K4.Single

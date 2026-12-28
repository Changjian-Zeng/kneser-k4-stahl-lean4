import K4.Eleven.ShadowTables
import K4.Weighted.Benchmark

namespace K4.Eleven

/-- Universal cross-intersection complement-shadow bound on an `m`-element subset `S`.
If every member of `F₁` (`C₁` plus `u` points in `S`) hits every member of `F₂`
(`C₂` plus `v` points in `S`), with `C₁, C₂, S` pairwise disjoint and `u + v ≤ m`,
then `F₂` induces a family `𝒜` of `(m - v)`-subsets of `Fin m` of size `F₂.card`
such that `F₁.card + (∂^[(m - v) - u] 𝒜).card ≤ m.choose u`. -/
theorem family_cross_shadow {n m : ℕ} (u v : ℕ)
    (F₁ F₂ : ColorFamily n) (C₁ C₂ S : Finset (Fin n))
    (hS : S.card = m) (huv : u + v ≤ m)
    (hu1 : C₁.card + u = 4) (hv2 : C₂.card + v = 4)
    (hd1 : Disjoint C₁ S) (hd2 : Disjoint C₂ S) (hd12 : Disjoint C₁ C₂)
    (hc1 : ∀ A ∈ F₁, C₁ ⊆ A.val ∧ A.val \ C₁ ⊆ S)
    (hc2 : ∀ B ∈ F₂, C₂ ⊆ B.val ∧ B.val \ C₂ ⊆ S)
    (hhit : ∀ A ∈ F₁, ∀ B ∈ F₂, ¬ Disjoint A.val B.val) :
    ∃ 𝒜 : Finset (Finset (Fin m)),
      (𝒜 : Set (Finset (Fin m))).Sized (m - v) ∧
      𝒜.card = F₂.card ∧
      F₁.card + (Finset.shadow^[(m - v) - u] 𝒜).card ≤ m.choose u := by
  classical
  let e : ↥S ≃ Fin m := Finset.equivFinOfCardEq hS
  let φ : Fin m ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let pull : Finset (Fin n) → Finset (Fin m) :=
    fun X => Finset.univ.filter fun i => φ i ∈ X
  have pull_map : ∀ {X : Finset (Fin n)}, X ⊆ S → (pull X).map φ = X := by
    intro X hXS
    ext x
    simp only [pull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hxS : x ∈ S := hXS hx
      refine ⟨e ⟨x, hxS⟩, ?_, ?_⟩
      · change (e.symm (e ⟨x, hxS⟩)).val ∈ X
        rw [Equiv.symm_apply_apply]
        exact hx
      · change (e.symm (e ⟨x, hxS⟩)).val = x
        rw [Equiv.symm_apply_apply]
  have pull_card : ∀ {X : Finset (Fin n)}, X ⊆ S → (pull X).card = X.card := by
    intro X hXS
    calc
      (pull X).card = ((pull X).map φ).card := (Finset.card_map φ).symm
      _ = X.card := by rw [pull_map hXS]
  have pull_inj : ∀ {X Y : Finset (Fin n)}, X ⊆ S → Y ⊆ S → pull X = pull Y → X = Y := by
    intro X Y hX hY heq
    rw [← pull_map hX, ← pull_map hY, heq]
  have pull_disj : ∀ {X Y : Finset (Fin n)},
      X ⊆ S → Y ⊆ S → Disjoint (pull X) (pull Y) → Disjoint X Y := by
    intro X Y hX hY hd
    rw [← pull_map hX, ← pull_map hY]
    exact (Finset.disjoint_map φ).mpr hd
  let G' : Finset (Finset (Fin m)) := F₁.image fun A => pull (A.val \ C₁)
  let 𝒜 : Finset (Finset (Fin m)) := F₂.image fun B => (pull (B.val \ C₂))ᶜ
  have hG_card : G'.card = F₁.card := by
    apply Finset.card_image_of_injOn
    intro A₁ hA₁ A₂ hA₂ heq
    have hdiff := pull_inj (hc1 A₁ hA₁).2 (hc1 A₂ hA₂).2 heq
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset (hc1 A₁ hA₁).1,
        ← Finset.union_sdiff_of_subset (hc1 A₂ hA₂).1, hdiff]
  have h𝒜_card : 𝒜.card = F₂.card := by
    apply Finset.card_image_of_injOn
    intro B₁ hB₁ B₂ hB₂ heq
    have heq' : pull (B₁.val \ C₂) = pull (B₂.val \ C₂) := compl_inj_iff.mp heq
    have hdiff := pull_inj (hc2 B₁ hB₁).2 (hc2 B₂ hB₂).2 heq'
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset (hc2 B₁ hB₁).1,
        ← Finset.union_sdiff_of_subset (hc2 B₂ hB₂).1, hdiff]
  have h𝒜_sized : (𝒜 : Set (Finset (Fin m))).Sized (m - v) := by
    intro W hW
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
    rw [Finset.card_compl, Fintype.card_fin, pull_card (hc2 B hB).2,
      Finset.card_sdiff_of_subset (hc2 B hB).1, B.property]
    omega
  have hG_pow : G' ⊆ (Finset.univ : Finset (Fin m)).powersetCard u := by
    intro U hU
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [pull_card (hc1 A hA).2, Finset.card_sdiff_of_subset (hc1 A hA).1, A.property]
    omega
  have hsh_pow : (Finset.shadow^[(m - v) - u] 𝒜) ⊆
      (Finset.univ : Finset (Fin m)).powersetCard u := by
    intro U hU
    rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hU
    obtain ⟨W, hW, hUW, hdiff⟩ := hU
    have hWcard : W.card = m - v := h𝒜_sized hW
    have hUcard := Finset.card_sdiff_add_card_eq_card hUW
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    omega
  have hdisj : Disjoint G' (Finset.shadow^[(m - v) - u] 𝒜) := by
    refine Finset.disjoint_left.mpr fun U hUG hUS => ?_
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hUG
    rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hUS
    obtain ⟨W, hW, hUW, _⟩ := hUS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
    have hd_pull : Disjoint (pull (A.val \ C₁)) (pull (B.val \ C₂)) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_compl.mp (hUW hi1)) hi2
    have hd_diff : Disjoint (A.val \ C₁) (B.val \ C₂) :=
      pull_disj (hc1 A hA).2 (hc2 B hB).2 hd_pull
    apply hhit A hA B hB
    rw [← Finset.union_sdiff_of_subset (hc1 A hA).1,
        ← Finset.union_sdiff_of_subset (hc2 B hB).1]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hd12, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hd_diff⟩⟩
    · exact hd1.mono_right (hc2 B hB).2
    · exact (hd2.mono_right (hc1 A hA).2).symm
  refine ⟨𝒜, h𝒜_sized, h𝒜_card, ?_⟩
  rw [← hG_card, ← Finset.card_union_of_disjoint hdisj]
  have hsub : G' ∪ Finset.shadow^[(m - v) - u] 𝒜 ⊆
      (Finset.univ : Finset (Fin m)).powersetCard u :=
    Finset.union_subset hG_pow hsh_pow
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Sum of point degrees in any 4-uniform family equals `4 * F.card`. -/
theorem sum_deg_eq_four_mul {k : ℕ} (F : ColorFamily k) :
    (∑ x : Fin k, (F.filter fun A => x ∈ A.val).card) = 4 * F.card := by
  calc
    ∑ x : Fin k, (F.filter fun A => x ∈ A.val).card
      = ∑ x : Fin k, ∑ A ∈ F, if x ∈ A.val then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
    _ = ∑ A ∈ F, ∑ x : Fin k, if x ∈ A.val then 1 else 0 := Finset.sum_comm
    _ = ∑ A ∈ F, A.val.card := by
        refine Finset.sum_congr rfl fun A _ => ?_
        simp
    _ = ∑ _A ∈ F, 4 := Finset.sum_congr rfl fun A _ => A.property
    _ = 4 * F.card := by simp [Nat.mul_comm]

/-- Pick a maximum-degree point `x` in `Fin k` (`1 ≤ k`). -/
theorem exists_max_deg {k : ℕ} (hk : 1 ≤ k) (F : ColorFamily k) :
    ∃ x : Fin k,
      (∀ y : Fin k, (F.filter fun A => y ∈ A.val).card ≤ (F.filter fun A => x ∈ A.val).card) ∧
      4 * F.card ≤ k * (F.filter fun A => x ∈ A.val).card := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let deg : Fin k → ℕ := fun y => (F.filter fun A => y ∈ A.val).card
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image Finset.univ deg hne
  refine ⟨x, fun y => hmax y (Finset.mem_univ y), ?_⟩
  rw [← sum_deg_eq_four_mul F]
  calc
    ∑ y : Fin k, deg y ≤ ∑ _y : Fin k, deg x :=
      Finset.sum_le_sum fun y _ => hmax y (Finset.mem_univ y)
    _ = k * deg x := by simp

/-- Given `x : Fin k` (`2 ≤ k`), pick `y ≠ x` maximizing co-occurrence with `x`. -/
theorem exists_max_codeg {k : ℕ} (hk : 2 ≤ k) (F : ColorFamily k) (x : Fin k) :
    ∃ y : Fin k, y ≠ x ∧
      (∀ z : Fin k, z ≠ x →
        (F.filter fun A => x ∈ A.val ∧ z ∈ A.val).card ≤
          (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card) ∧
      3 * (F.filter fun A => x ∈ A.val).card ≤
        (k - 1) * (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card := by
  let S₁ := (Finset.univ : Finset (Fin k)).erase x
  have hS1_card : S₁.card = k - 1 := by simp [S₁]
  have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let codeg : Fin k → ℕ := fun z => (F.filter fun A => x ∈ A.val ∧ z ∈ A.val).card
  obtain ⟨y, hyS, hmax⟩ := Finset.exists_max_image S₁ codeg hne
  have hyx : y ≠ x := (Finset.mem_erase.mp hyS).1
  refine ⟨y, hyx, fun z hz => hmax z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩), ?_⟩
  let Gx := F.filter fun A => x ∈ A.val
  have hsum : (∑ z ∈ S₁, codeg z) = 3 * Gx.card := by
    calc
      ∑ z ∈ S₁, codeg z
        = ∑ z ∈ S₁, (Gx.filter fun A => z ∈ A.val).card := by
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold codeg Gx
          rw [Finset.filter_filter]
      _ = ∑ z ∈ S₁, ∑ A ∈ Gx, if z ∈ A.val then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ A ∈ Gx, ∑ z ∈ S₁, if z ∈ A.val then 1 else 0 := Finset.sum_comm
      _ = ∑ A ∈ Gx, (A.val.erase x).card := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [← Finset.card_filter]
          have hf : S₁.filter (fun z => z ∈ A.val) = A.val.erase x := by
            ext z
            simp [S₁, Finset.mem_erase, and_comm]
          rw [hf]
      _ = ∑ _A ∈ Gx, 3 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          have hax : x ∈ A.val := (Finset.mem_filter.mp hA).2
          rw [Finset.card_erase_of_mem hax, A.property]
      _ = 3 * Gx.card := by simp [Nat.mul_comm]
  rw [← hsum]
  calc
    ∑ z ∈ S₁, codeg z ≤ ∑ _z ∈ S₁, codeg y := Finset.sum_le_sum fun z hz => hmax z hz
    _ = (k - 1) * codeg y := by simp [hS1_card]

/-- Single-point Kruskal-Katona decomposition for an intersecting 4-family `F` around `x`. -/
theorem single_point_shadow {k : ℕ} (hk : 8 ≤ k) (F : ColorFamily k)
    (hi : IsIntersecting F) (x : Fin k) :
    let h := (F.filter fun A => x ∈ A.val).card
    let a := (F.filter fun A => x ∉ A.val).card
    F.card = h + a ∧ a ≤ (k - 1).choose 4 ∧
    ∃ 𝒜 : Finset (Finset (Fin (k - 1))),
      (𝒜 : Set (Finset (Fin (k - 1)))).Sized (k - 5) ∧
      𝒜.card = a ∧
      h + (Finset.shadow^[(k - 5) - 3] 𝒜).card ≤ (k - 1).choose 3 := by
  classical
  dsimp only
  have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A.val)
  let S := (Finset.univ : Finset (Fin k)) \ {x}
  have hS : S.card = k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  let F₁ := F.filter fun A => x ∈ A.val
  let F₂ := F.filter fun A => x ∉ A.val
  have ha_le : F₂.card ≤ (k - 1).choose 4 := by
    have hb : F₂.card ≤ (S.powersetCard 4).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro B hB
      have hbx : x ∉ B.val := (Finset.mem_filter.mp hB).2
      refine Finset.mem_powersetCard.mpr ⟨?_, B.property⟩
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.notMem_singleton.mpr fun e => hbx (e ▸ hz)⟩
    rw [Finset.card_powersetCard, hS] at hb
    exact hb
  have hcross := family_cross_shadow 3 4 F₁ F₂ {x} ∅ S hS (by omega) (by simp) (by simp)
    Finset.disjoint_sdiff (by simp) (by simp)
    (fun A hA => ⟨Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hA).2,
      Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)⟩)
    (fun B hB => ⟨Finset.empty_subset _, by
      rw [Finset.sdiff_empty]
      intro z hz
      have hbx := (Finset.mem_filter.mp hB).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.notMem_singleton.mpr fun e => hbx (e ▸ hz)⟩⟩)
    (fun A hA B hB hd => by
      have heq := hi (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hd
      exact (Finset.mem_filter.mp hB).2 (heq ▸ (Finset.mem_filter.mp hA).2))
  obtain ⟨𝒜, hsz, hcard, hle⟩ := hcross
  rw [show k - 1 - 4 = k - 5 by omega] at hsz hle
  exact ⟨hpart.symm, ha_le, 𝒜, hsz, hcard, hle⟩

private theorem hm10_arith :
    ∀ a : Fin 127, ∀ h : Fin 85,
      2 ≤ a.val → 4 * (h.val + a.val) ≤ 10 * h.val →
      h.val + kk_9_5_3 a.val ≤ 84 → h.val + a.val ≤ 75 := by
  decide +kernel

private theorem hm11_arith :
    ∀ a : Fin 211, ∀ h : Fin 121,
      2 ≤ a.val → 4 * (h.val + a.val) ≤ 11 * h.val →
      h.val + kk_10_6_3 a.val ≤ 120 → h.val + a.val ≤ 101 := by
  decide +kernel

theorem hm_ten (F : ColorFamily 10) (hi : IsIntersecting F)
    (hn : ∀ x : Fin 10, 1 ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card ≤ K4.Sieve.hm 10 := by
  obtain ⟨x, _, hdeg⟩ := exists_max_deg (by decide) F
  obtain ⟨hcard, ha_le, 𝒜, hsz, h𝒜card, hsh⟩ := single_point_shadow (k := 10) (by decide) F hi x
  set h := (F.filter fun A => x ∈ A.val).card
  set a := (F.filter fun A => x ∉ A.val).card
  by_cases ha1 : a = 1
  · exact K4.Sieve.one_exception F hi x ha1
  · have ha2 : 2 ≤ a := by have := hn x; omega
    have hkk : kk_9_5_3 a ≤ (Finset.shadow^[2] 𝒜).card := by
      rw [← h𝒜card]; exact kk_9_5_3_le 𝒜 hsz
    have hsh' : h + (Finset.shadow^[2] 𝒜).card ≤ 84 := hsh
    have ha_le' : a ≤ 126 := ha_le
    have hdeg' : 4 * (h + a) ≤ 10 * h := by rw [← hcard]; exact hdeg
    have hsum_ub : h + kk_9_5_3 a ≤ 84 := by omega
    have hres : h + a ≤ 75 :=
      hm10_arith ⟨a, by omega⟩ ⟨h, by omega⟩ ha2 hdeg' hsum_ub
    rw [hcard]
    exact hres.trans (by decide : 75 ≤ K4.Sieve.hm 10)

theorem hm_eleven (F : ColorFamily 11) (hi : IsIntersecting F)
    (hn : ∀ x : Fin 11, 1 ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card ≤ K4.Sieve.hm 11 := by
  obtain ⟨x, _, hdeg⟩ := exists_max_deg (by decide) F
  obtain ⟨hcard, ha_le, 𝒜, hsz, h𝒜card, hsh⟩ := single_point_shadow (k := 11) (by decide) F hi x
  set h := (F.filter fun A => x ∈ A.val).card
  set a := (F.filter fun A => x ∉ A.val).card
  by_cases ha1 : a = 1
  · exact K4.Sieve.one_exception F hi x ha1
  · have ha2 : 2 ≤ a := by have := hn x; omega
    have hkk : kk_10_6_3 a ≤ (Finset.shadow^[3] 𝒜).card := by
      rw [← h𝒜card]; exact kk_10_6_3_le 𝒜 hsz
    have hsh' : h + (Finset.shadow^[3] 𝒜).card ≤ 120 := hsh
    have ha_le' : a ≤ 210 := ha_le
    have hdeg' : 4 * (h + a) ≤ 11 * h := by rw [← hcard]; exact hdeg
    have hsum_ub : h + kk_10_6_3 a ≤ 120 := by omega
    have hres : h + a ≤ 101 :=
      hm11_arith ⟨a, by omega⟩ ⟨h, by omega⟩ ha2 hdeg' hsum_ub
    rw [hcard]
    exact hres.trans (by decide : 101 ≤ K4.Sieve.hm 11)

theorem hmto_10 : K4.Stahl.HMto 10 := by
  intro k hk10 hkge _ F hi hn
  have heq : k = 10 := by omega
  subst heq
  exact hm_ten F hi hn

theorem hmto_11 : K4.Stahl.HMto 11 := by
  intro k hk11 hkge _ F hi hn
  rcases (show k = 10 ∨ k = 11 by omega) with rfl | rfl
  · exact hm_ten F hi hn
  · exact hm_eleven F hi hn

/-- Two-point Kruskal-Katona decomposition around a max-degree point `x` and a max-codegree
partner `y ≠ x` in an intersecting 4-family `F` (`8 ≤ k`). -/
theorem two_point_shadow {k : ℕ} (hk : 8 ≤ k) (F : ColorFamily k) (hi : IsIntersecting F) :
    ∃ (x y : Fin k), y ≠ x ∧
      (∀ z : Fin k, (F.filter fun A => z ∈ A.val).card ≤ (F.filter fun A => x ∈ A.val).card) ∧
      let c := (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card
      let p := (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card
      let q := (F.filter fun A => x ∉ A.val ∧ y ∈ A.val).card
      let l := (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card
      (F.filter fun A => x ∈ A.val).card = c + p ∧
      (F.filter fun A => x ∉ A.val).card = q + l ∧
      (F.filter fun A => y ∈ A.val).card = c + q ∧
      (F.filter fun A => y ∉ A.val).card = p + l ∧
      F.card = c + p + q + l ∧
      q ≤ p ∧
      l ≤ (k - 2).choose 4 ∧
      4 * (c + p + q + l) ≤ k * (c + p) ∧
      3 * (c + p) ≤ (k - 1) * c ∧
      (∃ 𝒜_l : Finset (Finset (Fin (k - 2))),
        (𝒜_l : Set (Finset (Fin (k - 2)))).Sized (k - 6) ∧
        𝒜_l.card = l ∧
        c + (Finset.shadow^[(k - 6) - 2] 𝒜_l).card ≤ (k - 2).choose 2) ∧
      (∃ 𝒜_q : Finset (Finset (Fin (k - 2))),
        (𝒜_q : Set (Finset (Fin (k - 2)))).Sized (k - 5) ∧
        𝒜_q.card = q ∧
        p + (Finset.shadow^[(k - 5) - 3] 𝒜_q).card ≤ (k - 2).choose 3) := by
  classical
  obtain ⟨x, hmax_x, hdeg_x⟩ := exists_max_deg (by omega) F
  obtain ⟨y, hyx, _, hcodeg_y⟩ := exists_max_codeg (by omega) F x
  refine ⟨x, y, hyx, hmax_x, ?_⟩
  dsimp only
  let F_xy := F.filter fun A => x ∈ A.val ∧ y ∈ A.val
  let F_x  := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  let F_y  := F.filter fun A => x ∉ A.val ∧ y ∈ A.val
  let F_0  := F.filter fun A => x ∉ A.val ∧ y ∉ A.val
  have hx_in : (F.filter fun A => x ∈ A.val).card = F_xy.card + F_x.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter fun A => x ∈ A.val) (fun A => y ∈ A.val)
    simp only [Finset.filter_filter] at h
    exact h.symm
  have hx_out : (F.filter fun A => x ∉ A.val).card = F_y.card + F_0.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter fun A => x ∉ A.val) (fun A => y ∈ A.val)
    simp only [Finset.filter_filter] at h
    exact h.symm
  have hy_in : (F.filter fun A => y ∈ A.val).card = F_xy.card + F_y.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter fun A => y ∈ A.val) (fun A => x ∈ A.val)
    simp only [Finset.filter_filter, and_comm] at h
    exact h.symm
  have hy_out : (F.filter fun A => y ∉ A.val).card = F_x.card + F_0.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter fun A => y ∉ A.val) (fun A => x ∈ A.val)
    simp only [Finset.filter_filter, and_comm] at h
    exact h.symm
  have hF_card : F.card = F_xy.card + F_x.card + F_y.card + F_0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A.val)
    omega
  have hqp : F_y.card ≤ F_x.card := by
    have h := hmax_x y
    omega
  let S₂ := (Finset.univ : Finset (Fin k)) \ {x, y}
  have hpair : ({x, y} : Finset (Fin k)).card = 2 := Finset.card_pair hyx.symm
  have hS₂ : S₂.card = k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hpair]
  have hl_le : F_0.card ≤ (k - 2).choose 4 := by
    have hb : F_0.card ≤ (S₂.powersetCard 4).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro D hD
      obtain ⟨_, hdx, hdy⟩ := Finset.mem_filter.mp hD
      refine Finset.mem_powersetCard.mpr ⟨?_, D.property⟩
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hdx (e ▸ hz), fun e => hdy (e ▸ hz)⟩
    rw [Finset.card_powersetCard, hS₂] at hb
    exact hb
  have hc_shadow : ∃ 𝒜_l : Finset (Finset (Fin (k - 2))),
      (𝒜_l : Set (Finset (Fin (k - 2)))).Sized (k - 6) ∧
      𝒜_l.card = F_0.card ∧
      F_xy.card + (Finset.shadow^[(k - 6) - 2] 𝒜_l).card ≤ (k - 2).choose 2 := by
    have hcross := family_cross_shadow 2 4 F_xy F_0 {x, y} ∅ S₂ hS₂ (by omega)
      (by rw [hpair]) (by simp)
      Finset.disjoint_sdiff (by simp) (by simp)
      (fun A hA => by
        obtain ⟨_, hax, hay⟩ := Finset.mem_filter.mp hA
        refine ⟨?_, Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hax
        · exact (Finset.mem_singleton.mp hz') ▸ hay)
      (fun D hD => by
        obtain ⟨_, hdx, hdy⟩ := Finset.mem_filter.mp hD
        refine ⟨Finset.empty_subset _, ?_⟩
        rw [Finset.sdiff_empty]
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hdx (e ▸ hz), fun e => hdy (e ▸ hz)⟩)
      (fun A hA D hD hd => by
        have heq := hi (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hD).1 hd
        exact (Finset.mem_filter.mp hD).2.1 (heq ▸ (Finset.mem_filter.mp hA).2.1))
    obtain ⟨𝒜_l, hsz, hcard, hle⟩ := hcross
    rw [show k - 2 - 4 = k - 6 by omega] at hsz hle
    exact ⟨𝒜_l, hsz, hcard, hle⟩
  have hp_shadow : ∃ 𝒜_q : Finset (Finset (Fin (k - 2))),
      (𝒜_q : Set (Finset (Fin (k - 2)))).Sized (k - 5) ∧
      𝒜_q.card = F_y.card ∧
      F_x.card + (Finset.shadow^[(k - 5) - 3] 𝒜_q).card ≤ (k - 2).choose 3 := by
    have hd_x_S : Disjoint ({x} : Finset (Fin k)) S₂ := by
      refine Finset.disjoint_singleton_left.mpr ?_
      simp [S₂]
    have hd_y_S : Disjoint ({y} : Finset (Fin k)) S₂ := by
      refine Finset.disjoint_singleton_left.mpr ?_
      simp [S₂]
    have hcross := family_cross_shadow 3 3 F_x F_y {x} {y} S₂ hS₂ (by omega)
      (by simp) (by simp) hd_x_S hd_y_S
      (Finset.disjoint_singleton.mpr hyx.symm)
      (fun A hA => by
        obtain ⟨_, hax, hay⟩ := Finset.mem_filter.mp hA
        refine ⟨Finset.singleton_subset_iff.mpr hax, ?_⟩
        intro z hz
        obtain ⟨hzA, hzx⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Finset.notMem_singleton.mp hzx, fun e => hay (e ▸ hzA)⟩)
      (fun B hB => by
        obtain ⟨_, hbx, hby⟩ := Finset.mem_filter.mp hB
        refine ⟨Finset.singleton_subset_iff.mpr hby, ?_⟩
        intro z hz
        obtain ⟨hzB, hzy⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hbx (e ▸ hzB), Finset.notMem_singleton.mp hzy⟩)
      (fun A hA B hB hd => by
        have heq := hi (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hd
        exact (Finset.mem_filter.mp hB).2.1 (heq ▸ (Finset.mem_filter.mp hA).2.1))
    obtain ⟨𝒜_q, hsz, hcard, hle⟩ := hcross
    rw [show k - 2 - 3 = k - 5 by omega] at hsz hle
    exact ⟨𝒜_q, hsz, hcard, hle⟩
  exact ⟨hx_in, hx_out, hy_in, hy_out, hF_card, hqp, hl_le,
    by rw [← hF_card, ← hx_in]; exact hdeg_x,
    by rw [← hx_in]; exact hcodeg_y,
    hc_shadow, hp_shadow⟩

set_option maxHeartbeats 1000000 in
private theorem gen9_arith :
    ∀ l : Fin 36, ∀ q : Fin 36,
      let c := 21 - kk_7_3_2 l.val
      let p := min (35 - kk_7_4_3 q.val) ((5 * c) / 3)
      q.val ≤ p → 2 ≤ q.val + l.val → 2 ≤ p + l.val →
      4 * (c + p + q.val + l.val) ≤ 9 * (c + p) →
      c + p + q.val + l.val ≤ 51 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem gen10_arith :
    ∀ l : Fin 71, ∀ q : Fin 57,
      let c := 28 - kk_8_4_2 l.val
      let p := min (56 - kk_8_5_3 q.val) (2 * c)
      q.val ≤ p → 2 ≤ q.val + l.val → 2 ≤ p + l.val →
      4 * (c + p + q.val + l.val) ≤ 10 * (c + p) →
      c + p + q.val + l.val ≤ 70 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem gen11_arith :
    ∀ l : Fin 127, ∀ q : Fin 85,
      let c := 36 - kk_9_5_2 l.val
      let p := min (84 - kk_9_6_3 q.val) ((7 * c) / 3)
      q.val ≤ p → 2 ≤ q.val + l.val → 2 ≤ p + l.val →
      4 * (c + p + q.val + l.val) ≤ 11 * (c + p) →
      c + p + q.val + l.val ≤ 92 := by
  decide +kernel

theorem general_9_le (F : ColorFamily 9) (hi : IsIntersecting F)
    (hg : K4.Shape.General F) : F.card ≤ K4.Sieve.general 9 := by
  obtain ⟨x, y, _, _, hx_in, hx_out, _, hy_out, hF, hqp, hl_le, hdeg, hcodeg,
    ⟨𝒜_l, hsz_l, hcard_l, hsh_l⟩, ⟨𝒜_q, hsz_q, hcard_q, hsh_q⟩⟩ :=
    two_point_shadow (k := 9) (by decide) F hi
  set c := (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card
  set p := (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card
  set q := (F.filter fun A => x ∉ A.val ∧ y ∈ A.val).card
  set l := (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card
  have hkkl : kk_7_3_2 l ≤ (Finset.shadow^[1] 𝒜_l).card := by
    rw [← hcard_l]; exact kk_7_3_2_le 𝒜_l hsz_l
  have hkkq : kk_7_4_3 q ≤ (Finset.shadow^[1] 𝒜_q).card := by
    rw [← hcard_q]; exact kk_7_4_3_le 𝒜_q hsz_q
  have hsh_l' : c + (Finset.shadow^[1] 𝒜_l).card ≤ 21 := hsh_l
  have hsh_q' : p + (Finset.shadow^[1] 𝒜_q).card ≤ 35 := hsh_q
  have hl_le' : l ≤ 35 := hl_le
  let c_top := 21 - kk_7_3_2 l
  let p_top := min (35 - kk_7_4_3 q) ((5 * c_top) / 3)
  have hc_le_top : c ≤ c_top := by omega
  have hp_le_top : p ≤ p_top := le_min (by omega) (by omega)
  have ha2 : 2 ≤ q + l := by have := hg x; omega
  have hpl2 : 2 ≤ p + l := by have := hg y; omega
  have hpt_pl2 : 2 ≤ p_top + l := by omega
  have hpt_deg : 4 * (c_top + p_top + q + l) ≤ 9 * (c_top + p_top) := by omega
  have hres : c_top + p_top + q + l ≤ 51 :=
    gen9_arith ⟨l, by omega⟩ ⟨q, by omega⟩ (hqp.trans hp_le_top) ha2 hpt_pl2 hpt_deg
  have h51 : F.card ≤ 51 := by omega
  exact h51.trans (by decide : 51 ≤ K4.Sieve.general 9)

theorem general_10_le (F : ColorFamily 10) (hi : IsIntersecting F)
    (hg : K4.Shape.General F) : F.card ≤ K4.Sieve.general 10 := by
  obtain ⟨x, y, _, _, hx_in, hx_out, _, hy_out, hF, hqp, hl_le, hdeg, hcodeg,
    ⟨𝒜_l, hsz_l, hcard_l, hsh_l⟩, ⟨𝒜_q, hsz_q, hcard_q, hsh_q⟩⟩ :=
    two_point_shadow (k := 10) (by decide) F hi
  set c := (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card
  set p := (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card
  set q := (F.filter fun A => x ∉ A.val ∧ y ∈ A.val).card
  set l := (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card
  have hkkl : kk_8_4_2 l ≤ (Finset.shadow^[2] 𝒜_l).card := by
    rw [← hcard_l]; exact kk_8_4_2_le 𝒜_l hsz_l
  have hkkq : kk_8_5_3 q ≤ (Finset.shadow^[2] 𝒜_q).card := by
    rw [← hcard_q]; exact kk_8_5_3_le 𝒜_q hsz_q
  have hsh_l' : c + (Finset.shadow^[2] 𝒜_l).card ≤ 28 := hsh_l
  have hsh_q' : p + (Finset.shadow^[2] 𝒜_q).card ≤ 56 := hsh_q
  have hl_le' : l ≤ 70 := hl_le
  let c_top := 28 - kk_8_4_2 l
  let p_top := min (56 - kk_8_5_3 q) (2 * c_top)
  have hc_le_top : c ≤ c_top := by omega
  have hp_le_top : p ≤ p_top := le_min (by omega) (by omega)
  have ha2 : 2 ≤ q + l := by have := hg x; omega
  have hpl2 : 2 ≤ p + l := by have := hg y; omega
  have hpt_pl2 : 2 ≤ p_top + l := by omega
  have hpt_deg : 4 * (c_top + p_top + q + l) ≤ 10 * (c_top + p_top) := by omega
  have hres : c_top + p_top + q + l ≤ 70 :=
    gen10_arith ⟨l, by omega⟩ ⟨q, by omega⟩ (hqp.trans hp_le_top) ha2 hpt_pl2 hpt_deg
  have h70 : F.card ≤ 70 := by omega
  exact h70.trans (by decide : 70 ≤ K4.Sieve.general 10)

theorem general_11_le (F : ColorFamily 11) (hi : IsIntersecting F)
    (hg : K4.Shape.General F) : F.card ≤ K4.Sieve.general 11 := by
  obtain ⟨x, y, _, _, hx_in, hx_out, _, hy_out, hF, hqp, hl_le, hdeg, hcodeg,
    ⟨𝒜_l, hsz_l, hcard_l, hsh_l⟩, ⟨𝒜_q, hsz_q, hcard_q, hsh_q⟩⟩ :=
    two_point_shadow (k := 11) (by decide) F hi
  set c := (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card
  set p := (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card
  set q := (F.filter fun A => x ∉ A.val ∧ y ∈ A.val).card
  set l := (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card
  have hkkl : kk_9_5_2 l ≤ (Finset.shadow^[3] 𝒜_l).card := by
    rw [← hcard_l]; exact kk_9_5_2_le 𝒜_l hsz_l
  have hkkq : kk_9_6_3 q ≤ (Finset.shadow^[3] 𝒜_q).card := by
    rw [← hcard_q]; exact kk_9_6_3_le 𝒜_q hsz_q
  have hsh_l' : c + (Finset.shadow^[3] 𝒜_l).card ≤ 36 := hsh_l
  have hsh_q' : p + (Finset.shadow^[3] 𝒜_q).card ≤ 84 := hsh_q
  have hl_le' : l ≤ 126 := hl_le
  let c_top := 36 - kk_9_5_2 l
  let p_top := min (84 - kk_9_6_3 q) ((7 * c_top) / 3)
  have hc_le_top : c ≤ c_top := by omega
  have hp_le_top : p ≤ p_top := le_min (by omega) (by omega)
  have ha2 : 2 ≤ q + l := by have := hg x; omega
  have hpl2 : 2 ≤ p + l := by have := hg y; omega
  have hpt_pl2 : 2 ≤ p_top + l := by omega
  have hpt_deg : 4 * (c_top + p_top + q + l) ≤ 11 * (c_top + p_top) := by omega
  have hres : c_top + p_top + q + l ≤ 92 :=
    gen11_arith ⟨l, by omega⟩ ⟨q, by omega⟩ (hqp.trans hp_le_top) ha2 hpt_pl2 hpt_deg
  have h92 : F.card ≤ 92 := by omega
  exact h92.trans (by decide : 92 ≤ K4.Sieve.general 11)

theorem general_9_11 {k : ℕ} (hk9 : 9 ≤ k) (hk11 : k ≤ 11)
    (F : ColorFamily k) (hi : IsIntersecting F) (hg : K4.Shape.General F) :
    F.card ≤ K4.Sieve.general k := by
  rcases (show k = 9 ∨ k = 10 ∨ k = 11 by omega) with rfl | rfl | rfl
  · exact general_9_le F hi hg
  · exact general_10_le F hi hg
  · exact general_11_le F hi hg

end K4.Eleven

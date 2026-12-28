import K4.Double.ShadowTables15
import K4.Double.Templates
import K4.Eleven.ShadowBounds

namespace K4.Double

/-- Extended two-point complement-shadow decomposition around a max-degree point `x` and
a max-codegree partner `y ≠ x` (`8 ≤ m`), additionally recording `q ≤ (m - 2).choose 3`
and the eccentric-hitting inequality `c + p ≤ 4 * c` whenever `1 ≤ q + l`. -/
private theorem two_point_shadow_full {m : ℕ} (hm : 8 ≤ m)
    (F : ColorFamily m) (hi : IsIntersecting F) :
    ∃ (x y : Fin m), y ≠ x ∧
      (∀ z : Fin m, (F.filter fun A => z ∈ A.val).card ≤ (F.filter fun A => x ∈ A.val).card) ∧
      let c := (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card
      let p := (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card
      let q := (F.filter fun A => x ∉ A.val ∧ y ∈ A.val).card
      let l := (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card
      (F.filter fun A => x ∈ A.val).card = c + p ∧
      (F.filter fun A => x ∉ A.val).card = q + l ∧
      F.card = c + p + q + l ∧
      q ≤ p ∧
      q ≤ (m - 2).choose 3 ∧
      l ≤ (m - 2).choose 4 ∧
      4 * (c + p + q + l) ≤ m * (c + p) ∧
      3 * (c + p) ≤ (m - 1) * c ∧
      (1 ≤ q + l → c + p ≤ 4 * c) ∧
      (∃ 𝒜_l : Finset (Finset (Fin (m - 2))),
        (𝒜_l : Set (Finset (Fin (m - 2)))).Sized ((m - 2) - 4) ∧
        𝒜_l.card = l ∧
        c + (Finset.shadow^[((m - 2) - 4) - 2] 𝒜_l).card ≤ (m - 2).choose 2) ∧
      (∃ 𝒜_q : Finset (Finset (Fin (m - 2))),
        (𝒜_q : Set (Finset (Fin (m - 2)))).Sized ((m - 2) - 3) ∧
        𝒜_q.card = q ∧
        p + (Finset.shadow^[((m - 2) - 3) - 3] 𝒜_q).card ≤ (m - 2).choose 3) := by
  classical
  obtain ⟨x, hmax_x, hdeg_x⟩ := K4.Eleven.exists_max_deg (by omega) F
  obtain ⟨y, hyx, hmax_y, hcodeg_y⟩ := K4.Eleven.exists_max_codeg (by omega) F x
  refine ⟨x, y, hyx, hmax_x, ?_⟩
  dsimp only
  set F_xy := F.filter fun A => x ∈ A.val ∧ y ∈ A.val
  set F_x  := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_y  := F.filter fun A => x ∉ A.val ∧ y ∈ A.val
  set F_0  := F.filter fun A => x ∉ A.val ∧ y ∉ A.val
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
  have hF_card : F.card = F_xy.card + F_x.card + F_y.card + F_0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A.val)
    omega
  have hqp : F_y.card ≤ F_x.card := by
    have h := hmax_x y
    omega
  let S₂ := (Finset.univ : Finset (Fin m)) \ {x, y}
  have hpair : ({x, y} : Finset (Fin m)).card = 2 := Finset.card_pair hyx.symm
  have hS₂ : S₂.card = m - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hpair]
  have hq_le : F_y.card ≤ (m - 2).choose 3 := by
    have hinj : Set.InjOn (fun B : Vertex m => B.val \ {y}) ↑F_y := by
      intro B₁ hB₁ B₂ hB₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hB₁).2.2),
          ← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hB₂).2.2),
          heq]
    have hb : F_y.card ≤ (S₂.powersetCard 3).card := by
      refine Finset.card_le_card_of_injOn (fun B : Vertex m => B.val \ {y}) ?_ hinj
      intro B hB
      obtain ⟨_, hbx, hby⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨hzB, hzy⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hbx (e ▸ hzB), Finset.notMem_singleton.mp hzy⟩
      · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hby), B.property,
          Finset.card_singleton]
    rw [Finset.card_powersetCard, hS₂] at hb
    exact hb
  have hl_le : F_0.card ≤ (m - 2).choose 4 := by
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
  have h4c : 1 ≤ F_y.card + F_0.card → F_xy.card + F_x.card ≤ 4 * F_xy.card := by
    intro hpos
    have hne_out : (F.filter fun B => x ∉ B.val).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨B₀, hB₀⟩ := hne_out
    obtain ⟨hB₀F, hxB₀⟩ := Finset.mem_filter.mp hB₀
    let F_in := F.filter fun A => x ∈ A.val
    have hcov : F_in ⊆ B₀.val.biUnion (fun z => F.filter fun A => x ∈ A.val ∧ z ∈ A.val) := by
      intro A hA
      obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
      have hne : A ≠ B₀ := fun e => hxB₀ (e ▸ hxA)
      obtain ⟨z, hzA, hzB₀⟩ := Finset.not_disjoint_iff.mp (fun hd => hne (hi hAF hB₀F hd))
      exact Finset.mem_biUnion.mpr ⟨z, hzB₀, Finset.mem_filter.mpr ⟨hAF, hxA, hzA⟩⟩
    have hle : F_in.card ≤ 4 * F_xy.card := by
      calc
        F_in.card ≤ (B₀.val.biUnion fun z => F.filter fun A => x ∈ A.val ∧ z ∈ A.val).card :=
          Finset.card_le_card hcov
        _ ≤ ∑ z ∈ B₀.val, (F.filter fun A => x ∈ A.val ∧ z ∈ A.val).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ B₀.val, F_xy.card :=
          Finset.sum_le_sum fun z hz => hmax_y z (fun e => hxB₀ (e ▸ hz))
        _ = 4 * F_xy.card := by simp [B₀.property]
    rw [← hx_in]
    exact hle
  have hc_shadow : ∃ 𝒜_l : Finset (Finset (Fin (m - 2))),
      (𝒜_l : Set (Finset (Fin (m - 2)))).Sized ((m - 2) - 4) ∧
      𝒜_l.card = F_0.card ∧
      F_xy.card + (Finset.shadow^[((m - 2) - 4) - 2] 𝒜_l).card ≤ (m - 2).choose 2 :=
    K4.Eleven.family_cross_shadow 2 4 F_xy F_0 {x, y} ∅ S₂ hS₂ (by omega)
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
  have hp_shadow : ∃ 𝒜_q : Finset (Finset (Fin (m - 2))),
      (𝒜_q : Set (Finset (Fin (m - 2)))).Sized ((m - 2) - 3) ∧
      𝒜_q.card = F_y.card ∧
      F_x.card + (Finset.shadow^[((m - 2) - 3) - 3] 𝒜_q).card ≤ (m - 2).choose 3 :=
    K4.Eleven.family_cross_shadow 3 3 F_x F_y {x} {y} S₂ hS₂ (by omega)
      (by simp) (by simp)
      (Finset.disjoint_singleton_left.mpr fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x {y}))
      (Finset.disjoint_singleton_left.mpr fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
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
  refine ⟨hx_in, hx_out, hF_card, hqp, hq_le, hl_le, ?_, ?_, h4c, hc_shadow, hp_shadow⟩
  · rw [← hF_card, ← hx_in]; exact hdeg_x
  · rw [← hx_in]; exact hcodeg_y

/-- Pick a third point `z ∈ univ \ {x, y}` maximizing degree `d` inside
`F_x = {A ∈ F : x ∈ A, y ∉ A}`. When `F_y = {B ∈ F : x ∉ B, y ∈ B}` is nonempty,
any `B₀ ∈ F_y` covers `F_x` with the 3 points of `B₀ \ {y}`, forcing `F_x.card ≤ 3 * d`. -/
private theorem exists_max_z_in_Fx {m : ℕ} (hm : 8 ≤ m)
    (F : ColorFamily m) (hi : IsIntersecting F) (x y : Fin m) (hyx : y ≠ x)
    (hq_pos : 1 ≤ (F.filter fun B => x ∉ B.val ∧ y ∈ B.val).card) :
    ∃ z : Fin m, z ≠ x ∧ z ≠ y ∧
      let F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
      let d := (F_x.filter fun A => z ∈ A.val).card
      d ≤ F_x.card ∧
      d ≤ (m - 3).choose 2 ∧
      F_x.card ≤ 3 * d := by
  classical
  set F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_y := F.filter fun B => x ∉ B.val ∧ y ∈ B.val
  let S₂ := (Finset.univ : Finset (Fin m)) \ {x, y}
  have hS₂_card : S₂.card = m - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hyx.symm]
  have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let degP : Fin m → ℕ := fun w => (F_x.filter fun A => w ∈ A.val).card
  obtain ⟨z, hzS₂, hmax_z⟩ := Finset.exists_max_image S₂ degP hS₂_ne
  have hz_not : z ∉ ({x, y} : Finset (Fin m)) := (Finset.mem_sdiff.mp hzS₂).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
  have hzx : z ≠ x := hz_not.1
  have hzy : z ≠ y := hz_not.2
  refine ⟨z, hzx, hzy, ?_⟩
  dsimp only
  have hd_le_p : (F_x.filter fun A => z ∈ A.val).card ≤ F_x.card :=
    Finset.card_filter_le _ _
  -- Bound d ≤ (m - 3).choose 2
  let T : Finset (Fin m) := {x, y, z}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
        Finset.card_insert_of_notMem (by simp [hzy.symm]),
        Finset.card_singleton]
  let S₃ := (Finset.univ : Finset (Fin m)) \ T
  have hS₃_card : S₃.card = m - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hT_card]
  have hd_le_c2 : (F_x.filter fun A => z ∈ A.val).card ≤ (m - 3).choose 2 := by
    let P_in := F_x.filter fun A => z ∈ A.val
    have hxz_card : ({x, z} : Finset (Fin m)).card = 2 := Finset.card_pair hzx.symm
    have hxz_sub : ∀ A ∈ P_in, ({x, z} : Finset (Fin m)) ⊆ A.val := by
      intro A hA w hw
      obtain ⟨hAx, hAz⟩ := Finset.mem_filter.mp hA
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (Finset.mem_filter.mp hAx).2.1
      · exact (Finset.mem_singleton.mp hw') ▸ hAz
    have hinj : Set.InjOn (fun A : Vertex m => A.val \ {x, z}) ↑P_in := by
      intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset (hxz_sub A₁ hA₁),
          ← Finset.union_sdiff_of_subset (hxz_sub A₂ hA₂),
          heq]
    have hb : P_in.card ≤ (S₃.powersetCard 2).card := by
      refine Finset.card_le_card_of_injOn (fun A : Vertex m => A.val \ {x, z}) ?_ hinj
      intro A hA
      obtain ⟨hAx, _⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, _, hyA⟩ := Finset.mem_filter.mp hAx
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨hwA, hw_xz⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_xz
        exact ⟨hw_xz.1, fun e => hyA (e ▸ hwA), hw_xz.2⟩
      · rw [Finset.card_sdiff_of_subset (hxz_sub A hA), A.property, hxz_card]
    rw [Finset.card_powersetCard, hS₃_card] at hb
    exact hb
  -- Bound p ≤ 3 * d using a witness B₀ ∈ F_y
  obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (show 0 < F_y.card by omega)
  obtain ⟨hB₀F, hxB₀, hyB₀⟩ := Finset.mem_filter.mp hB₀
  let R₀ := B₀.val \ {y}
  have hR₀_card : R₀.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyB₀),
      B₀.property, Finset.card_singleton]
  have hR₀_sub_S₂ : R₀ ⊆ S₂ := by
    intro w hw
    obtain ⟨hwB₀, hwy⟩ := Finset.mem_sdiff.mp hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hxB₀ (e ▸ hwB₀), Finset.notMem_singleton.mp hwy⟩
  have hcov : F_x ⊆ R₀.biUnion (fun w => F_x.filter fun A => w ∈ A.val) := by
    intro A hA
    obtain ⟨hAF, hxA, hyA⟩ := Finset.mem_filter.mp hA
    have hne : A ≠ B₀ := fun e => hxB₀ (e ▸ hxA)
    obtain ⟨w, hwA, hwB₀⟩ := Finset.not_disjoint_iff.mp (fun hd => hne (hi hAF hB₀F hd))
    have hwy : w ≠ y := fun e => hyA (e ▸ hwA)
    exact Finset.mem_biUnion.mpr ⟨w,
      Finset.mem_sdiff.mpr ⟨hwB₀, Finset.notMem_singleton.mpr hwy⟩,
      Finset.mem_filter.mpr ⟨hA, hwA⟩⟩
  have hp_le_3d : F_x.card ≤ 3 * (F_x.filter fun A => z ∈ A.val).card := by
    calc
      F_x.card ≤ (R₀.biUnion fun w => F_x.filter fun A => w ∈ A.val).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ w ∈ R₀, degP w := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ R₀, degP z := Finset.sum_le_sum fun w hw => hmax_z w (hR₀_sub_S₂ hw)
      _ = 3 * degP z := by simp [hR₀_card]
  exact ⟨hd_le_p, hd_le_c2, hp_le_3d⟩

/-- Three-point cross-shadow decomposition on
`univ \ {x, y, z}` (`m - 3` points), splitting `F_y` by membership of `z` against `F_x`. -/
private theorem three_point_cross_q {m : ℕ} (hm : 8 ≤ m)
    (F : ColorFamily m) (hi : IsIntersecting F)
    (x y z : Fin m) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    let F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
    let F_y := F.filter fun B => x ∉ B.val ∧ y ∈ B.val
    let d := (F_x.filter fun A => z ∈ A.val).card
    let Q_in := F_y.filter fun B => z ∈ B.val
    let Q_out := F_y.filter fun B => z ∉ B.val
    Q_in.card + Q_out.card = F_y.card ∧
    (∃ 𝒜₁ : Finset (Finset (Fin (m - 3))),
      (𝒜₁ : Set (Finset (Fin (m - 3)))).Sized ((m - 3) - 3) ∧
      𝒜₁.card = F_x.card - d ∧
      Q_in.card + (Finset.shadow^[((m - 3) - 3) - 2] 𝒜₁).card ≤ (m - 3).choose 2) ∧
    (∃ 𝒜₂ : Finset (Finset (Fin (m - 3))),
      (𝒜₂ : Set (Finset (Fin (m - 3)))).Sized ((m - 3) - 2) ∧
      𝒜₂.card = d ∧
      Q_out.card + (Finset.shadow^[((m - 3) - 2) - 3] 𝒜₂).card ≤ (m - 3).choose 3) := by
  classical
  dsimp only
  set F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_y := F.filter fun B => x ∉ B.val ∧ y ∈ B.val
  set P_in := F_x.filter fun A => z ∈ A.val
  set P_out := F_x.filter fun A => z ∉ A.val
  set Q_in := F_y.filter fun B => z ∈ B.val
  set Q_out := F_y.filter fun B => z ∉ B.val
  have hx_part : P_in.card + P_out.card = F_x.card :=
    Finset.card_filter_add_card_filter_not (s := F_x) (fun A => z ∈ A.val)
  have hy_part : Q_in.card + Q_out.card = F_y.card :=
    Finset.card_filter_add_card_filter_not (s := F_y) (fun B => z ∈ B.val)
  let T : Finset (Fin m) := {x, y, z}
  have hT : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
        Finset.card_insert_of_notMem (by simp [hzy.symm]),
        Finset.card_singleton]
  let S₃ := (Finset.univ : Finset (Fin m)) \ T
  have hS₃ : S₃.card = m - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hT]
  have hxz_card : ({x, z} : Finset (Fin m)).card = 2 := Finset.card_pair hzx.symm
  have hyz_card : ({y, z} : Finset (Fin m)).card = 2 := Finset.card_pair hzy.symm
  -- 1. Q_in ({y, z} + 2-set in S₃) hits P_out ({x} + 3-set in S₃)
  have h1 : ∃ 𝒜₁ : Finset (Finset (Fin (m - 3))),
      (𝒜₁ : Set (Finset (Fin (m - 3)))).Sized ((m - 3) - 3) ∧
      𝒜₁.card = F_x.card - P_in.card ∧
      Q_in.card + (Finset.shadow^[((m - 3) - 3) - 2] 𝒜₁).card ≤ (m - 3).choose 2 := by
    have hd1 : Disjoint ({y, z} : Finset (Fin m)) S₃ := by
      refine Finset.disjoint_left.mpr fun w hw hS => (Finset.mem_sdiff.mp hS).2 ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp [T]
      · rw [Finset.mem_singleton.mp hw']; simp [T]
    have hd2 : Disjoint ({x} : Finset (Fin m)) S₃ := by
      refine Finset.disjoint_singleton_left.mpr fun hS => (Finset.mem_sdiff.mp hS).2 ?_
      simp [T]
    have hd12 : Disjoint ({y, z} : Finset (Fin m)) {x} := by
      refine Finset.disjoint_singleton_right.mpr ?_
      simp [hyx.symm, hzx.symm]
    obtain ⟨𝒜₁, hsz₁, hcard₁, hle₁⟩ :=
      K4.Eleven.family_cross_shadow 2 3 Q_in P_out {y, z} {x} S₃ hS₃ (by omega)
        (by rw [hyz_card]) (by simp) hd1 hd2 hd12
        (fun B hB => by
          obtain ⟨hBy, hBz⟩ := Finset.mem_filter.mp hB
          obtain ⟨_, hxB, hyB⟩ := Finset.mem_filter.mp hBy
          refine ⟨?_, ?_⟩
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hyB
            · exact (Finset.mem_singleton.mp hw') ▸ hBz
          · intro w hw
            obtain ⟨hwB, hwC⟩ := Finset.mem_sdiff.mp hw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
            simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwC
            exact ⟨fun e => hxB (e ▸ hwB), hwC.1, hwC.2⟩)
        (fun A hA => by
          obtain ⟨hAx, hAz⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, hxA, hyA⟩ := Finset.mem_filter.mp hAx
          refine ⟨Finset.singleton_subset_iff.mpr hxA, ?_⟩
          intro w hw
          obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Finset.notMem_singleton.mp hwC, fun e => hyA (e ▸ hwA), fun e => hAz (e ▸ hwA)⟩)
        (fun B hB A hA hd => by
          have hBF := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
          have hAF := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
          have heq := hi hBF hAF hd
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
            (heq.symm ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1))
    refine ⟨𝒜₁, hsz₁, ?_, hle₁⟩
    omega
  -- 2. Q_out ({y} + 3-set in S₃) hits P_in ({x, z} + 2-set in S₃)
  have h2 : ∃ 𝒜₂ : Finset (Finset (Fin (m - 3))),
      (𝒜₂ : Set (Finset (Fin (m - 3)))).Sized ((m - 3) - 2) ∧
      𝒜₂.card = P_in.card ∧
      Q_out.card + (Finset.shadow^[((m - 3) - 2) - 3] 𝒜₂).card ≤ (m - 3).choose 3 := by
    have hd1 : Disjoint ({y} : Finset (Fin m)) S₃ := by
      refine Finset.disjoint_singleton_left.mpr fun hS => (Finset.mem_sdiff.mp hS).2 ?_
      simp [T]
    have hd2 : Disjoint ({x, z} : Finset (Fin m)) S₃ := by
      refine Finset.disjoint_left.mpr fun w hw hS => (Finset.mem_sdiff.mp hS).2 ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp [T]
      · rw [Finset.mem_singleton.mp hw']; simp [T]
    have hd12 : Disjoint ({y} : Finset (Fin m)) {x, z} := by
      refine Finset.disjoint_singleton_left.mpr ?_
      simp [hyx, hzy.symm]
    exact K4.Eleven.family_cross_shadow 3 2 Q_out P_in {y} {x, z} S₃ hS₃ (by omega)
      (by simp) (by rw [hxz_card]) hd1 hd2 hd12
      (fun B hB => by
        obtain ⟨hBy, hBz⟩ := Finset.mem_filter.mp hB
        obtain ⟨_, hxB, hyB⟩ := Finset.mem_filter.mp hBy
        refine ⟨Finset.singleton_subset_iff.mpr hyB, ?_⟩
        intro w hw
        obtain ⟨hwB, hwC⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hxB (e ▸ hwB), Finset.notMem_singleton.mp hwC, fun e => hBz (e ▸ hwB)⟩)
      (fun A hA => by
        obtain ⟨hAx, hAz⟩ := Finset.mem_filter.mp hA
        obtain ⟨_, hxA, hyA⟩ := Finset.mem_filter.mp hAx
        refine ⟨?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hxA
          · exact (Finset.mem_singleton.mp hw') ▸ hAz
        · intro w hw
          obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwC
          exact ⟨hwC.1, fun e => hyA (e ▸ hwA), hwC.2⟩)
      (fun B hB A hA hd => by
        have hBF := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
        have hAF := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
        have heq := hi hBF hAF hd
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
          (heq.symm ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1))
  exact ⟨hy_part, h1, h2⟩

/-- Once `d = p` (every `A ∈ F_x` contains `z`),
if `(m - 3).choose 2 - (m - 7).choose 2 < p`, then every `x`-missing member of `F` also contains `z`,
forcing `q + l ≤ c`; once `l = 0`, `F` lies inside `triTemplate {x, y, z}`. -/
private theorem finish_triangle_of_d_eq_p {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (F : ColorFamily m) (hi : IsIntersecting F)
    (x y z : Fin m) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y)
    (hmax_x : ∀ w : Fin m, (F.filter fun A => w ∈ A.val).card ≤ (F.filter fun A => x ∈ A.val).card)
    (hd_eq : ((F.filter fun A => x ∈ A.val ∧ y ∉ A.val).filter fun A => z ∈ A.val).card =
      (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card)
    (hp_gt_A4 : (m - 3).choose 2 - (m - 7).choose 2 <
      (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card)
    (hl_zero_of_c : (F.filter fun A => x ∉ A.val).card ≤
      (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card →
      (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card = 0) :
    ∃ T : EdgeTemplate m, F ⊆ T.family := by
  classical
  set F_xy := F.filter fun A => x ∈ A.val ∧ y ∈ A.val
  set F_x  := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_out := F.filter fun A => x ∉ A.val
  have hall_Fx_z : ∀ A ∈ F_x, z ∈ A.val := by
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun A : Vertex m => z ∈ A.val) F_x)
      (by rw [hd_eq])
    intro A hA
    rw [← heq] at hA
    exact (Finset.mem_filter.mp hA).2
  let Core : Finset (Fin m) := {x, y, z}
  have hCore_card : Core.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
        Finset.card_insert_of_notMem (by simp [hzy.symm]),
        Finset.card_singleton]
  let S₃ := (Finset.univ : Finset (Fin m)) \ Core
  have hS₃_card : S₃.card = m - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hCore_card]
  have hall_out_z : ∀ B ∈ F_out, z ∈ B.val := by
    intro B hB
    by_contra hzB
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    have hxz_card : ({x, z} : Finset (Fin m)).card = 2 := Finset.card_pair hzx.symm
    have h4 : (S₃ ∩ B.val).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [B.property])
    have hd_xz_B : Disjoint ({x, z} : Finset (Fin m)) B.val := by
      refine Finset.disjoint_left.mpr fun w hw hwB => ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hxB hwB
      · exact hzB ((Finset.mem_singleton.mp hw') ▸ hwB)
    have hb := K4.Shape.hit_bound F_x {x, z} S₃ B.val 2 4
      (by rw [hxz_card]) h4 hd_xz_B
      (fun A hA => by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (Finset.mem_filter.mp hA).2.1
        · exact (Finset.mem_singleton.mp hw') ▸ hall_Fx_z A hA)
      (fun A hA => by
        intro w hw
        obtain ⟨hwA, hw_xz⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        simp only [Core, Finset.mem_insert, Finset.mem_singleton, not_or]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_xz
        exact ⟨hw_xz.1, fun e => (Finset.mem_filter.mp hA).2.2 (e ▸ hwA), hw_xz.2⟩)
      (fun A hA hd => by
        have heq := hi (Finset.mem_filter.mp hA).1 hBF hd
        exact hxB (heq ▸ (Finset.mem_filter.mp hA).2.1))
    rw [hS₃_card, show m - 3 - 4 = m - 7 by omega] at hb
    omega
  -- Deduce deg(z) ≥ p + |F_out|, hence |F_out| ≤ c
  have hd_Fx_out : Disjoint F_x F_out :=
    Finset.disjoint_left.mpr fun A h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have hsub_z : F_x ∪ F_out ⊆ F.filter (fun A => z ∈ A.val) := by
    intro A hA
    rcases Finset.mem_union.mp hA with hAx | hAo
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAx).1, hall_Fx_z A hAx⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAo).1, hall_out_z A hAo⟩
  have hdeg_z_ge : F_x.card + F_out.card ≤ (F.filter fun A => z ∈ A.val).card := by
    rw [← Finset.card_union_of_disjoint hd_Fx_out]
    exact Finset.card_le_card hsub_z
  have hx_in_eq : (F.filter fun A => x ∈ A.val).card = F_xy.card + F_x.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := F.filter fun A => x ∈ A.val) (fun A => y ∈ A.val)
    simp only [Finset.filter_filter] at h
    exact h.symm
  have hout_le_c : F_out.card ≤ F_xy.card := by
    have hmx := hmax_x z
    omega
  have hl0 : (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card = 0 := hl_zero_of_c hout_le_c
  have hF0_emp : (F.filter fun A => x ∉ A.val ∧ y ∉ A.val) = ∅ := Finset.card_eq_zero.mp hl0
  refine ⟨triTemplate hm12 hm15 Core hCore_card, ?_⟩
  intro A hAF
  change A ∈ Finset.univ.filter fun A => 2 ≤ (A.val ∩ Core).card
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ A, ?_⟩
  by_cases hxA : x ∈ A.val
  · by_cases hyA : y ∈ A.val
    · have hsub : ({x, y} : Finset (Fin m)) ⊆ A.val ∩ Core := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hxA, by simp [Core]⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨hyA, by simp [Core]⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hyx.symm] at hc
    · have hzA : z ∈ A.val := hall_Fx_z A (Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩)
      have hsub : ({x, z} : Finset (Fin m)) ⊆ A.val ∩ Core := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hxA, by simp [Core]⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨hzA, by simp [Core]⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hzx.symm] at hc
  · by_cases hyA : y ∈ A.val
    · have hzA : z ∈ A.val := hall_out_z A (Finset.mem_filter.mpr ⟨hAF, hxA⟩)
      have hsub : ({y, z} : Finset (Fin m)) ⊆ A.val ∩ Core := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hyA, by simp [Core]⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_inter.mpr ⟨hzA, by simp [Core]⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hzy.symm] at hc
    · have hmem : A ∈ F.filter fun A => x ∉ A.val ∧ y ∉ A.val :=
        Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩
      rw [hF0_emp] at hmem
      exact (Finset.notMem_empty A hmem).elim

private def checkGrid (m T hMin C2 C3 q0 p0 : ℕ) (kkL kkQ : ℕ → ℕ) (q l : ℕ) : Bool :=
  let cl := C2 - kkL l
  let pq := C3 - kkQ q
  let lo := max hMin (T - (q + l))
  if m - 3 ≤ q + l ∧ q ≤ pq ∧ lo ≤ pq + cl ∧ lo ≤ 4 * cl ∧ 3 * lo ≤ (m - 1) * cl then
    decide (q0 ≤ q) &&
    decide (p0 ≤ max q (lo - cl)) &&
    decide (l = 0 ∨ cl < q + l)
  else
    true

private theorem checkGrid_extract {m T hMin C2 C3 q0 p0 : ℕ} {kkL kkQ : ℕ → ℕ}
    {c p q l : ℕ}
    (hgrid : checkGrid m T hMin C2 C3 q0 p0 kkL kkQ q l = true)
    (hT : T ≤ c + p + q + l)
    (hmu : m - 3 ≤ q + l)
    (hqp : q ≤ p)
    (hhMin : hMin ≤ c + p)
    (hcodeg : 3 * (c + p) ≤ (m - 1) * c)
    (h4c : c + p ≤ 4 * c)
    (hc_ub : c + kkL l ≤ C2)
    (hp_ub : p + kkQ q ≤ C3) :
    q0 ≤ q ∧ p0 ≤ p ∧ (q + l ≤ c → l = 0) := by
  unfold checkGrid at hgrid
  dsimp only at hgrid
  have hcond : m - 3 ≤ q + l ∧ q ≤ C3 - kkQ q ∧
      max hMin (T - (q + l)) ≤ (C3 - kkQ q) + (C2 - kkL l) ∧
      max hMin (T - (q + l)) ≤ 4 * (C2 - kkL l) ∧
      3 * max hMin (T - (q + l)) ≤ (m - 1) * (C2 - kkL l) := by
    refine ⟨hmu, by omega, by omega, by omega, ?_⟩
    have hcl : c ≤ C2 - kkL l := by omega
    have hmc : (m - 1) * c ≤ (m - 1) * (C2 - kkL l) := Nat.mul_le_mul_left (m - 1) hcl
    omega
  split_ifs at hgrid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrid
  rcases hgrid with ⟨⟨hq0, hp0⟩, hl⟩
  refine ⟨hq0, by omega, fun hqlc => ?_⟩
  rcases hl with rfl | hlt
  · rfl
  · omega

private def checkEq2 (C32 C33 q0 p0 : ℕ) (kkZ1 kkZ2 : ℕ → ℕ) (p d : ℕ) : Bool :=
  if p0 ≤ p ∧ d < p ∧ p ≤ 3 * d then
    decide ((C32 - kkZ1 (p - d)) + (C33 - kkZ2 d) < q0)
  else
    true

private theorem checkEq2_extract {C32 C33 q0 p0 : ℕ} {kkZ1 kkZ2 : ℕ → ℕ}
    {q p d qIn qOut : ℕ}
    (heq2 : checkEq2 C32 C33 q0 p0 kkZ1 kkZ2 p d = true)
    (hq0 : q0 ≤ q) (hp0 : p0 ≤ p) (hd_le : d ≤ p) (hp3d : p ≤ 3 * d)
    (hq_part : qIn + qOut = q)
    (h1 : qIn + kkZ1 (p - d) ≤ C32)
    (h2 : qOut + kkZ2 d ≤ C33) :
    d = p := by
  by_contra hne
  have hlt : d < p := by omega
  unfold checkEq2 at heq2
  split_ifs at heq2 with hif
  · simp only [decide_eq_true_eq] at heq2
    omega
  · exact hif ⟨hp0, hlt, hp3d⟩

-- ============================================================
-- Kernel screens for m = 12, 13, 14, 15
-- ============================================================

private theorem cut12_l : ∀ l : Fin 211, decide (50 ≤ l.val → 36 ≤ kk_10_6_2 l.val) = true := by
  decide +kernel
private theorem cut12_q : ∀ q : Fin 121, decide (86 ≤ q.val → 120 ≤ kk_10_7_3 q.val) = true := by
  decide +kernel
private theorem grid12_ok :
    ∀ q : Fin 86, ∀ l : Fin 50,
      checkGrid 12 111 37 45 120 30 33 kk_10_6_2 kk_10_7_3 q.val l.val = true := by
  decide +kernel
private theorem eq2_12_ok :
    ∀ p : Fin 121, ∀ d : Fin 37,
      checkEq2 36 84 30 33 kk_9_6_2 kk_9_7_3 p.val d.val = true := by
  decide +kernel

private theorem cut13_l : ∀ l : Fin 331, decide (65 ≤ l.val → 45 ≤ kk_11_7_2 l.val) = true := by
  decide +kernel
private theorem cut13_q : ∀ q : Fin 166, decide (110 ≤ q.val → 165 ≤ kk_11_8_3 q.val) = true := by
  decide +kernel
private theorem grid13_ok :
    ∀ q : Fin 110, ∀ l : Fin 65,
      checkGrid 13 138 43 55 165 30 32 kk_11_7_2 kk_11_8_3 q.val l.val = true := by
  decide +kernel
private theorem eq2_13_ok :
    ∀ p : Fin 166, ∀ d : Fin 46,
      checkEq2 45 120 30 32 kk_10_7_2 kk_10_8_3 p.val d.val = true := by
  decide +kernel

private theorem cut14_l : ∀ l : Fin 496, decide (82 ≤ l.val → 55 ≤ kk_12_8_2 l.val) = true := by
  decide +kernel
private theorem cut14_q : ∀ q : Fin 221, decide (137 ≤ q.val → 220 ≤ kk_12_9_3 q.val) = true := by
  decide +kernel
private theorem grid14_ok :
    ∀ q : Fin 137, ∀ l : Fin 82,
      checkGrid 14 168 48 66 220 39 39 kk_12_8_2 kk_12_9_3 q.val l.val = true := by
  decide +kernel
private theorem eq2_14_ok :
    ∀ p : Fin 221, ∀ d : Fin 56,
      checkEq2 55 165 39 39 kk_11_8_2 kk_11_9_3 p.val d.val = true := by
  decide +kernel

private theorem cut15_l : ∀ l : Fin 716, decide (65 ≤ l.val → 65 ≤ kk_13_9_2 l.val) = true := by
  decide +kernel
private theorem cut15_q : ∀ q : Fin 287, decide (167 ≤ q.val → 286 ≤ kk_13_10_3 q.val) = true := by
  decide +kernel
private theorem grid15_ok :
    ∀ q : Fin 167, ∀ l : Fin 65,
      checkGrid 15 201 54 78 286 57 62 kk_13_9_2 kk_13_10_3 q.val l.val = true := by
  decide +kernel
private theorem eq2_15_ok :
    ∀ p : Fin 287, ∀ d : Fin 67,
      checkEq2 66 220 57 62 kk_12_9_2 kk_12_10_3 p.val d.val = true := by
  decide +kernel

/-- Three-edge containment above the large-family threshold.
Every intersecting general 4-family `F` (`Shape.General F`) on `12 ≤ m ≤ 15` points with
`general m - (m - 5) < F.card` can be expanded to a full `EdgeTemplate m` (`F ⊆ T.family`). -/
theorem large_color_in_template {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (F : ColorFamily m) (hi : IsIntersecting F) (hg : K4.Shape.General F)
    (hlarge : K4.Sieve.general m - (m - 5) < F.card) :
    ∃ T : EdgeTemplate m, F ⊆ T.family := by
  obtain ⟨x, y, hyx, hmax_x, hx_in, hx_out, hF_card, hqp, hq_le, hl_le,
    hdeg_x, hcodeg_y, h4c_imp, ⟨𝒜_l, hsz_l, hcard_l, hsh_l⟩, ⟨𝒜_q, hsz_q, hcard_q, hsh_q⟩⟩ :=
    two_point_shadow_full (by omega) F hi
  by_cases hsmall : (F.filter fun A => x ∉ A.val).card ≤ m - 4
  · exact small_eccentric_template hm12 hm15 F hi hlarge x (hg x) hsmall
  · have hmu : m - 3 ≤ (F.filter fun A => x ∉ A.val).card := by omega
    set c := (F.filter fun A => x ∈ A.val ∧ y ∈ A.val).card
    set p := (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card
    set q := (F.filter fun A => x ∉ A.val ∧ y ∈ A.val).card
    set l := (F.filter fun A => x ∉ A.val ∧ y ∉ A.val).card
    have h4c : c + p ≤ 4 * c := h4c_imp (by omega)
    rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl
    · -- m = 12
      change q ≤ 120 at hq_le
      change l ≤ 210 at hl_le
      change c + (Finset.shadow^[4] 𝒜_l).card ≤ 45 at hsh_l
      change p + (Finset.shadow^[4] 𝒜_q).card ≤ 120 at hsh_q
      have hT : 111 ≤ c + p + q + l := by
        have h110 : K4.Sieve.general 12 - (12 - 5) = 110 := by decide
        omega
      have hc_ub : c + kk_10_6_2 l ≤ 45 := by
        have hkk := kk_10_6_2_le 𝒜_l hsz_l; rw [hcard_l] at hkk; omega
      have hp_ub : p + kk_10_7_3 q ≤ 120 := by
        have hkk := kk_10_7_3_le 𝒜_q hsz_q; rw [hcard_q] at hkk; omega
      have hl_lt : l < 50 := by
        have hcut : 50 ≤ l → 36 ≤ kk_10_6_2 l := of_decide_eq_true (cut12_l ⟨l, by omega⟩)
        omega
      have hq_lt : q < 86 := by
        have hcut : 86 ≤ q → 120 ≤ kk_10_7_3 q := of_decide_eq_true (cut12_q ⟨q, by omega⟩)
        omega
      have hg12 : checkGrid 12 111 37 45 120 30 33 kk_10_6_2 kk_10_7_3 q l = true :=
        grid12_ok ⟨q, hq_lt⟩ ⟨l, hl_lt⟩
      obtain ⟨hq0, hp0, hl_zero⟩ := checkGrid_extract hg12
        hT (by omega) hqp (by omega) hcodeg_y h4c hc_ub hp_ub
      obtain ⟨z, hzx, hzy, hd_le_p, hd_le_c2, hp3d⟩ :=
        exists_max_z_in_Fx (by decide) F hi x y hyx (by omega)
      set d := ((F.filter fun A => x ∈ A.val ∧ y ∉ A.val).filter fun A => z ∈ A.val).card
      change d ≤ 36 at hd_le_c2
      obtain ⟨hq_part, ⟨𝒜₁, hsz₁, hcard₁, hle₁⟩, ⟨𝒜₂, hsz₂, hcard₂, hle₂⟩⟩ :=
        three_point_cross_q (by decide) F hi x y z hyx hzx hzy
      change 𝒜₁.card = p - d at hcard₁
      change 𝒜₂.card = d at hcard₂
      change _ + (Finset.shadow^[4] 𝒜₁).card ≤ 36 at hle₁
      change _ + (Finset.shadow^[4] 𝒜₂).card ≤ 84 at hle₂
      have h1 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∈ B.val).card +
          kk_9_6_2 (p - d) ≤ 36 := by
        have hkk := kk_9_6_2_le 𝒜₁ hsz₁; rw [hcard₁] at hkk; omega
      have h2 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∉ B.val).card +
          kk_9_7_3 d ≤ 84 := by
        have hkk := kk_9_7_3_le 𝒜₂ hsz₂; rw [hcard₂] at hkk; omega
      have he12 : checkEq2 36 84 30 33 kk_9_6_2 kk_9_7_3 p d = true :=
        eq2_12_ok ⟨p, by omega⟩ ⟨d, by omega⟩
      have hd_eq : d = p :=
        checkEq2_extract he12 hq0 hp0 hd_le_p hp3d hq_part h1 h2
      have hA4 : (12 - 3).choose 2 - (12 - 7).choose 2 < p := by
        change 26 < p; omega
      exact finish_triangle_of_d_eq_p (by decide) (by decide) F hi x y z hyx hzx hzy hmax_x hd_eq
        hA4 (fun hout_le => hl_zero (by omega))
    · -- m = 13
      change q ≤ 165 at hq_le
      change l ≤ 330 at hl_le
      change c + (Finset.shadow^[5] 𝒜_l).card ≤ 55 at hsh_l
      change p + (Finset.shadow^[5] 𝒜_q).card ≤ 165 at hsh_q
      have hT : 138 ≤ c + p + q + l := by
        have h137 : K4.Sieve.general 13 - (13 - 5) = 137 := by decide
        omega
      have hc_ub : c + kk_11_7_2 l ≤ 55 := by
        have hkk := kk_11_7_2_le 𝒜_l hsz_l; rw [hcard_l] at hkk; omega
      have hp_ub : p + kk_11_8_3 q ≤ 165 := by
        have hkk := kk_11_8_3_le 𝒜_q hsz_q; rw [hcard_q] at hkk; omega
      have hl_lt : l < 65 := by
        have hcut : 65 ≤ l → 45 ≤ kk_11_7_2 l := of_decide_eq_true (cut13_l ⟨l, by omega⟩)
        omega
      have hq_lt : q < 110 := by
        have hcut : 110 ≤ q → 165 ≤ kk_11_8_3 q := of_decide_eq_true (cut13_q ⟨q, by omega⟩)
        omega
      have hg13 : checkGrid 13 138 43 55 165 30 32 kk_11_7_2 kk_11_8_3 q l = true :=
        grid13_ok ⟨q, hq_lt⟩ ⟨l, hl_lt⟩
      obtain ⟨hq0, hp0, hl_zero⟩ := checkGrid_extract hg13
        hT (by omega) hqp (by omega) hcodeg_y h4c hc_ub hp_ub
      obtain ⟨z, hzx, hzy, hd_le_p, hd_le_c2, hp3d⟩ :=
        exists_max_z_in_Fx (by decide) F hi x y hyx (by omega)
      set d := ((F.filter fun A => x ∈ A.val ∧ y ∉ A.val).filter fun A => z ∈ A.val).card
      change d ≤ 45 at hd_le_c2
      obtain ⟨hq_part, ⟨𝒜₁, hsz₁, hcard₁, hle₁⟩, ⟨𝒜₂, hsz₂, hcard₂, hle₂⟩⟩ :=
        three_point_cross_q (by decide) F hi x y z hyx hzx hzy
      change 𝒜₁.card = p - d at hcard₁
      change 𝒜₂.card = d at hcard₂
      change _ + (Finset.shadow^[5] 𝒜₁).card ≤ 45 at hle₁
      change _ + (Finset.shadow^[5] 𝒜₂).card ≤ 120 at hle₂
      have h1 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∈ B.val).card +
          kk_10_7_2 (p - d) ≤ 45 := by
        have hkk := kk_10_7_2_le 𝒜₁ hsz₁; rw [hcard₁] at hkk; omega
      have h2 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∉ B.val).card +
          kk_10_8_3 d ≤ 120 := by
        have hkk := kk_10_8_3_le 𝒜₂ hsz₂; rw [hcard₂] at hkk; omega
      have he13 : checkEq2 45 120 30 32 kk_10_7_2 kk_10_8_3 p d = true :=
        eq2_13_ok ⟨p, by omega⟩ ⟨d, by omega⟩
      have hd_eq : d = p :=
        checkEq2_extract he13 hq0 hp0 hd_le_p hp3d hq_part h1 h2
      have hA4 : (13 - 3).choose 2 - (13 - 7).choose 2 < p := by
        change 30 < p; omega
      exact finish_triangle_of_d_eq_p (by decide) (by decide) F hi x y z hyx hzx hzy hmax_x hd_eq
        hA4 (fun hout_le => hl_zero (by omega))
    · -- m = 14
      change q ≤ 220 at hq_le
      change l ≤ 495 at hl_le
      change c + (Finset.shadow^[6] 𝒜_l).card ≤ 66 at hsh_l
      change p + (Finset.shadow^[6] 𝒜_q).card ≤ 220 at hsh_q
      have hT : 168 ≤ c + p + q + l := by
        have h167 : K4.Sieve.general 14 - (14 - 5) = 167 := by decide
        omega
      have hc_ub : c + kk_12_8_2 l ≤ 66 := by
        have hkk := kk_12_8_2_le 𝒜_l hsz_l; rw [hcard_l] at hkk; omega
      have hp_ub : p + kk_12_9_3 q ≤ 220 := by
        have hkk := kk_12_9_3_le 𝒜_q hsz_q; rw [hcard_q] at hkk; omega
      have hl_lt : l < 82 := by
        have hcut : 82 ≤ l → 55 ≤ kk_12_8_2 l := of_decide_eq_true (cut14_l ⟨l, by omega⟩)
        omega
      have hq_lt : q < 137 := by
        have hcut : 137 ≤ q → 220 ≤ kk_12_9_3 q := of_decide_eq_true (cut14_q ⟨q, by omega⟩)
        omega
      have hg14 : checkGrid 14 168 48 66 220 39 39 kk_12_8_2 kk_12_9_3 q l = true :=
        grid14_ok ⟨q, hq_lt⟩ ⟨l, hl_lt⟩
      obtain ⟨hq0, hp0, hl_zero⟩ := checkGrid_extract hg14
        hT (by omega) hqp (by omega) hcodeg_y h4c hc_ub hp_ub
      obtain ⟨z, hzx, hzy, hd_le_p, hd_le_c2, hp3d⟩ :=
        exists_max_z_in_Fx (by decide) F hi x y hyx (by omega)
      set d := ((F.filter fun A => x ∈ A.val ∧ y ∉ A.val).filter fun A => z ∈ A.val).card
      change d ≤ 55 at hd_le_c2
      obtain ⟨hq_part, ⟨𝒜₁, hsz₁, hcard₁, hle₁⟩, ⟨𝒜₂, hsz₂, hcard₂, hle₂⟩⟩ :=
        three_point_cross_q (by decide) F hi x y z hyx hzx hzy
      change 𝒜₁.card = p - d at hcard₁
      change 𝒜₂.card = d at hcard₂
      change _ + (Finset.shadow^[6] 𝒜₁).card ≤ 55 at hle₁
      change _ + (Finset.shadow^[6] 𝒜₂).card ≤ 165 at hle₂
      have h1 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∈ B.val).card +
          kk_11_8_2 (p - d) ≤ 55 := by
        have hkk := kk_11_8_2_le 𝒜₁ hsz₁; rw [hcard₁] at hkk; omega
      have h2 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∉ B.val).card +
          kk_11_9_3 d ≤ 165 := by
        have hkk := kk_11_9_3_le 𝒜₂ hsz₂; rw [hcard₂] at hkk; omega
      have he14 : checkEq2 55 165 39 39 kk_11_8_2 kk_11_9_3 p d = true :=
        eq2_14_ok ⟨p, by omega⟩ ⟨d, by omega⟩
      have hd_eq : d = p :=
        checkEq2_extract he14 hq0 hp0 hd_le_p hp3d hq_part h1 h2
      have hA4 : (14 - 3).choose 2 - (14 - 7).choose 2 < p := by
        change 34 < p; omega
      exact finish_triangle_of_d_eq_p (by decide) (by decide) F hi x y z hyx hzx hzy hmax_x hd_eq
        hA4 (fun hout_le => hl_zero (by omega))
    · -- m = 15
      change q ≤ 286 at hq_le
      change l ≤ 715 at hl_le
      change c + (Finset.shadow^[7] 𝒜_l).card ≤ 78 at hsh_l
      change p + (Finset.shadow^[7] 𝒜_q).card ≤ 286 at hsh_q
      have hT : 201 ≤ c + p + q + l := by
        have h200 : K4.Sieve.general 15 - (15 - 5) = 200 := by decide
        omega
      have hc_ub : c + kk_13_9_2 l ≤ 78 := by
        have hkk := kk_13_9_2_le 𝒜_l hsz_l; rw [hcard_l] at hkk; omega
      have hp_ub : p + kk_13_10_3 q ≤ 286 := by
        have hkk := kk_13_10_3_le 𝒜_q hsz_q; rw [hcard_q] at hkk; omega
      have hl_lt : l < 65 := by
        have hcut : 65 ≤ l → 65 ≤ kk_13_9_2 l := of_decide_eq_true (cut15_l ⟨l, by omega⟩)
        omega
      have hq_lt : q < 167 := by
        have hcut : 167 ≤ q → 286 ≤ kk_13_10_3 q := of_decide_eq_true (cut15_q ⟨q, by omega⟩)
        omega
      have hg15 : checkGrid 15 201 54 78 286 57 62 kk_13_9_2 kk_13_10_3 q l = true :=
        grid15_ok ⟨q, hq_lt⟩ ⟨l, hl_lt⟩
      obtain ⟨hq0, hp0, hl_zero⟩ := checkGrid_extract hg15
        hT (by omega) hqp (by omega) hcodeg_y h4c hc_ub hp_ub
      obtain ⟨z, hzx, hzy, hd_le_p, hd_le_c2, hp3d⟩ :=
        exists_max_z_in_Fx (by decide) F hi x y hyx (by omega)
      set d := ((F.filter fun A => x ∈ A.val ∧ y ∉ A.val).filter fun A => z ∈ A.val).card
      change d ≤ 66 at hd_le_c2
      obtain ⟨hq_part, ⟨𝒜₁, hsz₁, hcard₁, hle₁⟩, ⟨𝒜₂, hsz₂, hcard₂, hle₂⟩⟩ :=
        three_point_cross_q (by decide) F hi x y z hyx hzx hzy
      change 𝒜₁.card = p - d at hcard₁
      change 𝒜₂.card = d at hcard₂
      change _ + (Finset.shadow^[7] 𝒜₁).card ≤ 66 at hle₁
      change _ + (Finset.shadow^[7] 𝒜₂).card ≤ 220 at hle₂
      have h1 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∈ B.val).card +
          kk_12_9_2 (p - d) ≤ 66 := by
        have hkk := kk_12_9_2_le 𝒜₁ hsz₁; rw [hcard₁] at hkk; omega
      have h2 : ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => z ∉ B.val).card +
          kk_12_10_3 d ≤ 220 := by
        have hkk := kk_12_10_3_le 𝒜₂ hsz₂; rw [hcard₂] at hkk; omega
      have he15 : checkEq2 66 220 57 62 kk_12_9_2 kk_12_10_3 p d = true :=
        eq2_15_ok ⟨p, by omega⟩ ⟨d, by omega⟩
      have hd_eq : d = p :=
        checkEq2_extract he15 hq0 hp0 hd_le_p hp3d hq_part h1 h2
      have hA4 : (15 - 3).choose 2 - (15 - 7).choose 2 < p := by
        change 38 < p; omega
      exact finish_triangle_of_d_eq_p (by decide) (by decide) F hi x y z hyx hzx hzy hmax_x hd_eq
        hA4 (fun hout_le => hl_zero (by omega))

end K4.Double

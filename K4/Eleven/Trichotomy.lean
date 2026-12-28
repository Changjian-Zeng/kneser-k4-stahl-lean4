import K4.Eleven.ShadowBounds

namespace K4.Eleven

/-- The exceptional members outside a center share a pair.
There is a center `x` with at most 7 eccentric members, all sharing a fixed pair `{y, z}` (`y ≠ z`). -/
def PairEccentric (F : ColorFamily 11) : Prop :=
  ∃ (x y z : Fin 11), y ≠ z ∧
    (F.filter fun A => x ∉ A.val).card ≤ 7 ∧
    ∀ B ∈ F, x ∉ B.val → y ∈ B.val ∧ z ∈ B.val

/-- The family lies in a triangle on three points.
Every member of `F` contains at least two elements of a fixed 3-element core `B`. -/
def InTriangle (F : ColorFamily 11) : Prop :=
  ∃ B : Finset (Fin 11), B.card = 3 ∧ ∀ A ∈ F, 2 ≤ (A.val ∩ B).card

/-- Three-point complement-shadow bound on `Fin 11 \ {x, y, z}` (8 points):
splitting `F_x = {A ∈ F : x ∈ A, y ∉ A}` and `F_y = {B ∈ F : x ∉ B, y ∈ B}` by membership of `z`
yields `F_x.card + K_{5,2}(q - u) + K_{6,3}(u) ≤ 84`. -/
private theorem three_point_cross_11 (F : ColorFamily 11) (hi : IsIntersecting F)
    (x y z : Fin 11) (hyx : y ≠ x) (hzx : z ≠ x) (hzy : z ≠ y) :
    let F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
    let F_y := F.filter fun B => x ∉ B.val ∧ y ∈ B.val
    let u := (F_y.filter fun B => z ∈ B.val).card
    F_x.card + kk_8_5_2 (F_y.card - u) + kk_8_6_3 u ≤ 84 := by
  classical
  dsimp only
  set F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_y := F.filter fun B => x ∉ B.val ∧ y ∈ B.val
  set F_xi := F_x.filter fun A => z ∈ A.val
  set F_xo := F_x.filter fun A => z ∉ A.val
  set F_yi := F_y.filter fun B => z ∈ B.val
  set F_yo := F_y.filter fun B => z ∉ B.val
  have hx_part : F_xi.card + F_xo.card = F_x.card :=
    Finset.card_filter_add_card_filter_not (s := F_x) (fun A => z ∈ A.val)
  have hy_part : F_yi.card + F_yo.card = F_y.card :=
    Finset.card_filter_add_card_filter_not (s := F_y) (fun B => z ∈ B.val)
  let T : Finset (Fin 11) := {x, y, z}
  have hT : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
        Finset.card_insert_of_notMem (by simp [hzy.symm]),
        Finset.card_singleton]
  let S₃ := (Finset.univ : Finset (Fin 11)) \ T
  have hS₃ : S₃.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hT]
  have hxz_card : ({x, z} : Finset (Fin 11)).card = 2 := Finset.card_pair hzx.symm
  have hyz_card : ({y, z} : Finset (Fin 11)).card = 2 := Finset.card_pair hzy.symm
  -- 1. F_xi ({x, z} + 2-set in S₃) hits F_yo ({y} + 3-set in S₃)
  have h1 : F_xi.card + kk_8_5_2 F_yo.card ≤ 28 := by
    have hd1 : Disjoint ({x, z} : Finset (Fin 11)) S₃ := by
      refine Finset.disjoint_left.mpr fun w hw hS => (Finset.mem_sdiff.mp hS).2 ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp [T]
      · rw [Finset.mem_singleton.mp hw']; simp [T]
    have hd2 : Disjoint ({y} : Finset (Fin 11)) S₃ := by
      refine Finset.disjoint_singleton_left.mpr fun hS => (Finset.mem_sdiff.mp hS).2 ?_
      simp [T]
    have hd12 : Disjoint ({x, z} : Finset (Fin 11)) {y} := by
      refine Finset.disjoint_singleton_right.mpr ?_
      simp [hyx, hzy.symm]
    obtain ⟨𝒜₁, hsz₁, hcard₁, hle₁⟩ :=
      family_cross_shadow 2 3 F_xi F_yo {x, z} {y} S₃ hS₃ (by decide)
        (by rw [hxz_card]) (by simp) hd1 hd2 hd12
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
        (fun B hB => by
          obtain ⟨hBy, hBz⟩ := Finset.mem_filter.mp hB
          obtain ⟨_, hxB, hyB⟩ := Finset.mem_filter.mp hBy
          refine ⟨Finset.singleton_subset_iff.mpr hyB, ?_⟩
          intro w hw
          obtain ⟨hwB, hwC⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hxB (e ▸ hwB), Finset.notMem_singleton.mp hwC, fun e => hBz (e ▸ hwB)⟩)
        (fun A hA B hB hd => by
          have hAF := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
          have hBF := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
          have heq := hi hAF hBF hd
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
            (heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1))
    have hkk := kk_8_5_2_le 𝒜₁ hsz₁
    rw [hcard₁] at hkk
    have hle₁' : F_xi.card + (Finset.shadow^[3] 𝒜₁).card ≤ 28 := hle₁
    omega
  -- 2. F_xo ({x} + 3-set in S₃) hits F_yi ({y, z} + 2-set in S₃)
  have h2 : F_xo.card + kk_8_6_3 F_yi.card ≤ 56 := by
    have hd1 : Disjoint ({x} : Finset (Fin 11)) S₃ := by
      refine Finset.disjoint_singleton_left.mpr fun hS => (Finset.mem_sdiff.mp hS).2 ?_
      simp [T]
    have hd2 : Disjoint ({y, z} : Finset (Fin 11)) S₃ := by
      refine Finset.disjoint_left.mpr fun w hw hS => (Finset.mem_sdiff.mp hS).2 ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp [T]
      · rw [Finset.mem_singleton.mp hw']; simp [T]
    have hd12 : Disjoint ({x} : Finset (Fin 11)) {y, z} := by
      refine Finset.disjoint_singleton_left.mpr ?_
      simp [hyx.symm, hzx.symm]
    obtain ⟨𝒜₂, hsz₂, hcard₂, hle₂⟩ :=
      family_cross_shadow 3 2 F_xo F_yi {x} {y, z} S₃ hS₃ (by decide)
        (by simp) (by rw [hyz_card]) hd1 hd2 hd12
        (fun A hA => by
          obtain ⟨hAx, hAz⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, hxA, hyA⟩ := Finset.mem_filter.mp hAx
          refine ⟨Finset.singleton_subset_iff.mpr hxA, ?_⟩
          intro w hw
          obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Finset.notMem_singleton.mp hwC, fun e => hyA (e ▸ hwA), fun e => hAz (e ▸ hwA)⟩)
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
        (fun A hA B hB hd => by
          have hAF := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
          have hBF := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
          have heq := hi hAF hBF hd
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
            (heq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1))
    have hkk := kk_8_6_3_le 𝒜₂ hsz₂
    rw [hcard₂] at hkk
    have hle₂' : F_xo.card + (Finset.shadow^[3] 𝒜₂).card ≤ 56 := hle₂
    omega
  have heq_yo : F_yo.card = F_y.card - F_yi.card := by omega
  change F_x.card + kk_8_5_2 (F_y.card - F_yi.card) + kk_8_6_3 F_yi.card ≤ 84
  rw [← heq_yo]
  omega

/-- Pick a maximum-degree point `z ∈ Fin 11 \ {x, y}` for any subfamily `G` whose members
each have 3 points in `Fin 11 \ {x, y}` (`x ≠ y`). By double counting on 9 points, `G.card ≤ 3 * deg_G(z)`. -/
private theorem exists_max_third_point (x y : Fin 11) (hyx : y ≠ x) (G : ColorFamily 11)
    (hG : ∀ A ∈ G, (A.val ∩ ((Finset.univ : Finset (Fin 11)) \ {x, y})).card = 3) :
    ∃ z : Fin 11, z ≠ x ∧ z ≠ y ∧
      (∀ w : Fin 11, w ≠ x → w ≠ y →
        (G.filter fun A => w ∈ A.val).card ≤ (G.filter fun A => z ∈ A.val).card) ∧
      G.card ≤ 3 * (G.filter fun A => z ∈ A.val).card := by
  let S₂ := (Finset.univ : Finset (Fin 11)) \ {x, y}
  have hS₂ : S₂.card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hyx.symm]
  have hne : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let deg : Fin 11 → ℕ := fun w => (G.filter fun A => w ∈ A.val).card
  obtain ⟨z, hzS, hmax⟩ := Finset.exists_max_image S₂ deg hne
  have hz_not : z ∉ ({x, y} : Finset (Fin 11)) := (Finset.mem_sdiff.mp hzS).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
  refine ⟨z, hz_not.1, hz_not.2, fun w hwx hwy => hmax w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by
    simp [hwx, hwy]⟩), ?_⟩
  have hsum : (∑ w ∈ S₂, deg w) = 3 * G.card := by
    calc
      ∑ w ∈ S₂, deg w
        = ∑ w ∈ S₂, ∑ A ∈ G, if w ∈ A.val then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ A ∈ G, ∑ w ∈ S₂, if w ∈ A.val then 1 else 0 := Finset.sum_comm
      _ = ∑ A ∈ G, (A.val ∩ S₂).card := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]
          have hf : S₂.filter (fun w => w ∈ A.val) = A.val ∩ S₂ := by
            ext w; simp [Finset.mem_inter, and_comm]
          rw [hf]
      _ = ∑ _A ∈ G, 3 := Finset.sum_congr rfl fun A hA => hG A hA
      _ = 3 * G.card := by simp [Nat.mul_comm]
  have hle : 3 * G.card ≤ 9 * (G.filter fun A => z ∈ A.val).card := by
    change 3 * G.card ≤ 9 * deg z
    rw [← hsum]
    calc
      ∑ w ∈ S₂, deg w ≤ ∑ _w ∈ S₂, deg z := Finset.sum_le_sum fun w hw => hmax w hw
      _ = 9 * deg z := by simp [hS₂]
  omega

/-- If `F_y` (`≥ 2` sets) has maximum degree `≤ 1` on `Fin 11 \ {x, y}` (9 points),
then two members of `F_y` have disjoint 3-element traces on `Fin 11 \ {x, y}`, forcing
`F_x.card ≤ 84 - (20 + 20 - 1) = 45`. -/
private theorem disjoint_traces_le_45 (F : ColorFamily 11) (hi : IsIntersecting F)
    (x y : Fin 11) (hyx : y ≠ x)
    (h2 : 2 ≤ (F.filter fun B => x ∉ B.val ∧ y ∈ B.val).card)
    (hdeg1 : ∀ w : Fin 11, w ≠ x → w ≠ y →
      ((F.filter fun B => x ∉ B.val ∧ y ∈ B.val).filter fun B => w ∈ B.val).card ≤ 1) :
    (F.filter fun A => x ∈ A.val ∧ y ∉ A.val).card ≤ 45 := by
  classical
  let S₂ := (Finset.univ : Finset (Fin 11)) \ {x, y}
  have hS₂ : S₂.card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hyx.symm]
  set F_x := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_y := F.filter fun B => x ∉ B.val ∧ y ∈ B.val
  obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp (show 1 < F_y.card by omega)
  let T₁ := B₁.val \ {y}
  let T₂ := B₂.val \ {y}
  have hT1_sub : T₁ ⊆ S₂ := by
    intro w hw
    obtain ⟨hwB, hwy⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_, hbx, _⟩ := Finset.mem_filter.mp hB₁
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hbx (e ▸ hwB), Finset.notMem_singleton.mp hwy⟩
  have hT2_sub : T₂ ⊆ S₂ := by
    intro w hw
    obtain ⟨hwB, hwy⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_, hbx, _⟩ := Finset.mem_filter.mp hB₂
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hbx (e ▸ hwB), Finset.notMem_singleton.mp hwy⟩
  have hT1_card : T₁.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hB₁).2.2),
      B₁.property, Finset.card_singleton]
  have hT2_card : T₂.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hB₂).2.2),
      B₂.property, Finset.card_singleton]
  have hT_disj : Disjoint T₁ T₂ := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have hwS := hT1_sub hw1
    have hwnot := (Finset.mem_sdiff.mp hwS).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
    have hub := hdeg1 w hwnot.1 hwnot.2
    have hsub : ({B₁, B₂} : Finset (Vertex 11)) ⊆ F_y.filter (fun B => w ∈ B.val) := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Finset.mem_filter.mpr ⟨hB₁, (Finset.mem_sdiff.mp hw1).1⟩
      · rw [Finset.mem_singleton.mp hB']
        exact Finset.mem_filter.mpr ⟨hB₂, (Finset.mem_sdiff.mp hw2).1⟩
    have hpair : ({B₁, B₂} : Finset (Vertex 11)).card = 2 := Finset.card_pair hBne
    have hle := (Finset.card_le_card hsub).trans hub
    omega
  let M₁ := (S₂ \ T₁).powersetCard 3
  let M₂ := (S₂ \ T₂).powersetCard 3
  have hM1_card : M₁.card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hT1_sub, hS₂, hT1_card]
    decide
  have hM2_card : M₂.card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hT2_sub, hS₂, hT2_card]
    decide
  have hM_inter : M₁ ∩ M₂ = (S₂ \ (T₁ ∪ T₂)).powersetCard 3 := by
    ext W
    simp only [M₁, M₂, Finset.mem_inter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, hc⟩, ⟨h2, _⟩⟩
      refine ⟨?_, hc⟩
      intro w hw
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (h1 hw)).1,
        Finset.notMem_union.mpr ⟨(Finset.mem_sdiff.mp (h1 hw)).2, (Finset.mem_sdiff.mp (h2 hw)).2⟩⟩
    · rintro ⟨hsub, hc⟩
      refine ⟨⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsub hw)).1,
        (Finset.notMem_union.mp (Finset.mem_sdiff.mp (hsub hw)).2).1⟩, hc⟩,
        ⟨fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsub hw)).1,
        (Finset.notMem_union.mp (Finset.mem_sdiff.mp (hsub hw)).2).2⟩, hc⟩⟩
  have hM_inter_card : (M₁ ∩ M₂).card = 1 := by
    rw [hM_inter, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.union_subset hT1_sub hT2_sub),
      Finset.card_union_of_disjoint hT_disj, hS₂, hT1_card, hT2_card]
    decide
  have hM_union_card : (M₁ ∪ M₂).card = 39 := by
    have he := Finset.card_union_add_card_inter M₁ M₂
    omega
  have hM_sub : M₁ ∪ M₂ ⊆ S₂.powersetCard 3 :=
    Finset.union_subset (Finset.powersetCard_mono Finset.sdiff_subset)
      (Finset.powersetCard_mono Finset.sdiff_subset)
  have hFx_inj : F_x.card ≤ (S₂.powersetCard 3 \ (M₁ ∪ M₂)).card := by
    refine Finset.card_le_card_of_injOn (fun A : Vertex 11 => A.val \ {x}) ?_ ?_
    · intro A hA
      obtain ⟨hAF, hxA, hyA⟩ := Finset.mem_filter.mp hA
      have hsubS : A.val \ {x} ⊆ S₂ := by
        intro w hw
        obtain ⟨hwA, hwx⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Finset.notMem_singleton.mp hwx, fun e => hyA (e ▸ hwA)⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubS, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxA),
          A.property, Finset.card_singleton]
      · intro hbad
        rcases Finset.mem_union.mp hbad with hm1 | hm2
        · have hsub1 := (Finset.mem_powersetCard.mp hm1).1
          have hd : Disjoint A.val B₁.val := by
            refine Finset.disjoint_left.mpr fun w hwA hwB => ?_
            by_cases hwx : w = x
            · exact (Finset.mem_filter.mp hB₁).2.1 (hwx ▸ hwB)
            · by_cases hwy : w = y
              · exact hyA (hwy ▸ hwA)
              · exact (Finset.mem_sdiff.mp (hsub1 (Finset.mem_sdiff.mpr ⟨hwA,
                  Finset.notMem_singleton.mpr hwx⟩))).2
                  (Finset.mem_sdiff.mpr ⟨hwB, Finset.notMem_singleton.mpr hwy⟩)
          exact (Finset.mem_filter.mp hB₁).2.1 ((hi hAF (Finset.mem_filter.mp hB₁).1 hd) ▸ hxA)
        · have hsub2 := (Finset.mem_powersetCard.mp hm2).1
          have hd : Disjoint A.val B₂.val := by
            refine Finset.disjoint_left.mpr fun w hwA hwB => ?_
            by_cases hwx : w = x
            · exact (Finset.mem_filter.mp hB₂).2.1 (hwx ▸ hwB)
            · by_cases hwy : w = y
              · exact hyA (hwy ▸ hwA)
              · exact (Finset.mem_sdiff.mp (hsub2 (Finset.mem_sdiff.mpr ⟨hwA,
                  Finset.notMem_singleton.mpr hwx⟩))).2
                  (Finset.mem_sdiff.mpr ⟨hwB, Finset.notMem_singleton.mpr hwy⟩)
          exact (Finset.mem_filter.mp hB₂).2.1 ((hi hAF (Finset.mem_filter.mp hB₂).1 hd) ▸ hxA)
    · intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hA₁).2.1),
          ← Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hA₂).2.1),
          heq]
  rw [Finset.card_sdiff_of_subset hM_sub, Finset.card_powersetCard, hS₂, hM_union_card,
    show Nat.choose 9 3 = 84 by decide] at hFx_inj
  omega

private theorem q_le_28_arith :
    ∀ q : Fin 85, q.val + kk_9_6_3 q.val ≤ 84 → q.val ≤ 28 := by
  decide +kernel

private def cMax11 (l : ℕ) : ℕ := 36 - kk_9_5_2 l
private def pMax11 (l q : ℕ) : ℕ := min (84 - kk_9_6_3 q) ((7 * cMax11 l) / 3)

private def screen89Bool (l q : ℕ) : Bool :=
  !(decide (q ≤ pMax11 l q) &&
    decide (2 ≤ q + l) &&
    decide (2 ≤ pMax11 l q + l) &&
    decide (4 * (cMax11 l + pMax11 l q + q + l) ≤ 11 * (cMax11 l + pMax11 l q)) &&
    decide (89 ≤ cMax11 l + pMax11 l q + q + l)) ||
  ((decide (l = 0) && decide (2 ≤ q) && decide (q ≤ 7)) ||
   (decide (25 ≤ q) && decide (q ≤ 28) &&
    (decide (l = 0) || (decide (18 ≤ l) && decide (l ≤ 21) && decide (cMax11 l ≤ 15)))))

set_option maxHeartbeats 1000000 in
private theorem screen_89_bool :
    ∀ l : Fin 127, ∀ q : Fin 29, screen89Bool l.val q.val = true := by
  decide +kernel

private theorem screen_89_arith (l : Fin 127) (q : Fin 29)
    (h1 : q.val ≤ pMax11 l.val q.val)
    (h2 : 2 ≤ q.val + l.val)
    (h3 : 2 ≤ pMax11 l.val q.val + l.val)
    (h4 : 4 * (cMax11 l.val + pMax11 l.val q.val + q.val + l.val) ≤
      11 * (cMax11 l.val + pMax11 l.val q.val))
    (h5 : 89 ≤ cMax11 l.val + pMax11 l.val q.val + q.val + l.val) :
    (l.val = 0 ∧ 2 ≤ q.val ∧ q.val ≤ 7) ∨
    (25 ≤ q.val ∧ q.val ≤ 28 ∧ (l.val = 0 ∨ (18 ≤ l.val ∧ l.val ≤ 21 ∧ cMax11 l.val ≤ 15))) := by
  have hb := screen_89_bool l q
  unfold screen89Bool at hb
  simp only [h1, h2, h3, h4, h5, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩
  · exact Or.inl ⟨ha, hb, hc⟩
  · rcases hc with h0 | ⟨⟨hd, he⟩, hf⟩
    · exact Or.inr ⟨ha, hb, Or.inl h0⟩
    · exact Or.inr ⟨ha, hb, Or.inr ⟨hd, he, hf⟩⟩

private theorem case1_u_ge_2_arith :
    ∀ q : Fin 8, ∀ u : Fin 8,
      2 ≤ q.val → 2 ≤ u.val → u.val < q.val →
      (53 - q.val) + kk_8_5_2 (q.val - u.val) + kk_8_6_3 u.val ≤ 84 → False := by
  decide +kernel

private theorem case2_d_lt_p_arith :
    ∀ p : Fin 29, ∀ d : Fin 29,
      25 ≤ p.val → p.val ≤ 3 * d.val → d.val < p.val →
      25 + kk_8_5_2 (p.val - d.val) + kk_8_6_3 d.val ≤ 84 → False := by
  decide +kernel

/-- Unconditional 11-point stability trichotomy proved purely from `Finset.kruskal_katona`. -/
theorem trichotomy_11 (F : ColorFamily 11) (hi : IsIntersecting F)
    (hg : K4.Shape.General F) :
    PairEccentric F ∨ InTriangle F ∨ F.card ≤ 88 := by
  classical
  by_cases h88 : F.card ≤ 88
  · exact Or.inr (Or.inr h88)
  have h89 : 89 ≤ F.card := by omega
  obtain ⟨x, y, hyx, hmax_x, hx_in, hx_out, hy_in, hy_out, hF, hqp, hl_le, hdeg, hcodeg,
    ⟨𝒜_l, hsz_l, hcard_l, hsh_l⟩, ⟨𝒜_q, hsz_q, hcard_q, hsh_q⟩⟩ :=
    two_point_shadow (k := 11) (by decide) F hi
  set F_xy := F.filter fun A => x ∈ A.val ∧ y ∈ A.val
  set F_x  := F.filter fun A => x ∈ A.val ∧ y ∉ A.val
  set F_y  := F.filter fun A => x ∉ A.val ∧ y ∈ A.val
  set F_0  := F.filter fun A => x ∉ A.val ∧ y ∉ A.val
  set c := F_xy.card
  set p := F_x.card
  set q := F_y.card
  set l := F_0.card
  have hkkl : kk_9_5_2 l ≤ (Finset.shadow^[3] 𝒜_l).card := by
    rw [← hcard_l]; exact kk_9_5_2_le 𝒜_l hsz_l
  have hkkq : kk_9_6_3 q ≤ (Finset.shadow^[3] 𝒜_q).card := by
    rw [← hcard_q]; exact kk_9_6_3_le 𝒜_q hsz_q
  have hsh_l' : c + (Finset.shadow^[3] 𝒜_l).card ≤ 36 := hsh_l
  have hsh_q' : p + (Finset.shadow^[3] 𝒜_q).card ≤ 84 := hsh_q
  have hl_le' : l ≤ 126 := hl_le
  have hc_ub : c + kk_9_5_2 l ≤ 36 := by omega
  have hp_ub : p + kk_9_6_3 q ≤ 84 := by omega
  have hl_lt : l < 127 := by omega
  have hq_lt85 : q < 85 := by omega
  have hq28 : q ≤ 28 := by
    have hqsum : q + kk_9_6_3 q ≤ 84 := by omega
    exact q_le_28_arith ⟨q, hq_lt85⟩ hqsum
  have hc_le_max : c ≤ cMax11 l := by unfold cMax11; omega
  have hp_le_max : p ≤ pMax11 l q := by unfold pMax11; exact le_min (by omega) (by omega)
  have ha2 : 2 ≤ q + l := by have := hg x; omega
  have hpl2 : 2 ≤ p + l := by have := hg y; omega
  have hpmax_l2 : 2 ≤ pMax11 l q + l := by omega
  have hmax_deg : 4 * (cMax11 l + pMax11 l q + q + l) ≤ 11 * (cMax11 l + pMax11 l q) := by omega
  have hmax_89 : 89 ≤ cMax11 l + pMax11 l q + q + l := by omega
  have hscreen :
      (l = 0 ∧ 2 ≤ q ∧ q ≤ 7) ∨
      (25 ≤ q ∧ q ≤ 28 ∧ (l = 0 ∨ (18 ≤ l ∧ l ≤ 21 ∧ cMax11 l ≤ 15))) :=
    screen_89_arith ⟨l, hl_lt⟩ ⟨q, by omega⟩
      (hqp.trans hp_le_max) ha2 hpmax_l2 hmax_deg hmax_89
  let S₂ := (Finset.univ : Finset (Fin 11)) \ {x, y}
  rcases hscreen with ⟨hl0, hq2, hq7⟩ | ⟨hq25, hq28', hl_branch⟩
  · -- Case I: l = 0, 2 ≤ q ≤ 7 -> PairEccentric F!
    left
    have hp_ge : 53 - q ≤ p := by omega
    have hFy_trace : ∀ B ∈ F_y, (B.val ∩ S₂).card = 3 := by
      intro B hB
      obtain ⟨_, hbx, hby⟩ := Finset.mem_filter.mp hB
      have heq : B.val ∩ S₂ = B.val \ {y} := by
        ext w
        simp only [S₂, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hwB, _, hwy⟩; exact ⟨hwB, hwy⟩
        · rintro ⟨hwB, hwy⟩; exact ⟨hwB, fun e => hbx (e ▸ hwB), hwy⟩
      rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hby),
        B.property, Finset.card_singleton]
    obtain ⟨z, hzx, hzy, hmax_z, hqu⟩ := exists_max_third_point x y hyx F_y hFy_trace
    set u := (F_y.filter fun B => z ∈ B.val).card
    have hu_le_q : u ≤ q := Finset.card_filter_le _ _
    have hu_eq_q : u = q := by
      by_contra hne
      have hu_lt : u < q := by omega
      by_cases hu2 : 2 ≤ u
      · have h3 : p + kk_8_5_2 (q - u) + kk_8_6_3 u ≤ 84 :=
          three_point_cross_11 F hi x y z hyx hzx hzy
        have h3' : (53 - q) + kk_8_5_2 (q - u) + kk_8_6_3 u ≤ 84 := by omega
        exact case1_u_ge_2_arith ⟨q, by omega⟩ ⟨u, by omega⟩ hq2 hu2 hu_lt h3'
      · have hu1 : u ≤ 1 := by omega
        have hq_le3 : q ≤ 3 := by omega
        have hp50 : 50 ≤ p := by omega
        have hp45 : p ≤ 45 := disjoint_traces_le_45 F hi x y hyx hq2
          (fun w hwx hwy => (hmax_z w hwx hwy).trans hu1)
        omega
    refine ⟨x, y, z, hzy.symm, by omega, ?_⟩
    have hall_Fy : F_y.filter (fun B => z ∈ B.val) = F_y :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hF0_empty : F_0 = ∅ := Finset.card_eq_zero.mp hl0
    intro B hBF hbx
    by_cases hby : y ∈ B.val
    · have hBFy : B ∈ F_y := Finset.mem_filter.mpr ⟨hBF, hbx, hby⟩
      rw [← hall_Fy] at hBFy
      exact ⟨hby, (Finset.mem_filter.mp hBFy).2⟩
    · have hBF0 : B ∈ F_0 := Finset.mem_filter.mpr ⟨hBF, hbx, hby⟩
      rw [hF0_empty] at hBF0
      exact (Finset.notMem_empty B hBF0).elim
  · -- Case II: 25 ≤ q ≤ 28 -> InTriangle F!
    right; left
    have hp25 : 25 ≤ p := hq25.trans hqp
    have hp28 : p ≤ 28 := by
      have hkk25 : 56 ≤ kk_9_6_3 q := by
        have : ∀ q' : Fin 29, 25 ≤ q'.val → 56 ≤ kk_9_6_3 q'.val := by decide +kernel
        exact this ⟨q, by omega⟩ hq25
      omega
    have hFx_trace : ∀ A ∈ F_x, (A.val ∩ S₂).card = 3 := by
      intro A hA
      obtain ⟨_, hax, hay⟩ := Finset.mem_filter.mp hA
      have heq : A.val ∩ S₂ = A.val \ {x} := by
        ext w
        simp only [S₂, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hwA, hwx, _⟩; exact ⟨hwA, hwx⟩
        · rintro ⟨hwA, hwx⟩; exact ⟨hwA, hwx, fun e => hay (e ▸ hwA)⟩
      rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hax),
        A.property, Finset.card_singleton]
    obtain ⟨z, hzx, hzy, _, hpd⟩ := exists_max_third_point x y hyx F_x hFx_trace
    set d := (F_x.filter fun A => z ∈ A.val).card
    have hd_le_p : d ≤ p := Finset.card_filter_le _ _
    have hd_eq_p : d = p := by
      by_contra hne
      have hd_lt : d < p := by omega
      -- Swap x and y in three_point_cross_11!
      have h3 := three_point_cross_11 F hi y x z hyx.symm hzy hzx
      have heq_y : (F.filter fun A => y ∈ A.val ∧ x ∉ A.val) = F_y := by
        ext A; simp [F_y, and_comm]
      have heq_x : (F.filter fun B => y ∉ B.val ∧ x ∈ B.val) = F_x := by
        ext B; simp [F_x, and_comm]
      dsimp only at h3
      rw [heq_y, heq_x] at h3
      change q + kk_8_5_2 (p - d) + kk_8_6_3 d ≤ 84 at h3
      have h3' : 25 + kk_8_5_2 (p - d) + kk_8_6_3 d ≤ 84 := by omega
      exact case2_d_lt_p_arith ⟨p, by omega⟩ ⟨d, by omega⟩ hp25 hpd hd_lt h3'
    have hall_Fx : F_x.filter (fun A => z ∈ A.val) = F_x :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hx_sub_z : ∀ A ∈ F_x, z ∈ A.val := by
      intro A hA
      rw [← hall_Fx] at hA
      exact (Finset.mem_filter.mp hA).2
    -- Every member missing x must also contain z (otherwise p ≤ 28 - 6 = 22 < 25)
    have hout_sub_z : ∀ B ∈ F, x ∉ B.val → z ∈ B.val := by
      intro B hBF hbx
      by_contra hbz
      let S₃ := (Finset.univ : Finset (Fin 11)) \ {x, y, z}
      have hT3 : ({x, y, z} : Finset (Fin 11)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
            Finset.card_insert_of_notMem (by simp [hzy.symm]),
            Finset.card_singleton]
      have hS₃ : S₃.card = 8 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hT3]
      have hxz_card : ({x, z} : Finset (Fin 11)).card = 2 := Finset.card_pair hzx.symm
      have hhit := K4.Shape.hit_bound F_x {x, z} S₃ B.val 2 4
        (by rw [hxz_card])
        ((Finset.card_le_card Finset.inter_subset_right).trans B.property.le)
        (by
          refine Finset.disjoint_left.mpr fun w hw hwB => ?_
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hbx hwB
          · exact hbz ((Finset.mem_singleton.mp hw') ▸ hwB))
        (fun A hA => by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact (Finset.mem_filter.mp hA).2.1
          · exact (Finset.mem_singleton.mp hw') ▸ hx_sub_z A hA)
        (fun A hA => by
          intro w hw
          obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwC ⊢
          exact ⟨hwC.1, fun e => (Finset.mem_filter.mp hA).2.2 (e ▸ hwA), hwC.2⟩)
        (fun A hA hd => by
          have heq := hi (Finset.mem_filter.mp hA).1 hBF hd
          exact hbx (heq ▸ (Finset.mem_filter.mp hA).2.1))
      rw [hS₃, show Nat.choose 8 2 - Nat.choose (8 - 4) 2 = 22 by decide] at hhit
      omega
    -- Thus deg(z) ≥ p + q + l, forcing q + l ≤ c, which eliminates l > 0!
    have hdeg_z_ge : p + (q + l) ≤ (F.filter fun A => z ∈ A.val).card := by
      have hsub : F_x ∪ (F.filter fun B => x ∉ B.val) ⊆ F.filter (fun A => z ∈ A.val) := by
        intro A hA
        rcases Finset.mem_union.mp hA with hAx | hAout
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAx).1, hx_sub_z A hAx⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAout).1,
            hout_sub_z A (Finset.mem_filter.mp hAout).1 (Finset.mem_filter.mp hAout).2⟩
      have hdisj : Disjoint F_x (F.filter fun B => x ∉ B.val) :=
        Finset.disjoint_left.mpr fun A h1 h2 =>
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hx_out] at hle
      exact hle
    have hql_le_c : q + l ≤ c := by
      have h := hmax_x z
      omega
    have hl0 : l = 0 := by
      rcases hl_branch with h0 | ⟨hl18, _, hcmax15⟩
      · exact h0
      · omega
    have hF0_empty : F_0 = ∅ := Finset.card_eq_zero.mp hl0
    refine ⟨{x, y, z}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hzx.symm]),
          Finset.card_insert_of_notMem (by simp [hzy.symm]),
          Finset.card_singleton]
    · intro A hAF
      by_cases hax : x ∈ A.val
      · by_cases hay : y ∈ A.val
        · have hsub : ({x, y} : Finset (Fin 11)) ⊆ A.val ∩ {x, y, z} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp [hax]
            · rw [Finset.mem_singleton.mp hw']; simp [hay]
          rw [← Finset.card_pair hyx.symm]
          exact Finset.card_le_card hsub
        · have hAz : z ∈ A.val := hx_sub_z A (Finset.mem_filter.mpr ⟨hAF, hax, hay⟩)
          have hsub : ({x, z} : Finset (Fin 11)) ⊆ A.val ∩ {x, y, z} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp [hax]
            · rw [Finset.mem_singleton.mp hw']; simp [hAz]
          rw [← Finset.card_pair hzx.symm]
          exact Finset.card_le_card hsub
      · by_cases hay : y ∈ A.val
        · have hAz : z ∈ A.val := hout_sub_z A hAF hax
          have hsub : ({y, z} : Finset (Fin 11)) ⊆ A.val ∩ {x, y, z} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp [hay]
            · rw [Finset.mem_singleton.mp hw']; simp [hAz]
          rw [← Finset.card_pair hzy.symm]
          exact Finset.card_le_card hsub
        · have hAF0 : A ∈ F_0 := Finset.mem_filter.mpr ⟨hAF, hax, hay⟩
          rw [hF0_empty] at hAF0
          exact (Finset.notMem_empty A hAF0).elim

end K4.Eleven

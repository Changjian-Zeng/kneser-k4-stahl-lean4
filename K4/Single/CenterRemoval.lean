import K4.Single.FiniteHM
import K4.Single.Transversals
import K4.Eleven.OneWeight

/-!
# Center-Removal Capacity Contradiction & Refutation of `SingleGap`

Remove chosen centers before counting triples on the remaining points.
- For `n = 11`: directly discharged by `K4.Eleven.eleven_one_shortfall` (`3 ≤ shortfall ≤ 2`).
- For `n = 12, 13` (`m = 11, 12`): direct `p`-layer transversal count on `V = Fin n \ {p}` gives
  `2 * C(11, 3) ≤ 6 * 54 + 2` (`330 ≤ 326`) and `2 * C(12, 3) ≤ 7 * 58 + 2` (`440 ≤ 408`).
- For `14 ≤ n ≤ 32` (`13 ≤ m ≤ 31`):
  1. `finite_hm_unconditional` bounds every color class by `hm n`;
  2. any centered `G_c` with `b_c ≥ 2` off-center `p`-layer 3-transversals has total size
     `|F_c| ≤ 9 * (m - 5) + C(m - 1, 2) + 2`, so at most `6` colors have `b_c ≥ 2`, giving
     `∑_{c ∈ C_ctr} b_c ≤ |C_ctr| + 12 ≤ 38`;
  3. deleting `min(|C_ctr|, m - 13)` chosen centers and padding to `|W| = max(13, m - |C_ctr|)`
     yields `2 * C(13, 3) ≤ 8 * 66 + 38 + 2` (`572 ≤ 568`) when `|C_ctr| ≥ m - 13`, and
     `2 * C(w, 3) ≤ (w - 5) * (4w + 10) + 38 + 2` for `14 ≤ w ≤ 31` when `|C_ctr| < m - 13`.
-/

namespace K4.Single

open K4.Stahl K4.Sieve

/-! ## 1. Unique Weight-1 Point & `p`-Layer Demand Inequality -/

/-- Extract the unique weight-1 point `p` when `∑ i, w i = 1` on `Fin n`. -/
theorem unique_weight_one_gen {n : ℕ} (w : PointWeight n) (hw : (∑ i, w i) = 1) :
    ∃ p : Fin n, w p = 1 ∧ (∀ i : Fin n, i ≠ p → w i = 0) ∧
      ∀ A : Vertex n, weightedDemand 1 w A = if p ∈ A.val then 2 else 1 := by
  unfold PointWeight at w
  have hex : ∃ p : Fin n, 1 ≤ w p := by
    by_contra h
    push Not at h
    have hz : ∀ i : Fin n, w i = 0 := fun i => by have := h i; omega
    simp [hz] at hw
  obtain ⟨p, hp1⟩ := hex
  have hple : w p ≤ ∑ i : Fin n, w i :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hwp : w p = 1 := by omega
  have hother : ∀ i : Fin n, i ≠ p → w i = 0 := by
    intro i hip
    have hpair : ({p, i} : Finset (Fin n)).sum w ≤ ∑ j : Fin n, w j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    change (∑ x ∈ ({p, i} : Finset (Fin n)), w x) ≤ ∑ j : Fin n, w j at hpair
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

/-- The `p`-layer 4-subsets whose `p`-trace lies in `W`: `{A : Vertex n | p ∈ A ∧ A \ {p} ⊆ W}`. -/
def pLayerOn {n : ℕ} (p : Fin n) (W : Finset (Fin n)) : ColorFamily n :=
  Finset.univ.filter fun A => p ∈ A.val ∧ A.val.erase p ⊆ W

theorem pLayerOn_mono {n : ℕ} (p : Fin n) {W₁ W₂ : Finset (Fin n)} (hW : W₁ ⊆ W₂) :
    pLayerOn p W₁ ⊆ pLayerOn p W₂ := by
  intro A hA
  obtain ⟨_, hpA, hsub⟩ := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ A, hpA, hsub.trans hW⟩

theorem card_pLayerOn {n : ℕ} (p : Fin n) (W : Finset (Fin n)) (hpW : p ∉ W) :
    (pLayerOn p W).card = W.card.choose 3 := by
  classical
  have hle1 : (pLayerOn p W).card ≤ (W.powersetCard 3).card := by
    refine Finset.card_le_card_of_injOn (fun A : Vertex n => A.val.erase p) ?_ ?_
    · intro A hA
      obtain ⟨_, hpA, hsub⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_powersetCard.mpr ⟨hsub, by rw [Finset.card_erase_of_mem hpA, A.property]⟩
    · intro A₁ h1 A₂ h2 heq
      dsimp only at heq
      apply Subtype.ext
      rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp h2).2.1, heq]
  have hle2 : (W.powersetCard 3).card ≤ (pLayerOn p W).card := by
    let g : {T // T ∈ W.powersetCard 3} → Vertex n := fun T =>
      ⟨insert p T.1, by
        obtain ⟨hTW, hT3⟩ := Finset.mem_powersetCard.mp T.2
        have hpT : p ∉ T.1 := fun h => hpW (hTW h)
        rw [Finset.card_insert_of_notMem hpT, hT3]⟩
    have hg_mem : ∀ T : {T // T ∈ W.powersetCard 3}, g T ∈ pLayerOn p W := by
      intro T
      obtain ⟨hTW, _⟩ := Finset.mem_powersetCard.mp T.2
      have hpT : p ∉ T.1 := fun h => hpW (hTW h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self p T.1, ?_⟩
      rw [Finset.erase_insert hpT]
      exact hTW
    have hg_inj : Set.InjOn g ↑(Finset.univ : Finset {T // T ∈ W.powersetCard 3}) := by
      intro T₁ _ T₂ _ heq
      obtain ⟨h1W, _⟩ := Finset.mem_powersetCard.mp T₁.2
      obtain ⟨h2W, _⟩ := Finset.mem_powersetCard.mp T₂.2
      have hp1 : p ∉ T₁.1 := fun h => hpW (h1W h)
      have hp2 : p ∉ T₂.1 := fun h => hpW (h2W h)
      have hval : insert p T₁.1 = insert p T₂.1 := congrArg Subtype.val heq
      have her := congrArg (fun X => X.erase p) hval
      rw [Finset.erase_insert hp1, Finset.erase_insert hp2] at her
      exact Subtype.ext her
    have hle := Finset.card_le_card_of_injOn g (fun T _ => hg_mem T) hg_inj
    simpa using hle
  rw [← Finset.card_powersetCard]
  exact Nat.le_antisymm hle1 hle2

/-- Fundamental `p`-layer capacity inequality on `W` (`p ∉ W`): every 4-set in `pLayerOn p W`
has demand `2`, so total palette incidences on `pLayerOn p W` plus total shortfall is at least `2 * C(|W|, 3)`. -/
theorem pLayerOn_demand_le {n t : ℕ} (w : PointWeight n) (p : Fin n)
    (hdemand : ∀ A : Vertex n, weightedDemand 1 w A = if p ∈ A.val then 2 else 1)
    (P : PaletteAssignment n t) (W : Finset (Fin n)) (hpW : p ∉ W) :
    2 * W.card.choose 3 ≤
      (∑ c : Fin t, (colorClass P c ∩ pLayerOn p W).card) +
        shortfall (weightedDemand 1 w) P := by
  classical
  have hpt : ∀ A ∈ pLayerOn p W,
      2 ≤ (P A).card + (weightedDemand 1 w A - (P A).card) := by
    intro A hA
    have hpA : p ∈ A.val := (Finset.mem_filter.mp hA).2.1
    have hd2 : weightedDemand 1 w A = 2 := by rw [hdemand A]; simp only [hpA, ↓reduceIte]
    omega
  have hsum_pt : 2 * W.card.choose 3 ≤
      (∑ A ∈ pLayerOn p W, (P A).card) +
        (∑ A ∈ pLayerOn p W, (weightedDemand 1 w A - (P A).card)) := by
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, card_pLayerOn p W hpW] at hs
    simpa [Nat.mul_comm] using hs
  have hshort_le :
      (∑ A ∈ pLayerOn p W, (weightedDemand 1 w A - (P A).card)) ≤
        shortfall (weightedDemand 1 w) P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hinc_eq :
      (∑ A ∈ pLayerOn p W, (P A).card) =
        ∑ c : Fin t, (colorClass P c ∩ pLayerOn p W).card := by
    calc
      (∑ A ∈ pLayerOn p W, (P A).card)
        = ∑ A ∈ pLayerOn p W, ∑ c : Fin t, if c ∈ P A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          have hf : (Finset.univ : Finset (Fin t)).filter (fun c => c ∈ P A) = P A := by
            ext c; simp
          rw [← Finset.card_filter, hf]
      _ = ∑ c : Fin t, ∑ A ∈ pLayerOn p W, if c ∈ P A then 1 else 0 := Finset.sum_comm
      _ = ∑ c : Fin t, (colorClass P c ∩ pLayerOn p W).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext A
          simp [Finset.mem_filter, Finset.mem_inter, mem_colorClass_iff, and_comm]
  omega

/-! ## 2. Per-Color `p`-Layer Transversal & Total Size Bounds -/

/-- For any color `c` and `W ⊆ V = univ.erase p`, `p`-layer members of `F_c` on `W` inject into
3-transversals of `G_c = F_c.filter (p ∉ ·.val)` on `W`. -/
theorem color_pLayer_le_transOn {n t : ℕ} (P : PaletteAssignment n t) (hp : Separated P)
    (p : Fin n) (c : Fin t) (W : Finset (Fin n)) :
    (colorClass P c ∩ pLayerOn p W).card ≤
      (transOn (((colorClass P c).filter fun A => p ∉ A.val).image Subtype.val) W 3).card := by
  classical
  set Fc := colorClass P c
  set Gc := Fc.filter fun A => p ∉ A.val
  have hiF : IsIntersecting Fc := colorClass_isIntersecting P hp c
  refine Finset.card_le_card_of_injOn (fun A : Vertex n => A.val.erase p) ?_ ?_
  · intro A hA
    obtain ⟨hAF, hAp⟩ := Finset.mem_inter.mp hA
    obtain ⟨_, hpA, hsubW⟩ := Finset.mem_filter.mp hAp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hsubW, by rw [Finset.card_erase_of_mem hpA, A.property]⟩, ?_⟩
    intro E hE hd
    obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hBF, hpB⟩ := Finset.mem_filter.mp hBG
    have hAB : A ≠ B := fun eq => hpB (eq ▸ hpA)
    apply hAB
    refine hiF hAF hBF ?_
    change Disjoint A.val B.val
    rw [← Finset.insert_erase hpA]
    exact Finset.disjoint_insert_left.mpr ⟨hpB, hd⟩
  · intro A₁ h1 A₂ h2 heq
    dsimp only at heq
    have hp1 : p ∈ A₁.val := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1
    have hp2 : p ∈ A₂.val := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1
    apply Subtype.ext
    rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]

/-- **Centerless color `p`-layer bound (`≤ 4w + 10`)**: if `G_c` has no common point in
`V = univ.erase p` and `W ⊆ V` has `10 ≤ W.card`, then `(colorClass P c ∩ pLayerOn p W).card ≤ 4 * W.card + 10`. -/
theorem centerless_color_pLayer_le {n t : ℕ} (hn6 : 6 ≤ n)
    (w : PointWeight n) (p : Fin n) (hwp : w p = 1)
    (P : PaletteAssignment n t) (hp : Separated P)
    (c : Fin t) (hctr_p : 1 ≤ outside P c p)
    (hl : shortfall (weightedDemand 1 w) P ≤ 2)
    (hpriv : Private w P)
    (hno_ctr : ∀ x ∈ (Finset.univ : Finset (Fin n)).erase p,
      ∃ B ∈ (colorClass P c).filter (fun A => p ∉ A.val), x ∉ B.val)
    (W : Finset (Fin n)) (hWV : W ⊆ (Finset.univ : Finset (Fin n)).erase p)
    (hw10 : 10 ≤ W.card) :
    (colorClass P c ∩ pLayerOn p W).card ≤ 4 * W.card + 10 := by
  set Fc := colorClass P c
  set Gc := Fc.filter fun A => p ∉ A.val
  let V := (Finset.univ : Finset (Fin n)).erase p
  have hG_ne : Gc.Nonempty := Finset.card_pos.mp (by unfold outside at hctr_p; exact hctr_p)
  have hiG : IsIntersecting Gc := fun A B hA hB hd =>
    colorClass_isIntersecting P hp c (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hd
  have hwit : HasShortPathWitness Gc :=
    hasShortPathWitness_of_private (by omega) w p hwp P hl hpriv c
  have hGV : ∀ B ∈ Gc, B.val ⊆ V := fun B hB z hz =>
    Finset.mem_erase.mpr ⟨fun eq => (Finset.mem_filter.mp hB).2 (eq ▸ hz), Finset.mem_univ z⟩
  exact (color_pLayer_le_transOn P hp p c W).trans
    (centerless_three_transversals_le hn6 Gc hG_ne hiG hwit V hGV hno_ctr W hWV hw10)

/-- The set of `p`-traces `A.val.erase p` of `p`-layer members of `colorClass P c` avoiding `x`. -/
def offCenterTraces {n t : ℕ} (P : PaletteAssignment n t) (p : Fin n) (c : Fin t) (x : Fin n) :
    Finset (Finset (Fin n)) :=
  ((colorClass P c ∩ pLayerOn p ((Finset.univ : Finset (Fin n)).erase p)).filter
    fun A => x ∉ A.val).image fun A => A.val.erase p

theorem offCenterTraces_props {n t : ℕ} (hn6 : 6 ≤ n)
    (w : PointWeight n) (p : Fin n) (hwp : w p = 1)
    (P : PaletteAssignment n t) (hp : Separated P)
    (c : Fin t) (hctr_p : 1 ≤ outside P c p)
    (hl : shortfall (weightedDemand 1 w) P ≤ 2)
    (hpriv : Private w P)
    (x : Fin n) (_hxV : x ∈ (Finset.univ : Finset (Fin n)).erase p)
    (hcenter : ∀ B ∈ (colorClass P c).filter (fun A => p ∉ A.val), x ∈ B.val) :
    (offCenterTraces P p c x).card ≤ 3 ∧
    (∀ T₁ ∈ offCenterTraces P p c x, ∀ T₂ ∈ offCenterTraces P p c x, T₁ ≠ T₂ → Disjoint T₁ T₂) ∧
    (∀ T ∈ offCenterTraces P p c x,
      T.card = 3 ∧ T ⊆ ((Finset.univ : Finset (Fin n)).erase p).erase x ∧
      ∀ B ∈ (colorClass P c).filter (fun A => p ∉ A.val), ¬ Disjoint T B.val) := by
  classical
  set Fc := colorClass P c
  set Gc := Fc.filter fun A => p ∉ A.val
  let V := (Finset.univ : Finset (Fin n)).erase p
  have hiF : IsIntersecting Fc := colorClass_isIntersecting P hp c
  have hG_ne : Gc.Nonempty := Finset.card_pos.mp (by unfold outside at hctr_p; exact hctr_p)
  have hwit : HasShortPathWitness Gc :=
    hasShortPathWitness_of_private (by omega) w p hwp P hl hpriv c
  have hmem_props : ∀ T ∈ offCenterTraces P p c x,
      T.card = 3 ∧ T ⊆ V.erase x ∧ x ∉ T ∧ ∀ B ∈ Gc, ¬ Disjoint T B.val := by
    intro T hT
    obtain ⟨A, hAf, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hA_inter, hxA⟩ := Finset.mem_filter.mp hAf
    obtain ⟨hAF, hAp⟩ := Finset.mem_inter.mp hA_inter
    obtain ⟨_, hpA, hsubV⟩ := Finset.mem_filter.mp hAp
    have hT3 : (A.val.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpA, A.property]
    have hxT : x ∉ A.val.erase p := fun h => hxA (Finset.mem_of_mem_erase h)
    have hsubVx : A.val.erase p ⊆ V.erase x := fun z hz =>
      Finset.mem_erase.mpr ⟨fun eq => hxT (eq ▸ hz), hsubV hz⟩
    refine ⟨hT3, hsubVx, hxT, ?_⟩
    intro B hBG hd
    obtain ⟨hBF, hpB⟩ := Finset.mem_filter.mp hBG
    have hAB : A ≠ B := fun eq => hpB (eq ▸ hpA)
    apply hAB
    refine hiF hAF hBF ?_
    change Disjoint A.val B.val
    rw [← Finset.insert_erase hpA]
    exact Finset.disjoint_insert_left.mpr ⟨hpB, hd⟩
  have h3 := off_center_transversals_card_le_three hn6 Gc hG_ne hwit x hcenter
    (offCenterTraces P p c x) (fun T hT => ⟨(hmem_props T hT).1, (hmem_props T hT).2.2.1, (hmem_props T hT).2.2.2⟩)
  exact ⟨h3.1, h3.2, fun T hT => ⟨(hmem_props T hT).1, (hmem_props T hT).2.1, (hmem_props T hT).2.2.2⟩⟩

/-- When `x ∉ W` (`W ⊆ V`), all `p`-layer members of `colorClass P c` on `W` avoid `x`,
hence inject into `offCenterTraces P p c x`. -/
theorem centered_color_pLayer_deleted_le {n t : ℕ}
    (P : PaletteAssignment n t) (p : Fin n) (c : Fin t) (x : Fin n)
    (hxp : x ≠ p)
    (W : Finset (Fin n)) (hWV : W ⊆ (Finset.univ : Finset (Fin n)).erase p) (hxW : x ∉ W) :
    (colorClass P c ∩ pLayerOn p W).card ≤ (offCenterTraces P p c x).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun A : Vertex n => A.val.erase p) ?_ ?_
  · intro A hA
    obtain ⟨hAF, hApW⟩ := Finset.mem_inter.mp hA
    obtain ⟨_, hpA, hsubW⟩ := Finset.mem_filter.mp hApW
    have hxA : x ∉ A.val := fun hx_in =>
      hxW (hsubW (Finset.mem_erase.mpr ⟨hxp, hx_in⟩))
    refine Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨hAF, pLayerOn_mono p hWV hApW⟩, hxA⟩, rfl⟩
  · intro A₁ h1 A₂ h2 heq
    dsimp only at heq
    have hp1 : p ∈ A₁.val := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1
    have hp2 : p ∈ A₂.val := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1
    apply Subtype.ext
    rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]

/-- For general `W ⊆ V`, `p`-layer members of `colorClass P c` on `W` split into those containing `x`
(`≤ C(|W| - 1, 2)`) and those avoiding `x` (`≤ |offCenterTraces P p c x|`). -/
theorem centered_color_pLayer_general_le {n t : ℕ}
    (P : PaletteAssignment n t) (p : Fin n) (c : Fin t) (x : Fin n)
    (hxp : x ≠ p)
    (W : Finset (Fin n)) (hWV : W ⊆ (Finset.univ : Finset (Fin n)).erase p) :
    (colorClass P c ∩ pLayerOn p W).card ≤
      (W.card - 1).choose 2 + (offCenterTraces P p c x).card := by
  classical
  set S := colorClass P c ∩ pLayerOn p W
  set S_in  := S.filter fun A => x ∈ A.val
  set S_out := S.filter fun A => x ∉ A.val
  have hpart : S_in.card + S_out.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun A => x ∈ A.val)
  have hout_le : S_out.card ≤ (offCenterTraces P p c x).card := by
    refine Finset.card_le_card_of_injOn (fun A : Vertex n => A.val.erase p) ?_ ?_
    · intro A hA
      obtain ⟨hAS, hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAF, hApW⟩ := Finset.mem_inter.mp hAS
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨hAF, pLayerOn_mono p hWV hApW⟩, hxA⟩, rfl⟩
    · intro A₁ h1 A₂ h2 heq
      dsimp only at heq
      have hp1 : p ∈ A₁.val := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2).2.1
      have hp2 : p ∈ A₂.val := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2).2.1
      apply Subtype.ext
      rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]
  have hin_le : S_in.card ≤ (W.card - 1).choose 2 := by
    by_cases hxW : x ∈ W
    · have hWx : (W.erase x).card = W.card - 1 := Finset.card_erase_of_mem hxW
      have hinj : S_in.card ≤ ((W.erase x).powersetCard 2).card := by
        refine Finset.card_le_card_of_injOn (fun A : Vertex n => (A.val.erase p).erase x) ?_ ?_
        · intro A hA
          obtain ⟨hAS, hxA⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, hpA, hsubW⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hAS).2
          have hx_er : x ∈ A.val.erase p := Finset.mem_erase.mpr ⟨hxp, hxA⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hsubW, ?_⟩
          rw [Finset.card_erase_of_mem hx_er, Finset.card_erase_of_mem hpA, A.property]
        · intro A₁ h1 A₂ h2 heq
          dsimp only at heq
          obtain ⟨h1S, hx1⟩ := Finset.mem_filter.mp h1
          obtain ⟨h2S, hx2⟩ := Finset.mem_filter.mp h2
          have hp1 : p ∈ A₁.val := (Finset.mem_filter.mp (Finset.mem_inter.mp h1S).2).2.1
          have hp2 : p ∈ A₂.val := (Finset.mem_filter.mp (Finset.mem_inter.mp h2S).2).2.1
          have hxer1 : x ∈ A₁.val.erase p := Finset.mem_erase.mpr ⟨hxp, hx1⟩
          have hxer2 : x ∈ A₂.val.erase p := Finset.mem_erase.mpr ⟨hxp, hx2⟩
          apply Subtype.ext
          have her_p : A₁.val.erase p = A₂.val.erase p := by
            rw [← Finset.insert_erase hxer1, ← Finset.insert_erase hxer2, heq]
          rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, her_p]
      rw [Finset.card_powersetCard, hWx] at hinj
      exact hinj
    · have hemp : S_in = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun A hAS hxA => hxW ?_
        have hsubW := (Finset.mem_filter.mp (Finset.mem_inter.mp hAS).2).2.2
        exact hsubW (Finset.mem_erase.mpr ⟨hxp, hxA⟩)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  omega

/-- **Two or more disjoint off-center traces reduce the class capacity.**
If `G_c` has common point `x ∈ V` (`|V| = n - 1`, `10 ≤ n`) and `2 ≤ b_c` (`b_c = |offCenterTraces P p c x|`),
then the entire color class `colorClass P c` has size at most
`9 * (n - 6) + (n - 2).choose 2 + 2` (i.e. `9 * (m - 5) + (m - 1).choose 2 + 2` for `m = n - 1`). -/
theorem centered_big_color_card_le {n t : ℕ} (hn10 : 10 ≤ n)
    (w : PointWeight n) (p : Fin n) (hwp : w p = 1)
    (P : PaletteAssignment n t) (hp : Separated P)
    (c : Fin t) (hctr_p : 1 ≤ outside P c p)
    (hl : shortfall (weightedDemand 1 w) P ≤ 2)
    (hpriv : Private w P)
    (x : Fin n) (hxV : x ∈ (Finset.univ : Finset (Fin n)).erase p)
    (hcenter : ∀ B ∈ (colorClass P c).filter (fun A => p ∉ A.val), x ∈ B.val)
    (hbc2 : 2 ≤ (offCenterTraces P p c x).card) :
    (colorClass P c).card ≤ 9 * (n - 6) + (n - 2).choose 2 + 2 := by
  classical
  set Fc := colorClass P c
  set Gc := Fc.filter fun A => p ∉ A.val
  let V := (Finset.univ : Finset (Fin n)).erase p
  have hV_card : V.card = n - 1 := by simp [V]
  have hxp : x ≠ p := (Finset.mem_erase.mp hxV).1
  -- Split Fc into p-containing (Fc ∩ pLayerOn p V) and p-avoiding (Gc)
  have hFc_split : Fc.card = (Fc ∩ pLayerOn p V).card + Gc.card := by
    have hp_part := Finset.card_filter_add_card_filter_not (s := Fc) (fun A => p ∈ A.val)
    have heq_in : Fc.filter (fun A => p ∈ A.val) = Fc ∩ pLayerOn p V := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_inter, pLayerOn, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hAF, hpA⟩ => ⟨hAF, hpA, ?_⟩, fun ⟨hAF, hpA, _⟩ => ⟨hAF, hpA⟩⟩
      intro z hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ z⟩
    rw [heq_in] at hp_part
    change (Fc ∩ pLayerOn p V).card + Gc.card = Fc.card at hp_part
    exact hp_part.symm
  have hp_layer_bd := centered_color_pLayer_general_le P p c x hxp V (Finset.Subset.refl V)
  rw [hV_card, show n - 1 - 1 = n - 2 by omega] at hp_layer_bd
  change (Fc ∩ pLayerOn p V).card ≤ (n - 2).choose 2 + (offCenterTraces P p c x).card at hp_layer_bd
  obtain ⟨hbc_le3, hdisj_B, hprops_B⟩ :=
    offCenterTraces_props (by omega) w p hwp P hp c hctr_p hl hpriv x hxV hcenter
  let U := V.erase x
  have hU_card : U.card = n - 2 := by
    rw [Finset.card_erase_of_mem hxV, hV_card]; omega
  -- Map Gc injectively into 3-subsets S = B.val.erase x ⊆ U hitting every T ∈ offCenterTraces
  let 𝒮 := Gc.image fun B => B.val.erase x
  have hGc_eq_𝒮 : Gc.card = 𝒮.card := by
    symm
    refine Finset.card_image_of_injOn fun B₁ h1 B₂ h2 heq => ?_
    apply Subtype.ext
    rw [← Finset.insert_erase (hcenter B₁ h1), ← Finset.insert_erase (hcenter B₂ h2), heq]
  have h𝒮_props : ∀ S ∈ 𝒮, S.card = 3 ∧ S ⊆ U ∧
      ∀ T ∈ offCenterTraces P p c x, ¬ Disjoint S T := by
    intro S hS
    obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hS
    have hxB : x ∈ B.val := hcenter B hBG
    have hpB : p ∉ B.val := (Finset.mem_filter.mp hBG).2
    refine ⟨by rw [Finset.card_erase_of_mem hxB, B.property], ?_, ?_⟩
    · intro z hz
      obtain ⟨hzx, hzB⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨fun eq => hpB (eq ▸ hzB), Finset.mem_univ z⟩⟩
    · intro T hT hd
      have hTU := (hprops_B T hT).2.1
      have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
      apply (hprops_B T hT).2.2 B hBG
      rw [← Finset.insert_erase hxB]
      exact Finset.disjoint_insert_right.mpr ⟨hxT, hd.symm⟩
  rcases (show (offCenterTraces P p c x).card = 2 ∨ (offCenterTraces P p c x).card = 3 by omega) with hb2 | hb3
  · -- Subcase b_c = 2: 𝒮.card ≤ 9 * ((n - 2) - 6) + 9 + 9 = 9 * (n - 6)
    obtain ⟨T₁, T₂, hne12, hB_eq⟩ := Finset.card_eq_two.mp hb2
    have hT₁_in : T₁ ∈ offCenterTraces P p c x := hB_eq ▸ (by simp)
    have hT₂_in : T₂ ∈ offCenterTraces P p c x := hB_eq ▸ (by simp)
    have hd12 : Disjoint T₁ T₂ := hdisj_B T₁ hT₁_in T₂ hT₂_in hne12
    have hT₁_3 : T₁.card = 3 := (hprops_B T₁ hT₁_in).1
    have hT₂_3 : T₂.card = 3 := (hprops_B T₂ hT₂_in).1
    have hT₁_U : T₁ ⊆ U := (hprops_B T₁ hT₁_in).2.1
    have hT₂_U : T₂ ⊆ U := (hprops_B T₂ hT₂_in).2.1
    let R := U \ (T₁ ∪ T₂)
    have hR_card : R.card = n - 8 := by
      have hsub : T₁ ∪ T₂ ⊆ U := Finset.union_subset hT₁_U hT₂_U
      rw [Finset.card_sdiff_of_subset hsub, hU_card, Finset.card_union_of_disjoint hd12, hT₁_3, hT₂_3]
      omega
    let C111 := ((T₁ ×ˢ T₂) ×ˢ R).image fun q => ({q.1.1, q.1.2, q.2} : Finset (Fin n))
    let C210 := (T₁.powersetCard 2 ×ˢ T₂).image fun q => q.1 ∪ {q.2}
    let C120 := (T₁ ×ˢ T₂.powersetCard 2).image fun q => {q.1} ∪ q.2
    have hC111_le : C111.card ≤ 9 * (n - 8) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_product, hT₁_3, hT₂_3, hR_card]
    have hC210_le : C210.card ≤ 9 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_powersetCard, hT₁_3, hT₂_3]
      decide
    have hC120_le : C120.card ≤ 9 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_powersetCard, hT₁_3, hT₂_3]
      decide
    have h𝒮_sub : 𝒮 ⊆ (C111 ∪ C210) ∪ C120 := by
      intro S hS
      obtain ⟨hS3, hSU, hhitT⟩ := h𝒮_props S hS
      obtain ⟨u₁, hu₁S, hu₁T₁⟩ := Finset.not_disjoint_iff.mp (hhitT T₁ hT₁_in)
      obtain ⟨u₂, hu₂S, hu₂T₂⟩ := Finset.not_disjoint_iff.mp (hhitT T₂ hT₂_in)
      have hs1_pos : 1 ≤ (S ∩ T₁).card := Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨hu₁S, hu₁T₁⟩⟩
      have hs2_pos : 1 ≤ (S ∩ T₂).card := Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨hu₂S, hu₂T₂⟩⟩
      have hd_s12 : Disjoint (S ∩ T₁) (S ∩ T₂) :=
        hd12.mono Finset.inter_subset_right Finset.inter_subset_right
      have hS_part : (S \ (T₁ ∪ T₂)) ∪ ((S ∩ T₁) ∪ (S ∩ T₂)) = S := by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨hzS, _⟩ | ⟨hzS, _⟩ | ⟨hzS, _⟩) <;> exact hzS
        · intro hzS
          by_cases hz1 : z ∈ T₁
          · exact Or.inr (Or.inl ⟨hzS, hz1⟩)
          · by_cases hz2 : z ∈ T₂
            · exact Or.inr (Or.inr ⟨hzS, hz2⟩)
            · refine Or.inl ⟨hzS, ?_⟩
              simp [hz1, hz2]
      have hd_part : Disjoint (S \ (T₁ ∪ T₂)) ((S ∩ T₁) ∪ (S ∩ T₂)) := by
        refine Finset.disjoint_left.mpr fun z hzd hzu => ?_
        have hnot := (Finset.mem_sdiff.mp hzd).2
        rcases Finset.mem_union.mp hzu with h1 | h2
        · exact hnot (Finset.mem_union_left _ (Finset.mem_inter.mp h1).2)
        · exact hnot (Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
      have hcard_part : (S \ (T₁ ∪ T₂)).card + (S ∩ T₁).card + (S ∩ T₂).card = 3 := by
        have hc := congrArg Finset.card hS_part
        rw [Finset.card_union_of_disjoint hd_part, Finset.card_union_of_disjoint hd_s12, hS3] at hc
        omega
      have hcases :
          ((S \ (T₁ ∪ T₂)).card = 1 ∧ (S ∩ T₁).card = 1 ∧ (S ∩ T₂).card = 1) ∨
          ((S \ (T₁ ∪ T₂)).card = 0 ∧ (S ∩ T₁).card = 2 ∧ (S ∩ T₂).card = 1) ∨
          ((S \ (T₁ ∪ T₂)).card = 0 ∧ (S ∩ T₁).card = 1 ∧ (S ∩ T₂).card = 2) := by omega
      rcases hcases with ⟨hr1, ha1, hb1⟩ | ⟨hr0, ha2, hb1⟩ | ⟨hr0, ha1, hb2⟩
      · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hr1
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp ha1
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hb1
        have hr_in : r ∈ S \ (T₁ ∪ T₂) := hr_eq ▸ Finset.mem_singleton_self r
        have ha_in : a ∈ S ∩ T₁ := ha_eq ▸ Finset.mem_singleton_self a
        have hb_in : b ∈ S ∩ T₂ := hb_eq ▸ Finset.mem_singleton_self b
        have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨hSU (Finset.mem_sdiff.mp hr_in).1, (Finset.mem_sdiff.mp hr_in).2⟩
        have hS_eq : S = {a, b, r} := by
          rw [← hS_part, hr_eq, ha_eq, hb_eq]
          ext z; simp [or_left_comm, or_comm]
        rw [hS_eq]
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.mpr ⟨((a, b), r), Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha_in).2, (Finset.mem_inter.mp hb_in).2⟩, hrR⟩, rfl⟩
      · have hr_emp : S \ (T₁ ∪ T₂) = ∅ := Finset.card_eq_zero.mp hr0
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hb1
        have hb_in : b ∈ S ∩ T₂ := hb_eq ▸ Finset.mem_singleton_self b
        have hP1 : S ∩ T₁ ∈ T₁.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ha2⟩
        have hS_eq : S = (S ∩ T₁) ∪ {b} := by
          simpa [hr_emp, hb_eq] using hS_part.symm
        have hmem : (S ∩ T₁) ∪ {b} ∈ (C111 ∪ C210) ∪ C120 := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨(S ∩ T₁, b),
            Finset.mem_product.mpr ⟨hP1, (Finset.mem_inter.mp hb_in).2⟩, rfl⟩
        rwa [← hS_eq] at hmem
      · have hr_emp : S \ (T₁ ∪ T₂) = ∅ := Finset.card_eq_zero.mp hr0
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp ha1
        have ha_in : a ∈ S ∩ T₁ := ha_eq ▸ Finset.mem_singleton_self a
        have hP2 : S ∩ T₂ ∈ T₂.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hb2⟩
        have hS_eq : S = {a} ∪ (S ∩ T₂) := by
          simpa [hr_emp, ha_eq] using hS_part.symm
        have hmem : {a} ∪ (S ∩ T₂) ∈ (C111 ∪ C210) ∪ C120 := by
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨(a, S ∩ T₂),
            Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha_in).2, hP2⟩, rfl⟩
        rwa [← hS_eq] at hmem
    have h𝒮_le : 𝒮.card ≤ 9 * (n - 6) := by
      have h1 := (Finset.card_le_card h𝒮_sub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le C111 C210
      omega
    rw [hb2] at hp_layer_bd
    omega
  · -- Subcase b_c = 3: 𝒮.card ≤ 3 * 3 * 3 = 27, so Fc.card ≤ 27 + C(n-2, 2) + 3 ≤ 9*(n-6) + C(n-2, 2) + 2 (for n ≥ 10)
    obtain ⟨T₁, T₂, T₃, h12, h13, h23, hB_eq⟩ := Finset.card_eq_three.mp hb3
    have hT₁_in : T₁ ∈ offCenterTraces P p c x := hB_eq ▸ (by simp)
    have hT₂_in : T₂ ∈ offCenterTraces P p c x := hB_eq ▸ (by simp)
    have hT₃_in : T₃ ∈ offCenterTraces P p c x := hB_eq ▸ (by simp)
    have hd12 : Disjoint T₁ T₂ := hdisj_B T₁ hT₁_in T₂ hT₂_in h12
    have hd13 : Disjoint T₁ T₃ := hdisj_B T₁ hT₁_in T₃ hT₃_in h13
    have hd23 : Disjoint T₂ T₃ := hdisj_B T₂ hT₂_in T₃ hT₃_in h23
    let Prod3 := ((T₁ ×ˢ T₂) ×ˢ T₃).image fun q => ({q.1.1, q.1.2, q.2} : Finset (Fin n))
    have hProd3_le : Prod3.card ≤ 27 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_product,
          (hprops_B T₁ hT₁_in).1, (hprops_B T₂ hT₂_in).1, (hprops_B T₃ hT₃_in).1]
    have h𝒮_sub : 𝒮 ⊆ Prod3 := by
      intro S hS
      obtain ⟨hS3, _, hhitT⟩ := h𝒮_props S hS
      obtain ⟨u₁, hu₁S, hu₁T₁⟩ := Finset.not_disjoint_iff.mp (hhitT T₁ hT₁_in)
      obtain ⟨u₂, hu₂S, hu₂T₂⟩ := Finset.not_disjoint_iff.mp (hhitT T₂ hT₂_in)
      obtain ⟨u₃, hu₃S, hu₃T₃⟩ := Finset.not_disjoint_iff.mp (hhitT T₃ hT₃_in)
      have hu12 : u₁ ≠ u₂ := fun eq => Finset.disjoint_left.mp hd12 hu₁T₁ (eq ▸ hu₂T₂)
      have hu13 : u₁ ≠ u₃ := fun eq => Finset.disjoint_left.mp hd13 hu₁T₁ (eq ▸ hu₃T₃)
      have hu23 : u₂ ≠ u₃ := fun eq => Finset.disjoint_left.mp hd23 hu₂T₂ (eq ▸ hu₃T₃)
      have hS_eq : S = {u₁, u₂, u₃} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hu₁S
          · exact hu₂S
          · exact hu₃S
        · rw [hS3, Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
      rw [hS_eq]
      exact Finset.mem_image.mpr ⟨((u₁, u₂), u₃),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu₁T₁, hu₂T₂⟩, hu₃T₃⟩, rfl⟩
    have h𝒮_le : 𝒮.card ≤ 27 := (Finset.card_le_card h𝒮_sub).trans hProd3_le
    rw [hb3] at hp_layer_bd
    omega

/-! ## 3. Kernel-Checked Numeric Tables for `14 ≤ n ≤ 32` -/

/-- Upper bound for a centered color with `b_c ≥ 2` on `n` points (`m = n - 1`). -/
def centeredBigBound (n : ℕ) : ℕ :=
  9 * (n - 6) + (n - 2).choose 2 + 2

private theorem centeredBigBound_le_hm_table :
    ∀ k : Fin 19, centeredBigBound (k.val + 14) ≤ hm (k.val + 14) := by
  decide

private theorem seven_big_exceeds_slack_table :
    ∀ k : Fin 19,
      ¬ (demand (k.val + 14) 1 + 7 * (hm (k.val + 14) - centeredBigBound (k.val + 14)) ≤
          (k.val + 14 - 6) * hm (k.val + 14) + 2) := by
  decide

private theorem center_removed_capacity_table :
    ∀ k : Fin 18,
      ¬ (2 * (k.val + 14).choose 3 ≤
          (k.val + 14 - 5) * (4 * (k.val + 14) + 10) + 40) := by
  decide

/-! ## 4. Main Refutation: `¬ K4.Stahl.SingleGap` -/

/-- Unconditional refutation of `K4.Stahl.SingleGap` on `11 ≤ n ≤ 32`. -/
theorem no_single_gap : ¬ K4.Stahl.SingleGap := by
  classical
  rintro ⟨n, w, P, hn11, hn32, hw, hp, hctr, hl, _, hpriv⟩
  -- Shortcut 1: n = 11 is immediately refuted by K4.Eleven.eleven_one_shortfall (3 ≤ shortfall ≤ 2)
  by_cases hn_eq11 : n = 11
  · subst hn_eq11
    have h3 := K4.Eleven.eleven_one_shortfall w hw P hp
    omega
  · have hn12 : 12 ≤ n := by omega
    obtain ⟨p, hwp, _, hdemand⟩ := unique_weight_one_gen w hw
    let V : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase p
    have hpV : p ∉ V := Finset.notMem_erase p Finset.univ
    have hV_card : V.card = n - 1 := by simp [V]
    let G : Fin (n - 6) → ColorFamily n :=
      fun c => (colorClass P c).filter fun A => p ∉ A.val
    let C_ctr : Finset (Fin (n - 6)) :=
      Finset.univ.filter fun c => ∃ x ∈ V, ∀ B ∈ G c, x ∈ B.val
    have hex_xc : ∀ c : Fin (n - 6),
        ∃ x : Fin n, c ∈ C_ctr → x ∈ V ∧ ∀ B ∈ G c, x ∈ B.val := by
      intro c
      by_cases hc : c ∈ C_ctr
      · obtain ⟨x, hxV, hxB⟩ := (Finset.mem_filter.mp hc).2
        exact ⟨x, fun _ => ⟨hxV, hxB⟩⟩
      · exact ⟨p, fun h => (hc h).elim⟩
    obtain ⟨xc, hxc⟩ := Classical.axiomOfChoice hex_xc
    let bc : Fin (n - 6) → ℕ := fun c => (offCenterTraces P p c (xc c)).card
    have hbc_le3 : ∀ c ∈ C_ctr, bc c ≤ 3 := fun c hc =>
      (offCenterTraces_props (by omega) w p hwp P hp c (hctr c p) hl hpriv
        (xc c) (hxc c hc).1 (hxc c hc).2).1
    have hno_ctr_of_notMem : ∀ c : Fin (n - 6), c ∉ C_ctr →
        ∀ x ∈ V, ∃ B ∈ G c, x ∉ B.val := by
      intro c hc x hxV
      by_contra! hall_x
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨x, hxV, hall_x⟩⟩)
    -- Small cases n = 12 (m = 11) and n = 13 (m = 12) directly on W = V
    by_cases hn_le13 : n ≤ 13
    · have hper_c : ∀ c : Fin (n - 6),
          (colorClass P c ∩ pLayerOn p V).card ≤
            max (4 * (n - 1) + 10) ((n - 2).choose 2 + 3) := by
        intro c
        by_cases hc : c ∈ C_ctr
        · have hbd := centered_color_pLayer_general_le P p c (xc c)
            (Finset.mem_erase.mp (hxc c hc).1).1 V (Finset.Subset.refl V)
          rw [hV_card, show n - 1 - 1 = n - 2 by omega] at hbd
          change (colorClass P c ∩ pLayerOn p V).card ≤ (n - 2).choose 2 + bc c at hbd
          have hb3 := hbc_le3 c hc
          exact (hbd.trans (by omega)).trans (le_max_right _ _)
        · have hbd := centerless_color_pLayer_le (by omega) w p hwp P hp c (hctr c p) hl hpriv
            (hno_ctr_of_notMem c hc) V (Finset.Subset.refl V) (by rw [hV_card]; omega)
          rw [hV_card] at hbd
          exact hbd.trans (le_max_left _ _)
      have hdemV := pLayerOn_demand_le w p hdemand P V hpV
      rw [hV_card] at hdemV
      have hsum_le :
          (∑ c : Fin (n - 6), (colorClass P c ∩ pLayerOn p V).card) ≤
            (n - 6) * max (4 * (n - 1) + 10) ((n - 2).choose 2 + 3) := by
        calc
          (∑ c : Fin (n - 6), (colorClass P c ∩ pLayerOn p V).card)
            ≤ ∑ _c : Fin (n - 6), max (4 * (n - 1) + 10) ((n - 2).choose 2 + 3) :=
              Finset.sum_le_sum fun c _ => hper_c c
          _ = (n - 6) * max (4 * (n - 1) + 10) ((n - 2).choose 2 + 3) := by simp
      have hineq :
          2 * (n - 1).choose 3 ≤
            (n - 6) * max (4 * (n - 1) + 10) ((n - 2).choose 2 + 3) + 2 := by omega
      rcases (show n = 12 ∨ n = 13 by omega) with rfl | rfl
      · exact absurd hineq (by decide)
      · exact absurd hineq (by decide)
    · -- Main range: 14 ≤ n ≤ 32 (13 ≤ m ≤ 31)
      have hn14 : 14 ≤ n := by omega
      let k19 : Fin 19 := ⟨n - 14, by omega⟩
      have hk19_eq : k19.val + 14 = n := by dsimp [k19]; omega
      -- Step 1: Every color class satisfies |F_c| ≤ hm n via finite_hm_unconditional
      have hF_hm : ∀ c : Fin (n - 6), (colorClass P c).card ≤ hm n :=
        fun c => finite_hm_unconditional (by omega) (by omega) (colorClass P c)
          (colorClass_isIntersecting P hp c) (hctr c)
      -- Step 2: Colors in C_big := C_ctr.filter (2 ≤ bc ·) satisfy |F_c| ≤ centeredBigBound n
      let C_big : Finset (Fin (n - 6)) := C_ctr.filter fun c => 2 ≤ bc c
      have hbig_le_hm : centeredBigBound n ≤ hm n := by
        have ht := centeredBigBound_le_hm_table k19
        rw [hk19_eq] at ht
        exact ht
      have hF_big : ∀ c ∈ C_big, (colorClass P c).card ≤ centeredBigBound n := by
        intro c hc
        obtain ⟨hc_ctr, hbc2⟩ := Finset.mem_filter.mp hc
        exact centered_big_color_card_le (by omega) w p hwp P hp c (hctr c p) hl hpriv
          (xc c) (hxc c hc_ctr).1 (hxc c hc_ctr).2 hbc2
      have hC_big_le6 : C_big.card ≤ 6 := by
        by_contra! hge7
        have hpt_slack : ∀ c : Fin (n - 6),
            (colorClass P c).card +
              (if c ∈ C_big then hm n - centeredBigBound n else 0) ≤ hm n := by
          intro c
          by_cases hc : c ∈ C_big
          · simp only [hc, ↓reduceIte]
            have h1 := hF_big c hc
            omega
          · simp only [hc, ↓reduceIte, Nat.add_zero]
            exact hF_hm c
        have hsum_slack :
            (∑ c : Fin (n - 6), (colorClass P c).card) +
              C_big.card * (hm n - centeredBigBound n) ≤ (n - 6) * hm n := by
          have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n - 6))))
            (fun c _ => hpt_slack c)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
          have hite :
              (∑ c : Fin (n - 6), if c ∈ C_big then hm n - centeredBigBound n else 0) =
                C_big.card * (hm n - centeredBigBound n) := by
            rw [← Finset.sum_filter]
            have hf : (Finset.univ : Finset (Fin (n - 6))).filter (fun c => c ∈ C_big) = C_big := by
              ext c; simp
            rw [hf]
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          rw [hite] at hs
          simp only [nsmul_eq_mul, Nat.cast_id] at hs
          exact hs
        have htally := K4.Sieve.tally w P
        rw [hw] at htally
        have hmul7 : 7 * (hm n - centeredBigBound n) ≤
            C_big.card * (hm n - centeredBigBound n) :=
          Nat.mul_le_mul_right _ hge7
        have hbad : demand n 1 + 7 * (hm n - centeredBigBound n) ≤
            (n - 6) * hm n + 2 := by omega
        have href := seven_big_exceeds_slack_table k19
        rw [hk19_eq] at href
        exact href hbad
      have hsum_bc_le38 : (∑ c ∈ C_ctr, bc c) ≤ 38 := by
        have hpt_bc : ∀ c ∈ C_ctr, bc c ≤ 1 + (if c ∈ C_big then 2 else 0) := by
          intro c hc
          by_cases hbig : c ∈ C_big
          · simp only [hbig, ↓reduceIte]
            have := hbc_le3 c hc; omega
          · simp only [hbig, ↓reduceIte, Nat.add_zero]
            have hnot2 : ¬ 2 ≤ bc c := fun h2 => hbig (Finset.mem_filter.mpr ⟨hc, h2⟩)
            omega
        have hs := Finset.sum_le_sum hpt_bc
        rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hs
        have hf : C_ctr.filter (fun c => c ∈ C_big) = C_big := by
          ext c
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        rw [hf] at hs
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] at hs
        have hctr_le : C_ctr.card ≤ n - 6 := by
          have h := Finset.card_le_univ C_ctr
          rw [Fintype.card_fin] at h
          exact h
        omega
      -- Step 3: Split on n - 14 ≤ C_ctr.card (i.e. m - 13 ≤ h) vs C_ctr.card < n - 14
      by_cases h_ge : n - 14 ≤ C_ctr.card
      · -- Case 3a: Delete m - 13 = n - 14 chosen centers and pad to |W| = 13
        obtain ⟨S_sel, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h_ge
        let X_del := S_sel.image xc
        have hX_subV : X_del ⊆ V := by
          intro z hz
          obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hz
          exact (hxc c (hS_sub hcS)).1
        have hX_le : X_del.card ≤ n - 14 := Finset.card_image_le.trans hS_card.le
        have hVX_ge13 : 13 ≤ (V \ X_del).card := by
          rw [Finset.card_sdiff_of_subset hX_subV, hV_card]
          omega
        obtain ⟨W, hW_sub, hW13⟩ := Finset.exists_subset_card_eq hVX_ge13
        have hWV : W ⊆ V := hW_sub.trans Finset.sdiff_subset
        have hpW : p ∉ W := fun h => hpV (hWV h)
        -- Pointwise bound across all colors: (if c ∉ S_sel then 66 else 0) + (if c ∈ C_ctr then bc c else 0)
        have hper_c : ∀ c : Fin (n - 6),
            (colorClass P c ∩ pLayerOn p W).card ≤
              (if c ∉ S_sel then 66 else 0) + (if c ∈ C_ctr then bc c else 0) := by
          intro c
          by_cases hcS : c ∈ S_sel
          · have hc_ctr : c ∈ C_ctr := hS_sub hcS
            have hxc_notW : xc c ∉ W := fun h =>
              (Finset.mem_sdiff.mp (hW_sub h)).2 (Finset.mem_image_of_mem xc hcS)
            have hbd := centered_color_pLayer_deleted_le P p c (xc c)
              (Finset.mem_erase.mp (hxc c hc_ctr).1).1 W hWV hxc_notW
            simp only [hcS, not_true_eq_false, ↓reduceIte, hc_ctr, Nat.zero_add]
            exact hbd
          · by_cases hc_ctr : c ∈ C_ctr
            · have hbd := centered_color_pLayer_general_le P p c (xc c)
                (Finset.mem_erase.mp (hxc c hc_ctr).1).1 W hWV
              rw [hW13] at hbd
              have h66 : (13 - 1).choose 2 = 66 := by decide
              rw [h66] at hbd
              simp only [hcS, not_false_eq_true, ↓reduceIte, hc_ctr]
              exact hbd
            · have hbd := centerless_color_pLayer_le (by omega) w p hwp P hp c (hctr c p) hl hpriv
                (hno_ctr_of_notMem c hc_ctr) W hWV (by rw [hW13]; decide)
              rw [hW13] at hbd
              simp only [hcS, not_false_eq_true, ↓reduceIte, hc_ctr, Nat.add_zero]
              omega
        have hsum_all :
            (∑ c : Fin (n - 6), (colorClass P c ∩ pLayerOn p W).card) ≤ 8 * 66 + 38 := by
          have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n - 6))))
            (fun c _ => hper_c c)
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hs
          have hf1 : (Finset.univ : Finset (Fin (n - 6))).filter (fun c => c ∉ S_sel) = S_selᶜ := by
            ext c; simp
          have hf2 : (Finset.univ : Finset (Fin (n - 6))).filter (fun c => c ∈ C_ctr) = C_ctr := by
            ext c; simp
          rw [hf1, hf2] at hs
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hs
          rw [Finset.card_compl, Fintype.card_fin, hS_card,
              show n - 6 - (n - 14) = 8 by omega] at hs
          omega
        have hdemW := pLayerOn_demand_le w p hdemand P W hpW
        rw [hW13, show (13 : ℕ).choose 3 = 286 by decide] at hdemW
        omega
      · -- Case 3b: C_ctr.card < n - 14, delete all centers and pad to |W| = w_sz = (n - 1) - |C_ctr| ∈ [14, 31]
        have h_lt : C_ctr.card < n - 14 := by omega
        let w_sz := (n - 1) - C_ctr.card
        have hw_range : 14 ≤ w_sz ∧ w_sz ≤ 31 := by omega
        let X_del := C_ctr.image xc
        have hX_subV : X_del ⊆ V := by
          intro z hz
          obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hz
          exact (hxc c hcC).1
        have hX_le : X_del.card ≤ C_ctr.card := Finset.card_image_le
        have hVX_ge : w_sz ≤ (V \ X_del).card := by
          rw [Finset.card_sdiff_of_subset hX_subV, hV_card]
          omega
        obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hVX_ge
        have hWV : W ⊆ V := hW_sub.trans Finset.sdiff_subset
        have hpW : p ∉ W := fun h => hpV (hWV h)
        have hper_c : ∀ c : Fin (n - 6),
            (colorClass P c ∩ pLayerOn p W).card ≤
              (if c ∉ C_ctr then 4 * w_sz + 10 else 0) + (if c ∈ C_ctr then bc c else 0) := by
          intro c
          by_cases hc_ctr : c ∈ C_ctr
          · have hxc_notW : xc c ∉ W := fun h =>
              (Finset.mem_sdiff.mp (hW_sub h)).2 (Finset.mem_image_of_mem xc hc_ctr)
            have hbd := centered_color_pLayer_deleted_le P p c (xc c)
              (Finset.mem_erase.mp (hxc c hc_ctr).1).1 W hWV hxc_notW
            simp only [hc_ctr, not_true_eq_false, ↓reduceIte, Nat.zero_add]
            exact hbd
          · have hbd := centerless_color_pLayer_le (by omega) w p hwp P hp c (hctr c p) hl hpriv
              (hno_ctr_of_notMem c hc_ctr) W hWV (by rw [hW_card]; omega)
            rw [hW_card] at hbd
            simp only [hc_ctr, not_false_eq_true, ↓reduceIte, Nat.add_zero]
            exact hbd
        have hsum_all :
            (∑ c : Fin (n - 6), (colorClass P c ∩ pLayerOn p W).card) ≤
              (w_sz - 5) * (4 * w_sz + 10) + 38 := by
          have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n - 6))))
            (fun c _ => hper_c c)
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hs
          have hf1 : (Finset.univ : Finset (Fin (n - 6))).filter (fun c => c ∉ C_ctr) = C_ctrᶜ := by
            ext c; simp
          have hf2 : (Finset.univ : Finset (Fin (n - 6))).filter (fun c => c ∈ C_ctr) = C_ctr := by
            ext c; simp
          rw [hf1, hf2] at hs
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hs
          rw [Finset.card_compl, Fintype.card_fin,
              show n - 6 - C_ctr.card = w_sz - 5 by omega] at hs
          omega
        have hdemW := pLayerOn_demand_le w p hdemand P W hpW
        rw [hW_card] at hdemW
        have hbad : 2 * w_sz.choose 3 ≤ (w_sz - 5) * (4 * w_sz + 10) + 40 := by omega
        let k18 : Fin 18 := ⟨w_sz - 14, by omega⟩
        have hk18_eq : k18.val + 14 = w_sz := by dsimp [k18]; omega
        have href := center_removed_capacity_table k18
        rw [hk18_eq] at href
        exact href hbad

end K4.Single

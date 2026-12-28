import K4.Eleven.StableBoards
import K4.Combinatorics.Averaging
import K4.Weighted.Shortfall

namespace K4.Eleven

/-- Under any circular ordering `σ` of `Fin 11`, every separated 4-color assignment
leaves at least one `σ`-stable 4-subset uncovered. -/
theorem sg11_uncolorable (σ : Equiv.Perm (Fin 11))
    (P : PaletteAssignment 11 4) (hp : Separated P) :
    ∃ A : Vertex 11, K4.Stahl.Stable σ A ∧ P A = ∅ := by
  by_contra! hcov
  let vσ : Fin 55 → Vertex 11 := fun i => relabel σ.symm (svert i)
  have hst : ∀ i : Fin 55, K4.Stahl.Stable σ (vσ i) := by
    intro i x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have hs := svert_stable i x' hx' y' hy'
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply, Equiv.refl_apply] at hs ⊢
    exact hs
  have hne : ∀ i : Fin 55, (P (vσ i)).Nonempty :=
    fun i => hcov (vσ i) (hst i)
  let f : Fin 55 → Fin 4 := fun i => (P (vσ i)).min' (hne i)
  have hmem : ∀ i : Fin 55, f i ∈ P (vσ i) := fun i => Finset.min'_mem _ _
  apply noFourSG11 f
  intro i j hadj heq
  have hadj' : KneserAdj (vσ i) (vσ j) := (relabel_adj σ.symm).mpr hadj
  exact Finset.disjoint_left.mp (hp hadj') (hmem i) (heq ▸ hmem j)

/-- Averaging `sg11_uncolorable` over all circular orderings yields at least `330 / 55 = 6`
uncovered 4-subsets for any 4 intersecting families on 11 points. -/
theorem eleven_zero_shortfall (P : PaletteAssignment 11 4) (hp : Separated P) :
    6 ≤ shortfall (fun _ => 1) P := by
  have main := average_template svert (fun A => 1 - (P A).card) 1 (by
    intro σ
    let Pσ : PaletteAssignment 11 4 := fun B => P (relabel σ B)
    have hpσ : Separated Pσ := fun _ _ h => hp ((relabel_adj σ).mpr h)
    have hex : ∃ i : Fin 55, 1 ≤ 1 - (P (relabel σ (svert i))).card := by
      by_contra! hzero
      have hne : ∀ i : Fin 55, (Pσ (svert i)).Nonempty := by
        intro i
        have hz := hzero i
        exact Finset.card_pos.mp (by dsimp [Pσ]; omega)
      let f : Fin 55 → Fin 4 := fun i => (Pσ (svert i)).min' (hne i)
      have hmem : ∀ i : Fin 55, f i ∈ Pσ (svert i) := fun i => Finset.min'_mem _ _
      apply noFourSG11 f
      intro i j hadj heq
      exact Finset.disjoint_left.mp (hpσ hadj) (hmem i) (heq ▸ hmem j)
    obtain ⟨i, hi⟩ := hex
    exact hi.trans (Finset.single_le_sum
      (f := fun j : Fin 55 => 1 - (P (relabel σ (svert j))).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  rw [show Nat.choose 11 4 = 330 by decide, Fintype.card_fin] at main
  unfold shortfall
  dsimp only
  omega

theorem eleven_low_zero (w : PointWeight 11) (P : PaletteAssignment 11 4)
    (hp : Separated P) :
    6 ≤ shortfall (weightedDemand 1 w) P := by
  refine (eleven_zero_shortfall P hp).trans ?_
  unfold shortfall weightedDemand
  exact Finset.sum_le_sum fun A _ => Nat.sub_le_sub_right (Nat.le_add_right _ _) _

/-- Given a fixed pair `{y, z}` (`y ≠ z`) and two 4-subsets `M₁, M₂` on `Fin 11`,
there is a circular ordering `σ` placing `y, z` consecutively (`(σ y).val + 1 = (σ z).val`)
while also making both `M₁` and `M₂` unstable. -/
theorem pair_and_two_order (y z : Fin 11) (hyz : y ≠ z) (M₁ M₂ : Vertex 11) :
    ∃ σ : Equiv.Perm (Fin 11),
      (σ y).val + 1 = (σ z).val ∧ ¬ K4.Stahl.Stable σ M₁ ∧ ¬ K4.Stahl.Stable σ M₂ := by
  have hpair_card : ({y, z} : Finset (Fin 11)).card = 2 := Finset.card_pair hyz
  have hM1_diff : 2 ≤ (M₁.val \ {y, z}).card := by
    have he := Finset.card_sdiff_add_card_inter M₁.val {y, z}
    have hi : (M₁.val ∩ {y, z}).card ≤ ({y, z} : Finset (Fin 11)).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [M₁.property] at he
    rw [hpair_card] at hi
    omega
  obtain ⟨X, hX, hX2⟩ := Finset.exists_subset_card_eq hM1_diff
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX2
  obtain ⟨haM1, hayz⟩ := Finset.mem_sdiff.mp (hX (by simp : a ∈ ({a, b} : Finset (Fin 11))))
  obtain ⟨hbM1, hbyz⟩ := Finset.mem_sdiff.mp (hX (by simp : b ∈ ({a, b} : Finset (Fin 11))))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hayz hbyz
  by_cases hyz_sub : ({y, z} : Finset (Fin 11)) ⊆ M₂.val
  · let p0 : Fin 11 := 0
    let p1 : Fin 11 := 1
    let p2 : Fin 11 := 2
    let p3 : Fin 11 := 3
    let s1 := K4.Stahl.place (Equiv.refl _) y p0
    let s2 := K4.Stahl.place s1 z p1
    let s3 := K4.Stahl.place s2 a p2
    let s4 := K4.Stahl.place s3 b p3
    have ey : s4 y = p0 := K4.Stahl.fixed s3 b p3 y p0
      (K4.Stahl.fixed s2 a p2 y p0
        (K4.Stahl.fixed s1 z p1 y p0 (K4.Stahl.placed _ _ _) hyz (by decide))
        (Ne.symm hayz.1) (by decide))
      (Ne.symm hbyz.1) (by decide)
    have ez : s4 z = p1 := K4.Stahl.fixed s3 b p3 z p1
      (K4.Stahl.fixed s2 a p2 z p1 (K4.Stahl.placed _ _ _) (Ne.symm hayz.2) (by decide))
      (Ne.symm hbyz.2) (by decide)
    have ea : s4 a = p2 := K4.Stahl.fixed s3 b p3 a p2 (K4.Stahl.placed _ _ _) hab (by decide)
    have eb : s4 b = p3 := K4.Stahl.placed _ _ _
    refine ⟨s4, by rw [ey, ez]; rfl, ?_, ?_⟩
    · exact fun h => (h a haM1 b hbM1).1 (by rw [ea, eb]; rfl)
    · exact fun h => (h y (hyz_sub (by simp : y ∈ ({y, z} : Finset (Fin 11))))
        z (hyz_sub (by simp : z ∈ ({y, z} : Finset (Fin 11))))).1 (by rw [ey, ez]; rfl)
  · by_cases hab_sub : ({a, b} : Finset (Fin 11)) ⊆ M₂.val
    · let p0 : Fin 11 := 0
      let p1 : Fin 11 := 1
      let p2 : Fin 11 := 2
      let p3 : Fin 11 := 3
      let s1 := K4.Stahl.place (Equiv.refl _) y p0
      let s2 := K4.Stahl.place s1 z p1
      let s3 := K4.Stahl.place s2 a p2
      let s4 := K4.Stahl.place s3 b p3
      have ey : s4 y = p0 := K4.Stahl.fixed s3 b p3 y p0
        (K4.Stahl.fixed s2 a p2 y p0
          (K4.Stahl.fixed s1 z p1 y p0 (K4.Stahl.placed _ _ _) hyz (by decide))
          (Ne.symm hayz.1) (by decide))
        (Ne.symm hbyz.1) (by decide)
      have ez : s4 z = p1 := K4.Stahl.fixed s3 b p3 z p1
        (K4.Stahl.fixed s2 a p2 z p1 (K4.Stahl.placed _ _ _) (Ne.symm hayz.2) (by decide))
        (Ne.symm hbyz.2) (by decide)
      have ea : s4 a = p2 := K4.Stahl.fixed s3 b p3 a p2 (K4.Stahl.placed _ _ _) hab (by decide)
      have eb : s4 b = p3 := K4.Stahl.placed _ _ _
      refine ⟨s4, by rw [ey, ez]; rfl, ?_, ?_⟩
      · exact fun h => (h a haM1 b hbM1).1 (by rw [ea, eb]; rfl)
      · exact fun h => (h a (hab_sub (by simp : a ∈ ({a, b} : Finset (Fin 11))))
          b (hab_sub (by simp : b ∈ ({a, b} : Finset (Fin 11))))).1 (by rw [ea, eb]; rfl)
    · let U : Finset (Fin 11) := {y, z} ∪ {a, b}
      have hi1 : (M₂.val ∩ {y, z}).card ≤ 1 := by
        have hlt : (M₂.val ∩ {y, z}).card < ({y, z} : Finset (Fin 11)).card :=
          Finset.card_lt_card ⟨Finset.inter_subset_right,
            fun hs => hyz_sub (hs.trans Finset.inter_subset_left)⟩
        omega
      have hi2 : (M₂.val ∩ {a, b}).card ≤ 1 := by
        have hab_card : ({a, b} : Finset (Fin 11)).card = 2 := Finset.card_pair hab
        have hlt : (M₂.val ∩ {a, b}).card < ({a, b} : Finset (Fin 11)).card :=
          Finset.card_lt_card ⟨Finset.inter_subset_right,
            fun hs => hab_sub (hs.trans Finset.inter_subset_left)⟩
        omega
      have hiU : (M₂.val ∩ U).card ≤ 2 := by
        unfold U
        rw [Finset.inter_union_distrib_left]
        exact (Finset.card_union_le _ _).trans (by omega)
      have hM2_diff : 2 ≤ (M₂.val \ U).card := by
        have he := Finset.card_sdiff_add_card_inter M₂.val U
        rw [M₂.property] at he
        omega
      obtain ⟨Y, hY, hY2⟩ := Finset.exists_subset_card_eq hM2_diff
      obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hY2
      obtain ⟨hcM2, hcU⟩ := Finset.mem_sdiff.mp (hY (by simp : c ∈ ({c, d} : Finset (Fin 11))))
      obtain ⟨hdM2, hdU⟩ := Finset.mem_sdiff.mp (hY (by simp : d ∈ ({c, d} : Finset (Fin 11))))
      simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hcU hdU
      let p0 : Fin 11 := 0
      let p1 : Fin 11 := 1
      let p2 : Fin 11 := 2
      let p3 : Fin 11 := 3
      let p4 : Fin 11 := 4
      let p5 : Fin 11 := 5
      let s1 := K4.Stahl.place (Equiv.refl _) y p0
      let s2 := K4.Stahl.place s1 z p1
      let s3 := K4.Stahl.place s2 a p2
      let s4 := K4.Stahl.place s3 b p3
      let s5 := K4.Stahl.place s4 c p4
      let s6 := K4.Stahl.place s5 d p5
      have ey4 : s4 y = p0 := K4.Stahl.fixed s3 b p3 y p0
        (K4.Stahl.fixed s2 a p2 y p0
          (K4.Stahl.fixed s1 z p1 y p0 (K4.Stahl.placed _ _ _) hyz (by decide))
          (Ne.symm hayz.1) (by decide))
        (Ne.symm hbyz.1) (by decide)
      have ez4 : s4 z = p1 := K4.Stahl.fixed s3 b p3 z p1
        (K4.Stahl.fixed s2 a p2 z p1 (K4.Stahl.placed _ _ _) (Ne.symm hayz.2) (by decide))
        (Ne.symm hbyz.2) (by decide)
      have ea4 : s4 a = p2 := K4.Stahl.fixed s3 b p3 a p2 (K4.Stahl.placed _ _ _) hab (by decide)
      have eb4 : s4 b = p3 := K4.Stahl.placed _ _ _
      have ey : s6 y = p0 := K4.Stahl.fixed s5 d p5 y p0
        (K4.Stahl.fixed s4 c p4 y p0 ey4 (Ne.symm hcU.1.1) (by decide))
        (Ne.symm hdU.1.1) (by decide)
      have ez : s6 z = p1 := K4.Stahl.fixed s5 d p5 z p1
        (K4.Stahl.fixed s4 c p4 z p1 ez4 (Ne.symm hcU.1.2) (by decide))
        (Ne.symm hdU.1.2) (by decide)
      have ea : s6 a = p2 := K4.Stahl.fixed s5 d p5 a p2
        (K4.Stahl.fixed s4 c p4 a p2 ea4 (Ne.symm hcU.2.1) (by decide))
        (Ne.symm hdU.2.1) (by decide)
      have eb : s6 b = p3 := K4.Stahl.fixed s5 d p5 b p3
        (K4.Stahl.fixed s4 c p4 b p3 eb4 (Ne.symm hcU.2.2) (by decide))
        (Ne.symm hdU.2.2) (by decide)
      have ec : s6 c = p4 := K4.Stahl.fixed s5 d p5 c p4 (K4.Stahl.placed _ _ _) hcd (by decide)
      have ed : s6 d = p5 := K4.Stahl.placed _ _ _
      refine ⟨s6, by rw [ey, ez]; rfl, ?_, ?_⟩
      · exact fun h => (h a haM1 b hbM1).1 (by rw [ea, eb]; rfl)
      · exact fun h => (h c hcM2 d hdM2).1 (by rw [ec, ed]; rfl)

theorem pair_and_avoid_two (y z : Fin 11) (hyz : y ≠ z)
    (D : ColorFamily 11) (hD : D.card ≤ 2) :
    ∃ σ : Equiv.Perm (Fin 11), (σ y).val + 1 = (σ z).val ∧ K4.Stahl.Avoids σ D := by
  have arb : Vertex 11 := ⟨{0, 1, 2, 3}, by decide⟩
  rcases (show D.card = 0 ∨ D.card = 1 ∨ D.card = 2 by omega) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    obtain ⟨σ, hyz', _, _⟩ := pair_and_two_order y z hyz arb arb
    exact ⟨σ, hyz', fun A hA => (Finset.notMem_empty A hA).elim⟩
  · obtain ⟨M₁, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨σ, hyz', hM1, _⟩ := pair_and_two_order y z hyz M₁ M₁
    refine ⟨σ, hyz', ?_⟩
    intro A hA
    rw [Finset.mem_singleton.mp hA]
    exact hM1
  · obtain ⟨M₁, M₂, _, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨σ, hyz', hM1, hM2⟩ := pair_and_two_order y z hyz M₁ M₂
    refine ⟨σ, hyz', ?_⟩
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA2
    · exact hM1
    · rw [Finset.mem_singleton.mp hA2]
      exact hM2

end K4.Eleven

import K4.Single.ShortPaths

/-!
# `4w + 10` Upper Bound on 3-Transversals of Centerless `G_c`

The order condition rules out disjoint transversal pairs. The four remaining
possibilities are no pair, a single edge, a triangle, and a star with at least two edges.
For any nonempty intersecting 4-family `G` supported on `V` (`6 ≤ n`), having no common point
in `V` and satisfying `HasShortPathWitness G`, and any subset `W ⊆ V` of size `w = W.card ≥ 10`,
the number of 3-subsets `T ⊆ W` hitting every member of `G` is at most `4 * w + 10`.
-/

namespace K4.Single

open K4.Stahl K4.Sieve

private theorem card_inter_pos_of_not_disjoint {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : ¬ Disjoint s t) : 1 ≤ (s ∩ t).card := by
  obtain ⟨a, has, hat⟩ := Finset.not_disjoint_iff.mp h
  exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨has, hat⟩⟩

private theorem disjoint_empty_left' {α : Type*} (s : Finset α) : Disjoint (∅ : Finset α) s :=
  Finset.disjoint_left.mpr fun _ h => (Finset.notMem_empty _ h).elim

private theorem ne_of_disjoint_mem {α : Type*} {s t : Finset α} (hd : Disjoint s t)
    {a b : α} (ha : a ∈ s) (hb : b ∈ t) : a ≠ b :=
  fun eq => Finset.disjoint_left.mp hd ha (eq ▸ hb)

/-! ## 1. Tree-Branching Transversal Bound & Double-Counting Lemma -/

/-- `s`-element subsets of `U` that intersect every member of `ℋ`. -/
def transOn {n : ℕ} (ℋ : Finset (Finset (Fin n))) (U : Finset (Fin n)) (s : ℕ) :
    Finset (Finset (Fin n)) :=
  (U.powersetCard s).filter fun T => ∀ E ∈ ℋ, ¬ Disjoint T E

theorem transOn_mono_ground {n : ℕ} (ℋ : Finset (Finset (Fin n)))
    {U₁ U₂ : Finset (Fin n)} (hU : U₁ ⊆ U₂) (s : ℕ) :
    transOn ℋ U₁ s ⊆ transOn ℋ U₂ s := by
  intro T hT
  obtain ⟨hTU, hhit⟩ := Finset.mem_filter.mp hT
  exact Finset.mem_filter.mpr ⟨Finset.powersetCard_mono hU hTU, hhit⟩

/-- One step of unhit-witness branching: every `(r + 1)`-transversal of `ℋ` in `U` must pick
some `u ∈ E₀ ∩ U` (`E₀ ∈ ℋ`) and extend by an `r`-transversal of `ℋ.filter (u ∉ ·)` in `U.erase u`. -/
theorem transOn_step {n : ℕ} (ℋ : Finset (Finset (Fin n))) (U : Finset (Fin n)) (r : ℕ)
    {E₀ : Finset (Fin n)} (hE₀ : E₀ ∈ ℋ) :
    (transOn ℋ U (r + 1)).card ≤
      ∑ u ∈ E₀ ∩ U, (transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r).card := by
  classical
  let Target := (E₀ ∩ U).sigma fun u => transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r
  have hT_card : Target.card =
      ∑ u ∈ E₀ ∩ U, (transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r).card :=
    Finset.card_sigma _ _
  rw [← hT_card]
  have hhit0 : ∀ T ∈ transOn ℋ U (r + 1), (T ∩ (E₀ ∩ U)).Nonempty := by
    intro T hT
    obtain ⟨hTU, hhit⟩ := Finset.mem_filter.mp hT
    have hsubU : T ⊆ U := (Finset.mem_powersetCard.mp hTU).1
    obtain ⟨u, huT, huE⟩ := Finset.not_disjoint_iff.mp (hhit E₀ hE₀)
    exact ⟨u, Finset.mem_inter.mpr ⟨huT, Finset.mem_inter.mpr ⟨huE, hsubU huT⟩⟩⟩
  let f : {T // T ∈ transOn ℋ U (r + 1)} → Σ _u : Fin n, Finset (Fin n) := fun T =>
    let u := (T.1 ∩ (E₀ ∩ U)).min' (hhit0 T.1 T.2)
    ⟨u, T.1.erase u⟩
  have hf_mem : ∀ T : {T // T ∈ transOn ℋ U (r + 1)}, f T ∈ Target := by
    intro T
    let u := (T.1 ∩ (E₀ ∩ U)).min' (hhit0 T.1 T.2)
    have hu_in : u ∈ T.1 ∩ (E₀ ∩ U) := Finset.min'_mem _ _
    obtain ⟨huT, huEU⟩ := Finset.mem_inter.mp hu_in
    obtain ⟨hTU, hhit⟩ := Finset.mem_filter.mp T.2
    obtain ⟨hsubU, hcard⟩ := Finset.mem_powersetCard.mp hTU
    refine Finset.mem_sigma.mpr ⟨huEU, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem huT, hcard]; omega⟩
      intro z hz
      obtain ⟨hzu, hzT⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨hzu, hsubU hzT⟩
    · intro E hEf hd
      obtain ⟨hEℋ, huE_not⟩ := Finset.mem_filter.mp hEf
      apply hhit E hEℋ
      rw [← Finset.insert_erase huT]
      exact Finset.disjoint_insert_left.mpr ⟨huE_not, hd⟩
  have hf_inj : Set.InjOn f ↑(Finset.univ : Finset {T // T ∈ transOn ℋ U (r + 1)}) := by
    intro T₁ _ T₂ _ heq
    have hu_eq : (f T₁).1 = (f T₂).1 := congrArg Sigma.fst heq
    have her_eq : (f T₁).2 = (f T₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hu1 : (f T₁).1 ∈ T₁.1 :=
      (Finset.mem_inter.mp (Finset.min'_mem (T₁.1 ∩ (E₀ ∩ U)) (hhit0 T₁.1 T₁.2))).1
    have hu2 : (f T₂).1 ∈ T₂.1 :=
      (Finset.mem_inter.mp (Finset.min'_mem (T₂.1 ∩ (E₀ ∩ U)) (hhit0 T₂.1 T₂.2))).1
    apply Subtype.ext
    change T₁.1.erase (f T₁).1 = T₂.1.erase (f T₂).1 at her_eq
    rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, her_eq, hu_eq]
  have hle := Finset.card_le_card_of_injOn f (fun T _ => hf_mem T) hf_inj
  simpa using hle

/-- **Transversal branching bound.** If no `< s`-subset of `U` hits `ℋ` and every `E ∈ ℋ`
has `(E ∩ U).card ≤ k`, then `(transOn ℋ U s).card ≤ k ^ s`. -/
theorem transOn_pow_bound {n : ℕ} (ℋ : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (k s : ℕ)
    (htau : ∀ S ⊆ U, S.card < s → ∃ E ∈ ℋ, Disjoint S E)
    (hk : ∀ E ∈ ℋ, (E ∩ U).card ≤ k) :
    (transOn ℋ U s).card ≤ k ^ s := by
  induction s generalizing ℋ U with
  | zero =>
    have hle : (transOn ℋ U 0).card ≤ (U.powersetCard 0).card := Finset.card_filter_le _ _
    rw [Finset.card_powersetCard, Nat.choose_zero_right] at hle
    rw [Nat.pow_zero]
    exact hle
  | succ r ih =>
    obtain ⟨E₀, hE₀, _⟩ := htau ∅ (Finset.empty_subset U) (Nat.zero_lt_succ r)
    refine (transOn_step ℋ U r hE₀).trans ?_
    have hterm : ∀ u ∈ E₀ ∩ U,
        (transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r).card ≤ k ^ r := by
      intro u huEU
      refine ih (ℋ.filter fun E => u ∉ E) (U.erase u) ?_ ?_
      · intro S hSU hSr
        have huS : u ∉ S := fun h => (Finset.mem_erase.mp (hSU h)).1 rfl
        have hins_sub : insert u S ⊆ U := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzu | hzS
          · rw [hzu]; exact (Finset.mem_inter.mp huEU).2
          · exact Finset.mem_of_mem_erase (hSU hzS)
        have hins_lt : (insert u S).card < r + 1 := by
          rw [Finset.card_insert_of_notMem huS]; omega
        obtain ⟨E, hE, hd⟩ := htau (insert u S) hins_sub hins_lt
        obtain ⟨huE, hdSE⟩ := Finset.disjoint_insert_left.mp hd
        exact ⟨E, Finset.mem_filter.mpr ⟨hE, huE⟩, hdSE⟩
      · intro E hEf
        exact (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset u U))).trans
          (hk E (Finset.mem_filter.mp hEf).1)
    calc
      ∑ u ∈ E₀ ∩ U, (transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r).card
        ≤ ∑ _u ∈ E₀ ∩ U, k ^ r := Finset.sum_le_sum hterm
      _ = (E₀ ∩ U).card * k ^ r := by simp
      _ ≤ k * k ^ r := Nat.mul_le_mul_right _ (hk E₀ hE₀)
      _ = k ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- First-step witness refinement of `transOn_pow_bound`: if a specific `E₀ ∈ ℋ` satisfies
`(E₀ ∩ U).card ≤ k₀`, while all members satisfy `(E ∩ U).card ≤ k` and `τ_U(ℋ) ≥ r + 1`,
then `(transOn ℋ U (r + 1)).card ≤ k₀ * k ^ r`. -/
theorem transOn_first_witness_bound {n : ℕ} (ℋ : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (k₀ k r : ℕ) {E₀ : Finset (Fin n)} (hE₀ : E₀ ∈ ℋ) (hk₀ : (E₀ ∩ U).card ≤ k₀)
    (htau : ∀ S ⊆ U, S.card < r + 1 → ∃ E ∈ ℋ, Disjoint S E)
    (hk : ∀ E ∈ ℋ, (E ∩ U).card ≤ k) :
    (transOn ℋ U (r + 1)).card ≤ k₀ * k ^ r := by
  refine (transOn_step ℋ U r hE₀).trans ?_
  have hterm : ∀ u ∈ E₀ ∩ U,
      (transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r).card ≤ k ^ r := by
    intro u huEU
    refine transOn_pow_bound (ℋ.filter fun E => u ∉ E) (U.erase u) k r ?_ ?_
    · intro S hSU hSr
      have huS : u ∉ S := fun h => (Finset.mem_erase.mp (hSU h)).1 rfl
      have hins_sub : insert u S ⊆ U := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact (Finset.mem_inter.mp huEU).2
        · exact Finset.mem_of_mem_erase (hSU hzS)
      obtain ⟨E, hE, hd⟩ := htau (insert u S) hins_sub
        (by rw [Finset.card_insert_of_notMem huS]; omega)
      obtain ⟨huE, hdSE⟩ := Finset.disjoint_insert_left.mp hd
      exact ⟨E, Finset.mem_filter.mpr ⟨hE, huE⟩, hdSE⟩
    · intro E hEf
      exact (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset u U))).trans
        (hk E (Finset.mem_filter.mp hEf).1)
  calc
    ∑ u ∈ E₀ ∩ U, (transOn (ℋ.filter fun E => u ∉ E) (U.erase u) r).card
      ≤ ∑ _u ∈ E₀ ∩ U, k ^ r := Finset.sum_le_sum hterm
    _ = (E₀ ∩ U).card * k ^ r := by simp
    _ ≤ k₀ * k ^ r := Nat.mul_le_mul_right _ hk₀

/-- Double-counting inequality over a fixed hit set `M` (used in Branch 1 and Branch 4):
if every `T ∈ 𝒯` intersects `M`, then summing incidences `x ∈ T` plus single-intersection
indicators `T ∩ M = {x}` over `x ∈ M` counts every `T ∈ 𝒯` at least twice. -/
theorem double_count_over_member {n : ℕ} (𝒯 : Finset (Finset (Fin n))) (M : Finset (Fin n))
    (hhit : ∀ T ∈ 𝒯, ¬ Disjoint T M) :
    2 * 𝒯.card ≤
      (∑ x ∈ M, (𝒯.filter fun T => x ∈ T).card) +
      (∑ x ∈ M, (𝒯.filter fun T => T ∩ M = {x}).card) := by
  classical
  have h1 : (∑ x ∈ M, (𝒯.filter fun T => x ∈ T).card) =
      ∑ T ∈ 𝒯, ∑ x ∈ M, if x ∈ T then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun x _ => Finset.card_filter _ _), Finset.sum_comm]
  have h2 : (∑ x ∈ M, (𝒯.filter fun T => T ∩ M = {x}).card) =
      ∑ T ∈ 𝒯, ∑ x ∈ M, if T ∩ M = {x} then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun x _ => Finset.card_filter _ _), Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hpt : ∀ T ∈ 𝒯,
      2 ≤ (∑ x ∈ M, if x ∈ T then 1 else 0) + (∑ x ∈ M, if T ∩ M = {x} then 1 else 0) := by
    intro T hT
    have hcard_inter : (∑ x ∈ M, if x ∈ T then 1 else 0) = (T ∩ M).card := by
      rw [← Finset.card_filter]
      have hf : M.filter (fun x => x ∈ T) = T ∩ M := by ext x; simp [Finset.mem_inter, and_comm]
      rw [hf]
    rw [hcard_inter]
    have hpos : 1 ≤ (T ∩ M).card := card_inter_pos_of_not_disjoint (hhit T hT)
    by_cases heq1 : (T ∩ M).card = 1
    · obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp heq1
      have hx₀M : x₀ ∈ M := (Finset.mem_inter.mp (hx₀_eq ▸ Finset.mem_singleton_self x₀)).2
      have hsingle : 1 ≤ ∑ x ∈ M, if T ∩ M = {x} then 1 else 0 :=
        calc
          1 = if T ∩ M = {x₀} then 1 else 0 := by simp [hx₀_eq]
          _ ≤ ∑ x ∈ M, if T ∩ M = {x} then 1 else 0 :=
            Finset.single_le_sum (f := fun x => if T ∩ M = {x} then 1 else 0)
              (fun _ _ => Nat.zero_le _) hx₀M
      omega
    · omega
  calc
    2 * 𝒯.card = ∑ _T ∈ 𝒯, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum hpt

/-! ## 2. Branch 1: No 2-Element Transversal (`≤ 44`) -/

/-- Any nonempty centerless intersecting 4-family `G₀` has at most `13` 2-element transversals. -/
theorem centerless_four_two_trans_le_13 {n : ℕ} (G₀ : ColorFamily n)
    (hG₀_ne : G₀.Nonempty) (hiG₀ : IsIntersecting G₀)
    (hno_ctr : ∀ z : Fin n, ∃ B ∈ G₀, z ∉ B.val)
    (U : Finset (Fin n)) :
    (transOn (G₀.image Subtype.val) U 2).card ≤ 13 := by
  classical
  set ℋ := G₀.image Subtype.val
  by_cases hpair_le2 : ∃ B₁ ∈ G₀, ∃ B₂ ∈ G₀, (B₁.val ∩ B₂.val).card ≤ 2
  · obtain ⟨B₁, hB₁, B₂, hB₂, hr_le2⟩ := hpair_le2
    have hBne : B₁ ≠ B₂ := by
      intro heq
      rw [heq, Finset.inter_self, B₂.property] at hr_le2
      omega
    set I := B₁.val ∩ B₂.val
    set r := I.card
    have hr_def : (B₁.val ∩ B₂.val).card = r := rfl
    have hr_pos : 1 ≤ r :=
      card_inter_pos_of_not_disjoint (fun hd => hBne (hiG₀ hB₁ hB₂ hd))
    -- Split E := transOn ℋ U 2 into pairs hitting I and pairs disjoint from I
    set E := transOn ℋ U 2
    set E_hit := E.filter fun e => ¬ Disjoint e I
    set E_miss := E.filter fun e => Disjoint e I
    have hE_part : E_hit.card + E_miss.card = E.card := by
      have hp := Finset.card_filter_add_card_filter_not (s := E) (fun e => Disjoint e I)
      change E_miss.card + E_hit.card = E.card at hp
      omega
    -- Pairs hitting I: for each z ∈ I, choose B_z ∈ G₀ missing z -> at most 4 pairs per z
    have hE_hit_le : E_hit.card ≤ 4 * r := by
      have hcov : E_hit ⊆ I.biUnion (fun z => E.filter fun e => z ∈ e) := by
        intro e he
        obtain ⟨heE, hnd⟩ := Finset.mem_filter.mp he
        obtain ⟨z, hze, hzI⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨z, hzI, Finset.mem_filter.mpr ⟨heE, hze⟩⟩
      have hper_z : ∀ z ∈ I, (E.filter fun e => z ∈ e).card ≤ 4 := by
        intro z _
        obtain ⟨Bz, hBz, hzBz⟩ := hno_ctr z
        have hinj : (E.filter fun e => z ∈ e).card ≤ Bz.val.card := by
          have hpick : ∀ e ∈ E.filter (fun e => z ∈ e), ((e.erase z) ∩ Bz.val).Nonempty := by
            intro e he
            obtain ⟨heE, hze⟩ := Finset.mem_filter.mp he
            have hhitB : ¬ Disjoint e Bz.val :=
              (Finset.mem_filter.mp heE).2 Bz.val (Finset.mem_image_of_mem _ hBz)
            obtain ⟨w, hwe, hwB⟩ := Finset.not_disjoint_iff.mp hhitB
            have hwz : w ≠ z := fun eq => hzBz (eq ▸ hwB)
            exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwe⟩, hwB⟩⟩
          let g : {e // e ∈ E.filter (fun e => z ∈ e)} → Fin n :=
            fun e => ((e.1.erase z) ∩ Bz.val).min' (hpick e.1 e.2)
          have hg_mem : ∀ e, g e ∈ Bz.val :=
            fun e => (Finset.mem_inter.mp (Finset.min'_mem _ _)).2
          have hg_inj : Set.InjOn g ↑(Finset.univ : Finset {e // e ∈ E.filter (fun e => z ∈ e)}) := by
            intro e₁ _ e₂ _ heq
            have h1_er : g e₁ ∈ e₁.1.erase z := (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
            have h2_er : g e₂ ∈ e₂.1.erase z := (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
            have he₁_2 : e₁.1.card = 2 :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e₁.2).1).1).2
            have he₂_2 : e₂.1.card = 2 :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e₂.2).1).1).2
            have hz₁ : z ∈ e₁.1 := (Finset.mem_filter.mp e₁.2).2
            have hz₂ : z ∈ e₂.1 := (Finset.mem_filter.mp e₂.2).2
            have her1_1 : (e₁.1.erase z).card = 1 := by rw [Finset.card_erase_of_mem hz₁, he₁_2]
            have her2_1 : (e₂.1.erase z).card = 1 := by rw [Finset.card_erase_of_mem hz₂, he₂_2]
            have hsing1 : e₁.1.erase z = {g e₁} :=
              Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h1_er)
                (by rw [her1_1, Finset.card_singleton]) |>.symm
            have hsing2 : e₂.1.erase z = {g e₂} :=
              Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h2_er)
                (by rw [her2_1, Finset.card_singleton]) |>.symm
            apply Subtype.ext
            rw [← Finset.insert_erase hz₁, ← Finset.insert_erase hz₂, hsing1, hsing2, heq]
          have hle := Finset.card_le_card_of_injOn g (fun e _ => hg_mem e) hg_inj
          simpa using hle
        rw [Bz.property] at hinj
        exact hinj
      refine (Finset.card_le_card hcov).trans ?_
      have hb := Finset.card_biUnion_le_card_mul I (fun z => E.filter fun e => z ∈ e) 4 hper_z
      omega
    -- Pairs disjoint from I: 1 pt in B₁ \ B₂ (4 - r) and 1 pt in B₂ \ B₁ (4 - r)
    have hE_miss_le : E_miss.card ≤ (4 - r) * (4 - r) := by
      let D₁ := B₁.val \ B₂.val
      let D₂ := B₂.val \ B₁.val
      have hD₁_card : D₁.card = 4 - r := by
        have he := Finset.card_sdiff_add_card_inter B₁.val B₂.val
        change D₁.card + (B₁.val ∩ B₂.val).card = B₁.val.card at he
        rw [B₁.property, hr_def] at he; omega
      have hD₂_card : D₂.card = 4 - r := by
        have he := Finset.card_sdiff_add_card_inter B₂.val B₁.val
        change D₂.card + (B₂.val ∩ B₁.val).card = B₂.val.card at he
        rw [B₂.property, Finset.inter_comm, hr_def] at he; omega
      let PairsD := (D₁ ×ˢ D₂).image fun p => ({p.1, p.2} : Finset (Fin n))
      have hPD_le : PairsD.card ≤ (4 - r) * (4 - r) :=
        Finset.card_image_le.trans (by rw [Finset.card_product, hD₁_card, hD₂_card])
      have hsub : E_miss ⊆ PairsD := by
        intro e he
        obtain ⟨heE, hdI⟩ := Finset.mem_filter.mp he
        obtain ⟨heU, hhit⟩ := Finset.mem_filter.mp heE
        have he2 : e.card = 2 := (Finset.mem_powersetCard.mp heU).2
        obtain ⟨u, hue, huB₁⟩ := Finset.not_disjoint_iff.mp (hhit B₁.val (Finset.mem_image_of_mem _ hB₁))
        obtain ⟨v, hve, hvB₂⟩ := Finset.not_disjoint_iff.mp (hhit B₂.val (Finset.mem_image_of_mem _ hB₂))
        have huB₂ : u ∉ B₂.val := fun h => Finset.disjoint_left.mp hdI hue (Finset.mem_inter.mpr ⟨huB₁, h⟩)
        have hvB₁ : v ∉ B₁.val := fun h => Finset.disjoint_left.mp hdI hve (Finset.mem_inter.mpr ⟨h, hvB₂⟩)
        have huv : u ≠ v := fun eq => huB₂ (eq ▸ hvB₂)
        have he_eq : e = {u, v} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he2, Finset.card_pair huv])).symm
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hue
          · exact (Finset.mem_singleton.mp hz') ▸ hve
        rw [he_eq]
        exact Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨huB₁, huB₂⟩, Finset.mem_sdiff.mpr ⟨hvB₂, hvB₁⟩⟩,
          rfl⟩
      exact (Finset.card_le_card hsub).trans hPD_le
    rcases (show r = 1 ∨ r = 2 by omega) with hr1 | hr2
    · rw [hr1] at hE_hit_le hE_miss_le; omega
    · rw [hr2] at hE_hit_le hE_miss_le; omega
  · -- Every two distinct members of G₀ meet in 3 points -> K4.Shape.triple_or_five!
    push Not at hpair_le2
    have hall3 : ∀ A ∈ G₀, ∀ B ∈ G₀, A ≠ B → (A.val ∩ B.val).card = 3 := by
      intro A hA B hB hne
      have hge3 : 3 ≤ (A.val ∩ B.val).card := hpair_le2 A hA B hB
      have hlt4 : (A.val ∩ B.val).card < 4 := by
        have hltA : (A.val ∩ B.val).card < A.val.card :=
          Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs =>
            hne (Subtype.ext (Finset.eq_of_subset_of_card_le
              (hs.trans Finset.inter_subset_right) (by rw [A.property, B.property])))⟩
        rw [A.property] at hltA
        exact hltA
      omega
    obtain ⟨B₁, hB₁⟩ := hG₀_ne
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < B₁.val.card by rw [B₁.property]; decide)
    obtain ⟨B₂, hB₂, hz₀_not⟩ := hno_ctr z₀
    have hBne : B₁ ≠ B₂ := fun eq => hz₀_not (eq ▸ hz₀)
    rcases K4.Shape.triple_or_five G₀ hall3 hB₁ hB₂ hBne with hpersist | ⟨hU5, hsub5, _⟩
    · exfalso
      have h3 := hall3 B₁ hB₁ B₂ hB₂ hBne
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (B₁.val ∩ B₂.val).card by omega)
      obtain ⟨D, hD, hcD⟩ := hno_ctr c
      exact hcD (hpersist D hD hc)
    · let U₅ := B₁.val ∪ B₂.val
      have hsub_pow : transOn ℋ U 2 ⊆ U₅.powersetCard 2 := by
        intro e he
        obtain ⟨heU, hhit⟩ := Finset.mem_filter.mp he
        have he2 : e.card = 2 := (Finset.mem_powersetCard.mp heU).2
        refine Finset.mem_powersetCard.mpr ⟨?_, he2⟩
        intro v hve
        by_contra hv_not5
        have her1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, he2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp her1
        obtain ⟨D, hD, huD⟩ := hno_ctr u
        have hDU5 : D.val ⊆ U₅ := hsub5 D hD
        apply hhit D.val (Finset.mem_image_of_mem _ hD)
        rw [← Finset.insert_erase hve, hu_eq]
        refine Finset.disjoint_insert_left.mpr ⟨fun hvD => hv_not5 (hDU5 hvD), ?_⟩
        exact Finset.disjoint_singleton_left.mpr huD
      have hle := Finset.card_le_card hsub_pow
      rw [Finset.card_powersetCard, hU5] at hle
      exact hle.trans (by decide)

/-- **The case with no transversal pair.**
If `G` has no common point in `V` and no 2-element transversal in `V`, then for any `W ⊆ V`,
`(transOn (G.image Subtype.val) W 3).card ≤ 44`. -/
theorem branch_no_two_transversal_le_44 {n : ℕ} (G : ColorFamily n)
    (hG_ne : G.Nonempty) (hiG : IsIntersecting G)
    (V : Finset (Fin n)) (hGV : ∀ A ∈ G, A.val ⊆ V)
    (hno_ctr : ∀ x ∈ V, ∃ A ∈ G, x ∉ A.val)
    (hno_two : transOn (G.image Subtype.val) V 2 = ∅)
    (W : Finset (Fin n)) (hWV : W ⊆ V) :
    (transOn (G.image Subtype.val) W 3).card ≤ 44 := by
  classical
  set ℋ := G.image Subtype.val
  set 𝒯 := transOn ℋ W 3
  obtain ⟨A₀, hA₀⟩ := hG_ne
  have hA₀_ℋ : A₀.val ∈ ℋ := Finset.mem_image_of_mem _ hA₀
  have hhit_A₀ : ∀ T ∈ 𝒯, ¬ Disjoint T A₀.val :=
    fun T hT => (Finset.mem_filter.mp hT).2 A₀.val hA₀_ℋ
  have hdc := double_count_over_member 𝒯 A₀.val hhit_A₀
  -- For each x ∈ A₀.val: G_x = G.filter (x ∉ ·.val) is nonempty and centerless
  have hGx_props : ∀ x ∈ A₀.val,
      let Gx := G.filter fun B => x ∉ B.val
      Gx.Nonempty ∧ IsIntersecting Gx ∧ (∀ z : Fin n, ∃ B ∈ Gx, z ∉ B.val) := by
    intro x hxA₀
    have hxV : x ∈ V := hGV A₀ hA₀ hxA₀
    let Gx := G.filter fun B => x ∉ B.val
    have hne : Gx.Nonempty := by
      obtain ⟨B, hBG, hxB⟩ := hno_ctr x hxV
      exact ⟨B, Finset.mem_filter.mpr ⟨hBG, hxB⟩⟩
    have hint : IsIntersecting Gx :=
      fun B₁ B₂ h1 h2 hd => hiG (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hd
    have hctr : ∀ z : Fin n, ∃ B ∈ Gx, z ∉ B.val := by
      intro z
      by_cases hzV : z ∈ V
      · by_cases hzx : z = x
        · subst hzx
          obtain ⟨B, hBx⟩ := hne
          exact ⟨B, hBx, (Finset.mem_filter.mp hBx).2⟩
        · by_contra! hall_z
          have he_in : ({x, z} : Finset (Fin n)) ∈ transOn ℋ V 2 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (Ne.symm hzx)⟩, ?_⟩
            · intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hxV
              · exact (Finset.mem_singleton.mp hw') ▸ hzV
            · intro E hE
              obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
              by_cases hxB : x ∈ B.val
              · exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_insert_self x _, hxB⟩
              · have hzB : z ∈ B.val := hall_z B (Finset.mem_filter.mpr ⟨hBG, hxB⟩)
                exact Finset.not_disjoint_iff.mpr ⟨z, Finset.mem_insert_of_mem (Finset.mem_singleton_self z), hzB⟩
          rw [hno_two] at he_in
          exact Finset.notMem_empty _ he_in
      · obtain ⟨B, hBx⟩ := hne
        exact ⟨B, hBx, fun hzB => hzV (hGV B (Finset.mem_filter.mp hBx).1 hzB)⟩
    exact ⟨hne, hint, hctr⟩
  have hdeg_13 : ∀ x ∈ A₀.val, (𝒯.filter fun T => x ∈ T).card ≤ 13 := by
    intro x hxA₀
    let Gx := G.filter fun B => x ∉ B.val
    obtain ⟨hne, hint, hctr⟩ := hGx_props x hxA₀
    have hinj : (𝒯.filter fun T => x ∈ T).card ≤
        (transOn (Gx.image Subtype.val) (W.erase x) 2).card := by
      refine Finset.card_le_card_of_injOn (fun T => T.erase x) ?_ ?_
      · intro T hT
        obtain ⟨hT𝒯, hxT⟩ := Finset.mem_filter.mp hT
        obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
        obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hxT, hT3]⟩, ?_⟩
        · exact Finset.erase_subset_erase x hsubW
        · intro E hE hd
          obtain ⟨B, hBGx, rfl⟩ := Finset.mem_image.mp hE
          obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBGx
          apply hhit B.val (Finset.mem_image_of_mem _ hBG)
          rw [← Finset.insert_erase hxT]
          exact Finset.disjoint_insert_left.mpr ⟨hxB, hd⟩
      · intro T₁ h1 T₂ h2 heq
        dsimp only at heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
    exact hinj.trans (centerless_four_two_trans_le_13 Gx hne hint hctr (W.erase x))
  have hsingle_9 : ∀ x ∈ A₀.val, (𝒯.filter fun T => T ∩ A₀.val = {x}).card ≤ 9 := by
    intro x hxA₀
    have hxV : x ∈ V := hGV A₀ hA₀ hxA₀
    let Gx := G.filter fun B => x ∉ B.val
    let ℋx := Gx.image Subtype.val
    have hinj : (𝒯.filter fun T => T ∩ A₀.val = {x}).card ≤
        (transOn ℋx (W \ A₀.val) 2).card := by
      refine Finset.card_le_card_of_injOn (fun T => T.erase x) ?_ ?_
      · intro T hT
        obtain ⟨hT𝒯, hTA₀⟩ := Finset.mem_filter.mp hT
        have hxT : x ∈ T := (Finset.mem_inter.mp (hTA₀ ▸ Finset.mem_singleton_self x)).1
        obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
        obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hxT, hT3]⟩, ?_⟩
        · intro z hz
          obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_sdiff.mpr ⟨hsubW hzT, fun hzA => ?_⟩
          have hzin : z ∈ T ∩ A₀.val := Finset.mem_inter.mpr ⟨hzT, hzA⟩
          rw [hTA₀] at hzin
          exact hzx (Finset.mem_singleton.mp hzin)
        · intro E hE hd
          obtain ⟨B, hBGx, rfl⟩ := Finset.mem_image.mp hE
          obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBGx
          apply hhit B.val (Finset.mem_image_of_mem _ hBG)
          rw [← Finset.insert_erase hxT]
          exact Finset.disjoint_insert_left.mpr ⟨hxB, hd⟩
      · intro T₁ h1 T₂ h2 heq
        dsimp only at heq
        have hx1 : x ∈ T₁ := (Finset.mem_inter.mp ((Finset.mem_filter.mp h1).2 ▸ Finset.mem_singleton_self x)).1
        have hx2 : x ∈ T₂ := (Finset.mem_inter.mp ((Finset.mem_filter.mp h2).2 ▸ Finset.mem_singleton_self x)).1
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
    have hpow : (transOn ℋx (W \ A₀.val) 2).card ≤ 3 ^ 2 := by
      refine transOn_pow_bound ℋx (W \ A₀.val) 3 2 ?_ ?_
      · intro S hSW hSlt2
        rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
        · rw [Finset.card_eq_zero.mp h0]
          obtain ⟨B, hBx⟩ := (hGx_props x hxA₀).1
          exact ⟨B.val, Finset.mem_image_of_mem _ hBx, disjoint_empty_left' _⟩
        · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
          have hu_in : u ∈ W \ A₀.val := hSW (Finset.mem_singleton_self u)
          obtain ⟨huW, huA₀⟩ := Finset.mem_sdiff.mp hu_in
          have hux : u ≠ x := fun eq => huA₀ (eq ▸ hxA₀)
          have hnot2 : ({x, u} : Finset (Fin n)) ∉ transOn ℋ V 2 := by
            rw [hno_two]; exact Finset.notMem_empty _
          have hxu_pow : ({x, u} : Finset (Fin n)) ∈ V.powersetCard 2 := by
            refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hux.symm⟩
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hxV
            · exact (Finset.mem_singleton.mp hw') ▸ (hWV huW)
          have hnot_all : ¬ ∀ E ∈ ℋ, ¬ Disjoint ({x, u} : Finset (Fin n)) E :=
            fun hall => hnot2 (Finset.mem_filter.mpr ⟨hxu_pow, hall⟩)
          push Not at hnot_all
          obtain ⟨E, hE, hd_xu⟩ := hnot_all
          obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
          obtain ⟨hxB, hd_u⟩ := Finset.disjoint_insert_left.mp hd_xu
          exact ⟨B.val, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hxB⟩), hd_u⟩
      · intro E hE
        obtain ⟨B, hBGx, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBGx
        have hBA₀ : B ≠ A₀ := fun eq => hxB (eq ▸ hxA₀)
        have hnd : ¬ Disjoint B.val A₀.val := fun hd => hBA₀ (hiG hBG hA₀ hd)
        have hi_pos : 1 ≤ (B.val ∩ A₀.val).card := card_inter_pos_of_not_disjoint hnd
        have hsub : B.val ∩ (W \ A₀.val) ⊆ B.val \ A₀.val := by
          intro z hz
          obtain ⟨hzB, hzW⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_sdiff.mpr ⟨hzB, (Finset.mem_sdiff.mp hzW).2⟩
        have hsdiff_le3 : (B.val \ A₀.val).card ≤ 3 := by
          have he := Finset.card_sdiff_add_card_inter B.val A₀.val
          rw [B.property] at he; omega
        exact (Finset.card_le_card hsub).trans hsdiff_le3
    exact hinj.trans hpow
  have hsum1 : (∑ x ∈ A₀.val, (𝒯.filter fun T => x ∈ T).card) ≤ 4 * 13 := by
    calc
      ∑ x ∈ A₀.val, (𝒯.filter fun T => x ∈ T).card ≤ ∑ _x ∈ A₀.val, 13 :=
        Finset.sum_le_sum hdeg_13
      _ = A₀.val.card * 13 := by simp
      _ = 4 * 13 := by rw [A₀.property]
  have hsum2 : (∑ x ∈ A₀.val, (𝒯.filter fun T => T ∩ A₀.val = {x}).card) ≤ 4 * 9 := by
    calc
      ∑ x ∈ A₀.val, (𝒯.filter fun T => T ∩ A₀.val = {x}).card ≤ ∑ _x ∈ A₀.val, 9 :=
        Finset.sum_le_sum hsingle_9
      _ = A₀.val.card * 9 := by simp
      _ = 4 * 9 := by rw [A₀.property]
  omega

/-! ## Classification of the graph of transversal pairs -/

/-- Any two 2-element transversals of `G` in `V` must intersect (`¬ Disjoint e₁ e₂`). -/
theorem two_transversals_intersect {n : ℕ} (hn6 : 6 ≤ n) (G : ColorFamily n)
    (hiG : IsIntersecting G) (hwit : HasShortPathWitness G)
    (V : Finset (Fin n))
    {e₁ e₂ : Finset (Fin n)}
    (he₁ : e₁ ∈ transOn (G.image Subtype.val) V 2)
    (he₂ : e₂ ∈ transOn (G.image Subtype.val) V 2) :
    ¬ Disjoint e₁ e₂ := by
  classical
  intro hd_e
  obtain ⟨M₁, M₂, hM⟩ := hwit.exists_markers
  obtain ⟨he₁V, hhit₁⟩ := Finset.mem_filter.mp he₁
  obtain ⟨he₂V, hhit₂⟩ := Finset.mem_filter.mp he₂
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he₁V).2
  obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he₂V).2
  have hxr : x ≠ r := ne_of_disjoint_mem hd_e (by simp) (by simp)
  have hxs : x ≠ s := ne_of_disjoint_mem hd_e (by simp) (by simp)
  have hyr : y ≠ r := ne_of_disjoint_mem hd_e (by simp) (by simp)
  have hys : y ≠ s := ne_of_disjoint_mem hd_e (by simp) (by simp)
  let Q : Finset (Fin n) := {x, y, r, s}
  by_cases hex_ry : ∃ B ∈ G, B.val ∩ Q = {r, y}
  · -- Case 2.1a: B = {r, y, u, v}, embed swappable 6-point path [u, x, r, y, s, v]
    obtain ⟨B, hBG, hBQ⟩ := hex_ry
    have hrB : r ∈ B.val := (Finset.mem_inter.mp (hBQ ▸ (by simp : r ∈ ({r, y} : Finset _)))).1
    have hyB : y ∈ B.val := (Finset.mem_inter.mp (hBQ ▸ (by simp : y ∈ ({r, y} : Finset _)))).1
    have hdiff2 : (B.val \ {r, y}).card = 2 := by
      have hsub_ry : ({r, y} : Finset (Fin n)) ⊆ B.val := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hrB
        · exact (Finset.mem_singleton.mp hz') ▸ hyB
      rw [Finset.card_sdiff_of_subset hsub_ry, B.property, Finset.card_pair hyr.symm]
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hdiff2
    have hu_in : u ∈ B.val \ {r, y} := huv_eq ▸ (by simp)
    have hv_in : v ∈ B.val \ {r, y} := huv_eq ▸ (by simp)
    obtain ⟨huB, hu_nry⟩ := Finset.mem_sdiff.mp hu_in
    obtain ⟨hvB, hv_nry⟩ := Finset.mem_sdiff.mp hv_in
    have hu_notQ : u ∉ Q := by
      intro huQ
      have : u ∈ B.val ∩ Q := Finset.mem_inter.mpr ⟨huB, huQ⟩
      rw [hBQ] at this
      exact hu_nry this
    have hv_notQ : v ∉ Q := by
      intro hvQ
      have : v ∈ B.val ∩ Q := Finset.mem_inter.mpr ⟨hvB, hvQ⟩
      rw [hBQ] at this
      exact hv_nry this
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_notQ hv_notQ
    have hnd6 : [u, x, r, y, s, v].Nodup := by
      simp [List.nodup_cons, hu_notQ.1, hu_notQ.2.2.1, hu_notQ.2.1, hu_notQ.2.2.2, huv,
        hxr, hxy, hxs, Ne.symm hv_notQ.1, hyr.symm, hrs, Ne.symm hv_notQ.2.2.1,
        hys, Ne.symm hv_notQ.2.1, Ne.symm hv_notQ.2.2.2]
    obtain ⟨σ, hM1, hM2, hswap⟩ := short_path_six_swap u x r y s v hnd6 M₁ M₂
    obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
    have hA_xy : x ∈ A.val ∨ y ∈ A.val := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hhit₁ A.val (Finset.mem_image_of_mem _ hAG))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl
      · exact Or.inl hw2
      · exact Or.inr hw2
    have hA_rs : r ∈ A.val ∨ s ∈ A.val := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hhit₂ A.val (Finset.mem_image_of_mem _ hAG))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl
      · exact Or.inl hw2
      · exact Or.inr hw2
    have hB_decomp : B.val = {r, y} ∪ {u, v} := by
      have hsub_ry : ({r, y} : Finset (Fin n)) ⊆ B.val := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hrB
        · exact (Finset.mem_singleton.mp hz') ▸ hyB
      rw [← huv_eq, Finset.union_sdiff_of_subset hsub_ry]
    have hd_AB : Disjoint A.val B.val := by
      rcases hswap with h1 | h2
      · obtain ⟨h_ux, h_xr, h_ry, h_ys, h_sv⟩ := h1 A hAst
        have hy_not : y ∉ A.val := fun hyA =>
          hA_rs.elim (fun hrA => h_ry ⟨hrA, hyA⟩) (fun hsA => h_ys ⟨hyA, hsA⟩)
        have hxA : x ∈ A.val := hA_xy.resolve_right hy_not
        have hr_not : r ∉ A.val := fun hrA => h_xr ⟨hxA, hrA⟩
        have hsA : s ∈ A.val := hA_rs.resolve_left hr_not
        have hu_not : u ∉ A.val := fun huA => h_ux ⟨huA, hxA⟩
        have hv_not : v ∉ A.val := fun hvA => h_sv ⟨hsA, hvA⟩
        rw [hB_decomp]
        refine Finset.disjoint_right.mpr fun z hzB hzA => ?_
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with (rfl | rfl) | (rfl | rfl)
        · exact hr_not hzA
        · exact hy_not hzA
        · exact hu_not hzA
        · exact hv_not hzA
      · obtain ⟨h_vx, h_xr, h_ry, h_ys, h_su⟩ := h2 A hAst
        have hy_not : y ∉ A.val := fun hyA =>
          hA_rs.elim (fun hrA => h_ry ⟨hrA, hyA⟩) (fun hsA => h_ys ⟨hyA, hsA⟩)
        have hxA : x ∈ A.val := hA_xy.resolve_right hy_not
        have hr_not : r ∉ A.val := fun hrA => h_xr ⟨hxA, hrA⟩
        have hsA : s ∈ A.val := hA_rs.resolve_left hr_not
        have hv_not : v ∉ A.val := fun hvA => h_vx ⟨hvA, hxA⟩
        have hu_not : u ∉ A.val := fun huA => h_su ⟨hsA, huA⟩
        rw [hB_decomp]
        refine Finset.disjoint_right.mpr fun z hzB hzA => ?_
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with (rfl | rfl) | (rfl | rfl)
        · exact hr_not hzA
        · exact hy_not hzA
        · exact hu_not hzA
        · exact hv_not hzA
    have heq := hiG hAG hBG hd_AB
    have hBB : Disjoint B.val B.val := heq ▸ hd_AB
    exact Finset.disjoint_left.mp hBB hyB hyB
  · -- Case 2.1b: no member meets Q in {r, y} -> embed 4-point path [r, x, s, y]
    have hnd4 : [r, x, s, y].Nodup := by
      simp [List.nodup_cons, hxr.symm, hrs, hyr.symm, hxs, hxy, hys.symm]
    obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_four hn6 r x s y hnd4 M₁ M₂
    obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
    obtain ⟨h_rx, h_xs, h_sy⟩ := hpath A hAst
    have hA_xy : x ∈ A.val ∨ y ∈ A.val := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hhit₁ A.val (Finset.mem_image_of_mem _ hAG))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl
      · exact Or.inl hw2
      · exact Or.inr hw2
    have hA_rs : r ∈ A.val ∨ s ∈ A.val := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hhit₂ A.val (Finset.mem_image_of_mem _ hAG))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl
      · exact Or.inl hw2
      · exact Or.inr hw2
    have hx_not : x ∉ A.val := fun hxA =>
      hA_rs.elim (fun hrA => h_rx ⟨hrA, hxA⟩) (fun hsA => h_xs ⟨hxA, hsA⟩)
    have hyA : y ∈ A.val := hA_xy.resolve_left hx_not
    have hs_not : s ∉ A.val := fun hsA => h_sy ⟨hsA, hyA⟩
    have hrA : r ∈ A.val := hA_rs.resolve_right hs_not
    apply hex_ry
    refine ⟨A, hAG, ?_⟩
    ext z
    simp only [Q, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzA, rfl | rfl | rfl | rfl⟩
      · exact (hx_not hzA).elim
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact (hs_not hzA).elim
    · rintro (rfl | rfl)
      · exact ⟨hrA, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hyA, Or.inr (Or.inl rfl)⟩

/-- Classification of any nonempty intersecting family of 2-subsets `E₂ ⊆ V.powersetCard 2`:
single edge, triangle, or multi-edge star (`≥ 2` edges sharing `x`). -/
theorem intersecting_pairs_trichotomy {n : ℕ} (V : Finset (Fin n))
    (E₂ : Finset (Finset (Fin n))) (hE₂_sub : E₂ ⊆ V.powersetCard 2)
    (hE₂_ne : E₂.Nonempty) (hE₂_int : ∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, ¬ Disjoint e₁ e₂) :
    (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ E₂ = {{x, y}}) ∨
    (∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      E₂ = {{x, y}, {x, z}, {y, z}}) ∨
    (∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      {x, y} ∈ E₂ ∧ {x, z} ∈ E₂ ∧ ∀ e ∈ E₂, x ∈ e) := by
  classical
  by_cases hcard1 : E₂.card = 1
  · left
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
    have heV : e ∈ V.powersetCard 2 := hE₂_sub (he_eq ▸ Finset.mem_singleton_self e)
    obtain ⟨hsubV, he2⟩ := Finset.mem_powersetCard.mp heV
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    exact ⟨x, hsubV (by simp), y, hsubV (by simp), hxy, he_eq⟩
  · have hpos : 1 ≤ E₂.card := Finset.card_pos.mpr hE₂_ne
    obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < E₂.card by omega)
    obtain ⟨h1V, h1_2⟩ := Finset.mem_powersetCard.mp (hE₂_sub he₁)
    obtain ⟨h2V, h2_2⟩ := Finset.mem_powersetCard.mp (hE₂_sub he₂)
    have hi_pos : 1 ≤ (e₁ ∩ e₂).card :=
      card_inter_pos_of_not_disjoint (hE₂_int e₁ he₁ e₂ he₂)
    have hi_lt2 : (e₁ ∩ e₂).card < 2 := by
      rw [← h1_2]
      exact Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs =>
        hne12 (Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_right) (by omega))⟩
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (show (e₁ ∩ e₂).card = 1 by omega)
    have hx12 : x ∈ e₁ ∩ e₂ := hx_eq ▸ Finset.mem_singleton_self x
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx12
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (show (e₁.erase x).card = 1 by rw [Finset.card_erase_of_mem hx1, h1_2])
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (show (e₂.erase x).card = 1 by rw [Finset.card_erase_of_mem hx2, h2_2])
    have hy_er : y ∈ e₁.erase x := hy_eq ▸ Finset.mem_singleton_self y
    have hz_er : z ∈ e₂.erase x := hz_eq ▸ Finset.mem_singleton_self z
    obtain ⟨hyx, hy1⟩ := Finset.mem_erase.mp hy_er
    obtain ⟨hzx, hz2⟩ := Finset.mem_erase.mp hz_er
    have hyz : y ≠ z := fun eq => by
      have : y ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨hy1, eq ▸ hz2⟩
      rw [hx_eq] at this
      exact hyx (Finset.mem_singleton.mp this)
    have he₁_eq : e₁ = {x, y} := by rw [← Finset.insert_erase hx1, hy_eq]
    have he₂_eq : e₂ = {x, z} := by rw [← Finset.insert_erase hx2, hz_eq]
    by_cases hall_x : ∀ e ∈ E₂, x ∈ e
    · right; right
      exact ⟨x, h1V hx1, y, h1V hy1, z, h2V hz2, hyx.symm, hzx.symm, hyz,
        he₁_eq ▸ he₁, he₂_eq ▸ he₂, hall_x⟩
    · right; left
      push Not at hall_x
      obtain ⟨e₃, he₃, hx_not3⟩ := hall_x
      obtain ⟨h3V, h3_2⟩ := Finset.mem_powersetCard.mp (hE₂_sub he₃)
      obtain ⟨u₁, hu₁_3, hu₁_1⟩ := Finset.not_disjoint_iff.mp (hE₂_int e₃ he₃ e₁ he₁)
      obtain ⟨u₂, hu₂_3, hu₂_2⟩ := Finset.not_disjoint_iff.mp (hE₂_int e₃ he₃ e₂ he₂)
      rw [he₁_eq] at hu₁_1; rw [he₂_eq] at hu₂_2
      have hy3 : y ∈ e₃ := by
        rcases Finset.mem_insert.mp hu₁_1 with rfl | h'
        · exact (hx_not3 hu₁_3).elim
        · exact (Finset.mem_singleton.mp h') ▸ hu₁_3
      have hz3 : z ∈ e₃ := by
        rcases Finset.mem_insert.mp hu₂_2 with rfl | h'
        · exact (hx_not3 hu₂_3).elim
        · exact (Finset.mem_singleton.mp h') ▸ hu₂_3
      have he₃_eq : e₃ = {y, z} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [h3_2, Finset.card_pair hyz])).symm
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hy3
        · exact (Finset.mem_singleton.mp hw') ▸ hz3
      refine ⟨x, h1V hx1, y, h1V hy1, z, h2V hz2, hyx.symm, hzx.symm, hyz, ?_⟩
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        have he2 : e.card = 2 := (Finset.mem_powersetCard.mp (hE₂_sub he)).2
        have hhit1 := Finset.not_disjoint_iff.mp (hE₂_int e he e₁ he₁)
        have hhit2 := Finset.not_disjoint_iff.mp (hE₂_int e he e₂ he₂)
        have hhit3 := Finset.not_disjoint_iff.mp (hE₂_int e he e₃ he₃)
        rw [he₁_eq] at hhit1; rw [he₂_eq] at hhit2; rw [he₃_eq] at hhit3
        by_cases hxe : x ∈ e
        · obtain ⟨w, hwe, hw_yz⟩ := hhit3
          rcases Finset.mem_insert.mp hw_yz with rfl | hw'
          · left
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he2, Finset.card_pair hyx.symm])).symm
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hxe
            · exact (Finset.mem_singleton.mp hq') ▸ hwe
          · right; left
            rw [Finset.mem_singleton.mp hw'] at hwe
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he2, Finset.card_pair hzx.symm])).symm
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hxe
            · exact (Finset.mem_singleton.mp hq') ▸ hwe
        · obtain ⟨w1, hw1e, hw1_xy⟩ := hhit1
          obtain ⟨w2, hw2e, hw2_xz⟩ := hhit2
          have hy_e : y ∈ e := by
            rcases Finset.mem_insert.mp hw1_xy with rfl | h'
            · exact (hxe hw1e).elim
            · exact (Finset.mem_singleton.mp h') ▸ hw1e
          have hz_e : z ∈ e := by
            rcases Finset.mem_insert.mp hw2_xz with rfl | h'
            · exact (hxe hw2e).elim
            · exact (Finset.mem_singleton.mp h') ▸ hw2e
          right; right
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he2, Finset.card_pair hyz])).symm
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hy_e
          · exact (Finset.mem_singleton.mp hq') ▸ hz_e
      · rintro (rfl | rfl | rfl)
        · exact he₁_eq ▸ he₁
        · exact he₂_eq ▸ he₂
        · exact he₃_eq ▸ he₃

/-! ## 4. Branch 2: Single 2-Element Transversal `E₂ = {{x, y}}` (`≤ w + 34`) -/

theorem branch_single_edge_le {n : ℕ} (hn6 : 6 ≤ n) (G : ColorFamily n)
    (hG_ne : G.Nonempty) (_hiG : IsIntersecting G) (hwit : HasShortPathWitness G)
    (V : Finset (Fin n)) (_hGV : ∀ A ∈ G, A.val ⊆ V)
    (hno_ctr : ∀ z ∈ V, ∃ A ∈ G, z ∉ A.val)
    (x y : Fin n) (hxV : x ∈ V) (hyV : y ∈ V) (hxy : x ≠ y)
    (hE₂ : transOn (G.image Subtype.val) V 2 = {{x, y}})
    (W : Finset (Fin n)) (hWV : W ⊆ V) (hw2 : 2 ≤ W.card) :
    (transOn (G.image Subtype.val) W 3).card ≤ W.card + 34 := by
  classical
  set ℋ := G.image Subtype.val
  set 𝒯 := transOn ℋ W 3
  have hxy_hit : ∀ B ∈ G, x ∈ B.val ∨ y ∈ B.val := by
    intro B hBG
    have hmem : ({x, y} : Finset (Fin n)) ∈ transOn ℋ V 2 := hE₂ ▸ Finset.mem_singleton_self _
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp
      ((Finset.mem_filter.mp hmem).2 B.val (Finset.mem_image_of_mem _ hBG))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with rfl | rfl
    · exact Or.inl hw2
    · exact Or.inr hw2
  set 𝒯_xy := 𝒯.filter fun T => x ∈ T ∧ y ∈ T
  set 𝒯_x  := 𝒯.filter fun T => x ∈ T ∧ y ∉ T
  set 𝒯_y  := 𝒯.filter fun T => x ∉ T ∧ y ∈ T
  set 𝒯_0  := 𝒯.filter fun T => x ∉ T ∧ y ∉ T
  have h𝒯_part : 𝒯.card = 𝒯_xy.card + 𝒯_x.card + 𝒯_y.card + 𝒯_0.card := by
    have p1 := Finset.card_filter_add_card_filter_not (s := 𝒯) (fun T => x ∈ T)
    have p2 := Finset.card_filter_add_card_filter_not (s := 𝒯.filter fun T => x ∈ T) (fun T => y ∈ T)
    have p3 := Finset.card_filter_add_card_filter_not (s := 𝒯.filter fun T => x ∉ T) (fun T => y ∈ T)
    simp only [Finset.filter_filter] at p2 p3
    change 𝒯_xy.card + 𝒯_x.card = (𝒯.filter fun T => x ∈ T).card at p2
    change 𝒯_y.card + 𝒯_0.card = (𝒯.filter fun T => x ∉ T).card at p3
    omega
  -- 1. 𝒯_xy.card ≤ W.card - 2
  have h𝒯_xy_le : 𝒯_xy.card ≤ W.card - 2 := by
    by_cases hxyW : x ∈ W ∧ y ∈ W
    · have hsub_xyW : ({x, y} : Finset (Fin n)) ⊆ W := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxyW.1
        · exact (Finset.mem_singleton.mp hz') ▸ hxyW.2
      have hinj : 𝒯_xy.card ≤ ((W \ {x, y}).powersetCard 1).card := by
        refine Finset.card_le_card_of_injOn (fun T => T \ {x, y}) ?_ ?_
        · intro T hT
          obtain ⟨hT𝒯, hxT, hyT⟩ := Finset.mem_filter.mp hT
          obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT𝒯).1
          have hxyT : ({x, y} : Finset (Fin n)) ⊆ T := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hxT
            · exact (Finset.mem_singleton.mp hz') ▸ hyT
          refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hsubW (Finset.Subset.refl _), ?_⟩
          rw [Finset.card_sdiff_of_subset hxyT, hT3, Finset.card_pair hxy]
        · intro T₁ h1 T₂ h2 heq
          dsimp only at heq
          have hs1 : ({x, y} : Finset (Fin n)) ⊆ T₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (Finset.mem_filter.mp h1).2.1
            · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_filter.mp h1).2.2
          have hs2 : ({x, y} : Finset (Fin n)) ⊆ T₂ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (Finset.mem_filter.mp h2).2.1
            · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_filter.mp h2).2.2
          rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
      rw [Finset.card_powersetCard, Nat.choose_one_right,
          Finset.card_sdiff_of_subset hsub_xyW, Finset.card_pair hxy] at hinj
      exact hinj
    · have hemp : 𝒯_xy = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun T hT ⟨hxT, hyT⟩ => hxyW ?_
        have hsubW := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
        exact ⟨hsubW hxT, hsubW hyT⟩
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  -- 2. Side residual families R_y (missing x, containing y) and R_x (missing y, containing x)
  let V' := V \ {x, y}
  let W' := W \ {x, y}
  have hW'V' : W' ⊆ V' := Finset.sdiff_subset_sdiff hWV (Finset.Subset.refl _)
  let Ry := (G.filter fun B => x ∉ B.val).image fun B => B.val.erase y
  let Rx := (G.filter fun B => y ∉ B.val).image fun B => B.val.erase x
  have hRy_tau : ∀ S ⊆ V', S.card < 2 → ∃ E ∈ Ry, Disjoint S E := by
    intro S hSV' hS2
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      obtain ⟨B, hBG, hxB⟩ := hno_ctr x hxV
      exact ⟨B.val.erase y, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hxB⟩),
        disjoint_empty_left' _⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have huV' : u ∈ V' := hSV' (Finset.mem_singleton_self u)
      obtain ⟨huV, hu_nxy⟩ := Finset.mem_sdiff.mp huV'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_nxy
      by_contra! hall_u
      have hxu_in : ({x, u} : Finset (Fin n)) ∈ transOn ℋ V 2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (Ne.symm hu_nxy.1)⟩, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxV
          · exact (Finset.mem_singleton.mp hz') ▸ huV
        · intro E hE
          obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
          by_cases hxB : x ∈ B.val
          · exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_insert_self x _, hxB⟩
          · have hnd := hall_u (B.val.erase y)
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hxB⟩))
            have hu_er : u ∈ B.val.erase y := by
              by_contra hnot
              exact hnd (Finset.disjoint_singleton_left.mpr hnot)
            exact Finset.not_disjoint_iff.mpr
              ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u), Finset.mem_of_mem_erase hu_er⟩
      rw [hE₂, Finset.mem_singleton] at hxu_in
      have hu_in : u ∈ ({x, y} : Finset (Fin n)) := hxu_in ▸ (by simp)
      simp [hu_nxy.1, hu_nxy.2] at hu_in
  have hRx_tau : ∀ S ⊆ V', S.card < 2 → ∃ E ∈ Rx, Disjoint S E := by
    intro S hSV' hS2
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      obtain ⟨B, hBG, hyB⟩ := hno_ctr y hyV
      exact ⟨B.val.erase x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hyB⟩),
        disjoint_empty_left' _⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have huV' : u ∈ V' := hSV' (Finset.mem_singleton_self u)
      obtain ⟨huV, hu_nxy⟩ := Finset.mem_sdiff.mp huV'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_nxy
      by_contra! hall_u
      have hyu_in : ({y, u} : Finset (Fin n)) ∈ transOn ℋ V 2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (Ne.symm hu_nxy.2)⟩, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hyV
          · exact (Finset.mem_singleton.mp hz') ▸ huV
        · intro E hE
          obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
          by_cases hyB : y ∈ B.val
          · exact Finset.not_disjoint_iff.mpr ⟨y, Finset.mem_insert_self y _, hyB⟩
          · have hnd := hall_u (B.val.erase x)
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hyB⟩))
            have hu_er : u ∈ B.val.erase x := by
              by_contra hnot
              exact hnd (Finset.disjoint_singleton_left.mpr hnot)
            exact Finset.not_disjoint_iff.mpr
              ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u), Finset.mem_of_mem_erase hu_er⟩
      rw [hE₂, Finset.mem_singleton] at hyu_in
      have hu_in : u ∈ ({x, y} : Finset (Fin n)) := hyu_in ▸ (by simp)
      simp [hu_nxy.1, hu_nxy.2] at hu_in
  have h𝒯_x_inj : 𝒯_x.card ≤ (transOn Ry V' 2).card := by
    refine (Finset.card_le_card_of_injOn (fun T => T.erase x) ?_ ?_).trans
      (Finset.card_le_card (transOn_mono_ground Ry hW'V' 2))
    · intro T hT
      obtain ⟨hT𝒯, hxT, hyT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
      obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hxT, hT3]⟩, ?_⟩
      · intro z hz
        obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz
        refine Finset.mem_sdiff.mpr ⟨hsubW hzT, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hzx, fun eq => hyT (eq ▸ hzT)⟩
      · intro E hE hd
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBf
        have hyB : y ∈ B.val := (hxy_hit B hBG).resolve_left hxB
        apply hhit B.val (Finset.mem_image_of_mem _ hBG)
        rw [← Finset.insert_erase hxT, ← Finset.insert_erase hyB]
        refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
        · simp [hxy, hxB]
        · exact Finset.disjoint_insert_right.mpr ⟨fun h => hyT (Finset.mem_of_mem_erase h), hd⟩
    · intro T₁ h1 T₂ h2 heq
      dsimp only at heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp h2).2.1, heq]
  have h𝒯_y_inj : 𝒯_y.card ≤ (transOn Rx V' 2).card := by
    refine (Finset.card_le_card_of_injOn (fun T => T.erase y) ?_ ?_).trans
      (Finset.card_le_card (transOn_mono_ground Rx hW'V' 2))
    · intro T hT
      obtain ⟨hT𝒯, hxT, hyT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
      obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hyT, hT3]⟩, ?_⟩
      · intro z hz
        obtain ⟨hzy, hzT⟩ := Finset.mem_erase.mp hz
        refine Finset.mem_sdiff.mpr ⟨hsubW hzT, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun eq => hxT (eq ▸ hzT), hzy⟩
      · intro E hE hd
        obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨hBG, hyB⟩ := Finset.mem_filter.mp hBf
        have hxB : x ∈ B.val := (hxy_hit B hBG).resolve_right hyB
        apply hhit B.val (Finset.mem_image_of_mem _ hBG)
        rw [← Finset.insert_erase hyT, ← Finset.insert_erase hxB]
        refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
        · simp [hxy.symm, hyB]
        · exact Finset.disjoint_insert_right.mpr ⟨fun h => hxT (Finset.mem_of_mem_erase h), hd⟩
    · intro T₁ h1 T₂ h2 heq
      dsimp only at heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2.2,
          ← Finset.insert_erase (Finset.mem_filter.mp h2).2.2, heq]
  have hRy_le9 : (transOn Ry V' 2).card ≤ 9 := by
    refine transOn_pow_bound Ry V' 3 2 hRy_tau fun E hE => ?_
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBf
    have hyB : y ∈ B.val := (hxy_hit B hBG).resolve_left hxB
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (by rw [Finset.card_erase_of_mem hyB, B.property])
  have hRx_le9 : (transOn Rx V' 2).card ≤ 9 := by
    refine transOn_pow_bound Rx V' 3 2 hRx_tau fun E hE => ?_
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hBG, hyB⟩ := Finset.mem_filter.mp hBf
    have hxB : x ∈ B.val := (hxy_hit B hBG).resolve_right hyB
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (by rw [Finset.card_erase_of_mem hxB, B.property])
  -- 3. Joint residual family R_xy for 𝒯_0
  let Rxy := G.image fun B => B.val \ {x, y}
  have h𝒯_0_sub : 𝒯_0 ⊆ transOn Rxy W' 3 := by
    intro T hT
    obtain ⟨hT𝒯, hxT, hyT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
    obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hT3⟩, ?_⟩
    · intro z hz
      refine Finset.mem_sdiff.mpr ⟨hsubW hz, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun eq => hxT (eq ▸ hz), fun eq => hyT (eq ▸ hz)⟩
    · intro E hE hd
      obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
      apply hhit B.val (Finset.mem_image_of_mem _ hBG)
      refine Finset.disjoint_left.mpr fun z hzT hzB => ?_
      have hzn : z ∉ ({x, y} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun eq => hxT (eq ▸ hzT), fun eq => hyT (eq ▸ hzT)⟩
      exact Finset.disjoint_left.mp hd hzT (Finset.mem_sdiff.mpr ⟨hzB, hzn⟩)
  have hRxy_tau : ∀ S ⊆ W', S.card < 3 → ∃ E ∈ Rxy, Disjoint S E := by
    intro S hSW' hS3
    have hSV' : S ⊆ V' := hSW'.trans hW'V'
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      obtain ⟨B, hBG⟩ := hG_ne
      exact ⟨B.val \ {x, y}, Finset.mem_image_of_mem _ hBG, disjoint_empty_left' _⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have huV : u ∈ V := (Finset.mem_sdiff.mp (hSV' (Finset.mem_singleton_self u))).1
      obtain ⟨B, hBG, huB⟩ := hno_ctr u huV
      exact ⟨B.val \ {x, y}, Finset.mem_image_of_mem _ hBG,
        Finset.disjoint_singleton_left.mpr fun h => huB (Finset.mem_sdiff.mp h).1⟩
    · by_contra! hall_S
      have hS_in : S ∈ transOn ℋ V 2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSV'.trans Finset.sdiff_subset, h2⟩, ?_⟩
        intro E hE
        obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
        have hnd := hall_S (B.val \ {x, y}) (Finset.mem_image_of_mem _ hBG)
        exact fun hd => hnd (hd.mono_right Finset.sdiff_subset)
      rw [hE₂, Finset.mem_singleton] at hS_in
      have hx_in : x ∈ V' := hSV' (hS_in ▸ (by simp))
      exact (Finset.mem_sdiff.mp hx_in).2 (by simp)
  have hRxy_k3 : ∀ E ∈ Rxy, (E ∩ W').card ≤ 3 := by
    intro E hE
    obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
    have hi1 : 1 ≤ (B.val ∩ {x, y}).card := by
      rcases hxy_hit B hBG with hxB | hyB
      · exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxB, by simp⟩⟩
      · exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hyB, by simp⟩⟩
    have hs3 : (B.val \ {x, y}).card ≤ 3 := by
      have he := Finset.card_sdiff_add_card_inter B.val {x, y}
      rw [B.property] at he; omega
    exact (Finset.card_le_card Finset.inter_subset_left).trans hs3
  by_cases hex_both : ∃ B₀ ∈ G, x ∈ B₀.val ∧ y ∈ B₀.val
  · -- Subcase 2a: B₀ contains both x and y -> |B₀ \ {x,y}| = 2 -> 𝒯_0.card ≤ 18
    obtain ⟨B₀, hB₀, hxB₀, hyB₀⟩ := hex_both
    have hE₀_mem : B₀.val \ {x, y} ∈ Rxy := Finset.mem_image_of_mem _ hB₀
    have hE₀_le2 : ((B₀.val \ {x, y}) ∩ W').card ≤ 2 := by
      have hsub_xy : ({x, y} : Finset (Fin n)) ⊆ B₀.val := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxB₀
        · exact (Finset.mem_singleton.mp hz') ▸ hyB₀
      exact (Finset.card_le_card Finset.inter_subset_left).trans
        (by rw [Finset.card_sdiff_of_subset hsub_xy, B₀.property, Finset.card_pair hxy])
    have h𝒯_0_le18 : 𝒯_0.card ≤ 18 :=
      (Finset.card_le_card h𝒯_0_sub).trans
        (transOn_first_witness_bound Rxy W' 2 3 2 hE₀_mem hE₀_le2 hRxy_tau hRxy_k3)
    have h1 := h𝒯_x_inj.trans hRy_le9
    have h2 := h𝒯_y_inj.trans hRx_le9
    omega
  · -- Subcase 2b: no member contains both x and y -> at least one of transOn Ry V' 2, transOn Rx V' 2 is empty!
    have h𝒯_0_le27 : 𝒯_0.card ≤ 27 :=
      (Finset.card_le_card h𝒯_0_sub).trans (transOn_pow_bound Rxy W' 3 3 hRxy_tau hRxy_k3)
    have hone_empty : transOn Ry V' 2 = ∅ ∨ transOn Rx V' 2 = ∅ := by
      by_contra! hboth_ne
      obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hboth_ne
      obtain ⟨he₁V', hhit_y⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂V', hhit_x⟩ := Finset.mem_filter.mp he₂
      obtain ⟨he₁_sub, he₁2⟩ := Finset.mem_powersetCard.mp he₁V'
      obtain ⟨he₂_sub, he₂2⟩ := Finset.mem_powersetCard.mp he₂V'
      by_cases heq12 : e₁ = e₂
      · have he₁_in : e₁ ∈ transOn ℋ V 2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨he₁_sub.trans Finset.sdiff_subset, he₁2⟩, ?_⟩
          intro E hE
          obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
          by_cases hxB : x ∈ B.val
          · have hyB : y ∉ B.val := fun hyB => hex_both ⟨B, hBG, hxB, hyB⟩
            have hnd := hhit_x (B.val.erase x) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hyB⟩))
            rw [← heq12] at hnd
            exact fun hd => hnd (hd.mono_right (Finset.erase_subset _ _))
          · have hnd := hhit_y (B.val.erase y) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hxB⟩))
            exact fun hd => hnd (hd.mono_right (Finset.erase_subset _ _))
        rw [hE₂, Finset.mem_singleton] at he₁_in
        have hx_in : x ∈ V' := he₁_sub (he₁_in ▸ (by simp))
        exact (Finset.mem_sdiff.mp hx_in).2 (by simp)
      · obtain ⟨M₁, M₂, hM⟩ := hwit.exists_markers
        have hi_lt2 : (e₁ ∩ e₂).card < 2 := by
          rw [← he₁2]
          exact Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs =>
            heq12 (Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_right) (by omega))⟩
        rcases (show (e₁ ∩ e₂).card = 1 ∨ (e₁ ∩ e₂).card = 0 by omega) with hi1 | hi0
        · -- |e₁ ∩ e₂| = 1: e₁ = {a, c}, e₂ = {c, d}, 5-point path [a, y, c, x, d]
          obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hi1
          have hc12 : c ∈ e₁ ∩ e₂ := hc_eq ▸ Finset.mem_singleton_self c
          obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc12
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (show (e₁.erase c).card = 1 by rw [Finset.card_erase_of_mem hc1, he₁2])
          obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (show (e₂.erase c).card = 1 by rw [Finset.card_erase_of_mem hc2, he₂2])
          have ha_er : a ∈ e₁.erase c := ha_eq ▸ Finset.mem_singleton_self a
          have hd_er : d ∈ e₂.erase c := hd_eq ▸ Finset.mem_singleton_self d
          obtain ⟨hac, ha1⟩ := Finset.mem_erase.mp ha_er
          obtain ⟨hdc, hd2⟩ := Finset.mem_erase.mp hd_er
          have had : a ≠ d := fun eq => by
            have : a ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨ha1, eq ▸ hd2⟩
            rw [hc_eq] at this
            exact hac (Finset.mem_singleton.mp this)
          have ha_nxy := (Finset.mem_sdiff.mp (he₁_sub ha1)).2
          have hc_nxy := (Finset.mem_sdiff.mp (he₁_sub hc1)).2
          have hd_nxy := (Finset.mem_sdiff.mp (he₂_sub hd2)).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_nxy hc_nxy hd_nxy
          have hnd5 : [a, y, c, x, d].Nodup := by
            simp [List.nodup_cons, ha_nxy.2, hac, ha_nxy.1, had, Ne.symm hc_nxy.2, hxy.symm,
              Ne.symm hd_nxy.2, hc_nxy.1, hdc.symm, Ne.symm hd_nxy.1]
          obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_five hn6 a y c x d hnd5 M₁ M₂
          obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
          obtain ⟨h_ay, h_yc, h_cx, h_xd⟩ := hpath A hAst
          by_cases hxA : x ∈ A.val
          · have hyA : y ∉ A.val := fun hyA => hex_both ⟨A, hAG, hxA, hyA⟩
            have hcA : c ∉ A.val := fun hcA => h_cx ⟨hcA, hxA⟩
            have hdA : d ∉ A.val := fun hdA => h_xd ⟨hxA, hdA⟩
            have hnd := hhit_x (A.val.erase x) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAG, hyA⟩))
            apply hnd
            rw [← Finset.insert_erase hc2, hd_eq]
            refine Finset.disjoint_insert_left.mpr ⟨fun h => hcA (Finset.mem_of_mem_erase h), ?_⟩
            exact Finset.disjoint_singleton_left.mpr fun h => hdA (Finset.mem_of_mem_erase h)
          · have hyA : y ∈ A.val := (hxy_hit A hAG).resolve_left hxA
            have haA : a ∉ A.val := fun haA => h_ay ⟨haA, hyA⟩
            have hcA : c ∉ A.val := fun hcA => h_yc ⟨hyA, hcA⟩
            have hnd := hhit_y (A.val.erase y) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAG, hxA⟩))
            apply hnd
            rw [← Finset.insert_erase hc1, ha_eq]
            refine Finset.disjoint_insert_left.mpr ⟨fun h => hcA (Finset.mem_of_mem_erase h), ?_⟩
            exact Finset.disjoint_singleton_left.mpr fun h => haA (Finset.mem_of_mem_erase h)
        · -- Disjoint e₁ e₂: e₁ = {a, b}, e₂ = {c, d}, two 3-paths [a, y, b] and [c, x, d]
          have hd12 : Disjoint e₁ e₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi0)
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he₁2
          obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he₂2
          have ha_nxy := (Finset.mem_sdiff.mp (he₁_sub (Finset.mem_insert_self a {b}))).2
          have hb_nxy := (Finset.mem_sdiff.mp (he₁_sub (by simp : b ∈ ({a, b} : Finset _)))).2
          have hc_nxy := (Finset.mem_sdiff.mp (he₂_sub (Finset.mem_insert_self c {d}))).2
          have hd_nxy := (Finset.mem_sdiff.mp (he₂_sub (by simp : d ∈ ({c, d} : Finset _)))).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_nxy hb_nxy hc_nxy hd_nxy
          have hac : a ≠ c := ne_of_disjoint_mem hd12 (by simp) (by simp)
          have had : a ≠ d := ne_of_disjoint_mem hd12 (by simp) (by simp)
          have hbc : b ≠ c := ne_of_disjoint_mem hd12 (by simp) (by simp)
          have hbd : b ≠ d := ne_of_disjoint_mem hd12 (by simp) (by simp)
          have hnd6 : [a, y, b, c, x, d].Nodup := by
            simp [List.nodup_cons, ha_nxy.2, hab, hac, ha_nxy.1, had, Ne.symm hb_nxy.2,
              Ne.symm hc_nxy.2, hxy.symm, Ne.symm hd_nxy.2, hbc, hb_nxy.1, hbd, hc_nxy.1,
              hcd, Ne.symm hd_nxy.1]
          obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_three_three a y b c x d hnd6 M₁ M₂
          obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
          obtain ⟨h_ay, h_yb, h_cx, h_xd⟩ := hpath A hAst
          by_cases hxA : x ∈ A.val
          · have hyA : y ∉ A.val := fun hyA => hex_both ⟨A, hAG, hxA, hyA⟩
            have hcA : c ∉ A.val := fun hcA => h_cx ⟨hcA, hxA⟩
            have hdA : d ∉ A.val := fun hdA => h_xd ⟨hxA, hdA⟩
            have hnd := hhit_x (A.val.erase x) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAG, hyA⟩))
            apply hnd
            refine Finset.disjoint_insert_left.mpr ⟨fun h => hcA (Finset.mem_of_mem_erase h), ?_⟩
            exact Finset.disjoint_singleton_left.mpr fun h => hdA (Finset.mem_of_mem_erase h)
          · have hyA : y ∈ A.val := (hxy_hit A hAG).resolve_left hxA
            have haA : a ∉ A.val := fun haA => h_ay ⟨haA, hyA⟩
            have hbA : b ∉ A.val := fun hbA => h_yb ⟨hyA, hbA⟩
            have hnd := hhit_y (A.val.erase y) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAG, hxA⟩))
            apply hnd
            refine Finset.disjoint_insert_left.mpr ⟨fun h => haA (Finset.mem_of_mem_erase h), ?_⟩
            exact Finset.disjoint_singleton_left.mpr fun h => hbA (Finset.mem_of_mem_erase h)
    rcases hone_empty with hemp_y | hemp_x
    · rw [hemp_y, Finset.card_empty] at h𝒯_x_inj
      have h2 := h𝒯_y_inj.trans hRx_le9
      omega
    · rw [hemp_x, Finset.card_empty] at h𝒯_y_inj
      have h1 := h𝒯_x_inj.trans hRy_le9
      omega

/-! ## 5. Branch 3: Triangle `E₂ = {{x, y}, {x, z}, {y, z}}` (`≤ 3w`) -/

theorem branch_triangle_le {n : ℕ} (hn6 : 6 ≤ n) (G : ColorFamily n)
    (hG_ne : G.Nonempty) (hwit : HasShortPathWitness G)
    (V : Finset (Fin n)) (hno_ctr : ∀ w ∈ V, ∃ A ∈ G, w ∉ A.val)
    (x y z : Fin n) (hxV : x ∈ V) (hyV : y ∈ V) (hzV : z ∈ V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hE₂ : transOn (G.image Subtype.val) V 2 = {{x, y}, {x, z}, {y, z}})
    (W : Finset (Fin n)) (hWV : W ⊆ V) (hw3 : 3 ≤ W.card) :
    (transOn (G.image Subtype.val) W 3).card ≤ 3 * W.card := by
  classical
  set ℋ := G.image Subtype.val
  set 𝒯 := transOn ℋ W 3
  let C₃ : Finset (Fin n) := {x, y, z}
  have hC₃_card : C₃.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]),
        Finset.card_singleton]
  have hG_core2 : ∀ B ∈ G, 2 ≤ (B.val ∩ C₃).card := by
    intro B hBG
    have h1 : ({x, y} : Finset (Fin n)) ∈ transOn ℋ V 2 := by rw [hE₂]; simp
    have h2 : ({x, z} : Finset (Fin n)) ∈ transOn ℋ V 2 := by rw [hE₂]; simp
    have h3 : ({y, z} : Finset (Fin n)) ∈ transOn ℋ V 2 := by rw [hE₂]; simp
    have hit1 := (Finset.mem_filter.mp h1).2 B.val (Finset.mem_image_of_mem _ hBG)
    have hit2 := (Finset.mem_filter.mp h2).2 B.val (Finset.mem_image_of_mem _ hBG)
    have hit3 := (Finset.mem_filter.mp h3).2 B.val (Finset.mem_image_of_mem _ hBG)
    by_cases hxB : x ∈ B.val
    · obtain ⟨w, hw_yz, hwB⟩ := Finset.not_disjoint_iff.mp hit3
      rcases Finset.mem_insert.mp hw_yz with hwy | hw'
      · rw [hwy] at hwB
        have hsub : ({x, y} : Finset (Fin n)) ⊆ B.val ∩ C₃ := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact Finset.mem_inter.mpr ⟨hxB, by simp [C₃]⟩
          · rw [Finset.mem_singleton.mp hq']; exact Finset.mem_inter.mpr ⟨hwB, by simp [C₃]⟩
        rw [← Finset.card_pair hxy]; exact Finset.card_le_card hsub
      · rw [Finset.mem_singleton.mp hw'] at hwB
        have hsub : ({x, z} : Finset (Fin n)) ⊆ B.val ∩ C₃ := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact Finset.mem_inter.mpr ⟨hxB, by simp [C₃]⟩
          · rw [Finset.mem_singleton.mp hq']; exact Finset.mem_inter.mpr ⟨hwB, by simp [C₃]⟩
        rw [← Finset.card_pair hxz]; exact Finset.card_le_card hsub
    · obtain ⟨w1, hw1_xy, hw1B⟩ := Finset.not_disjoint_iff.mp hit1
      obtain ⟨w2, hw2_xz, hw2B⟩ := Finset.not_disjoint_iff.mp hit2
      have hyB : y ∈ B.val := by
        rcases Finset.mem_insert.mp hw1_xy with rfl | h'
        · exact (hxB hw1B).elim
        · exact (Finset.mem_singleton.mp h') ▸ hw1B
      have hzB : z ∈ B.val := by
        rcases Finset.mem_insert.mp hw2_xz with rfl | h'
        · exact (hxB hw2B).elim
        · exact (Finset.mem_singleton.mp h') ▸ hw2B
      have hsub : ({y, z} : Finset (Fin n)) ⊆ B.val ∩ C₃ := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨hyB, by simp [C₃]⟩
        · rw [Finset.mem_singleton.mp hq']; exact Finset.mem_inter.mpr ⟨hzB, by simp [C₃]⟩
      rw [← Finset.card_pair hyz]; exact Finset.card_le_card hsub
  --Symmetric exclusion of T ∩ C₃ = {b} via [u, a, b, c, v]
  have no_single_core : ∀ (a b c : Fin n),
      b ∈ V → a ≠ b → a ≠ c → b ≠ c → C₃ = {a, b, c} →
      ∀ T ∈ 𝒯, T ∩ C₃ ≠ {b} := by
    intro a b c hbV hab hac hbc hC_eq T hT hTC_eq
    obtain ⟨M₁, M₂, hM⟩ := hwit.exists_markers
    obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT
    obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
    have hbT : b ∈ T := (Finset.mem_inter.mp (hTC_eq ▸ Finset.mem_singleton_self b)).1
    have her2 : (T.erase b).card = 2 := by rw [Finset.card_erase_of_mem hbT, hT3]
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp her2
    have hu_er : u ∈ T.erase b := huv_eq ▸ (by simp)
    have hv_er : v ∈ T.erase b := huv_eq ▸ (by simp)
    obtain ⟨hub, huT⟩ := Finset.mem_erase.mp hu_er
    obtain ⟨hvb, hvT⟩ := Finset.mem_erase.mp hv_er
    have hu_notC : u ∉ C₃ := fun huC => hub (Finset.mem_singleton.mp (hTC_eq ▸ Finset.mem_inter.mpr ⟨huT, huC⟩))
    have hv_notC : v ∉ C₃ := fun hvC => hvb (Finset.mem_singleton.mp (hTC_eq ▸ Finset.mem_inter.mpr ⟨hvT, hvC⟩))
    rw [hC_eq] at hu_notC hv_notC
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_notC hv_notC
    have hnd5 : [u, a, b, c, v].Nodup := by
      simp [List.nodup_cons, hu_notC.1, hub, hu_notC.2.2, huv, hab, hac, Ne.symm hv_notC.1,
        hbc, Ne.symm hv_notC.2.1, Ne.symm hv_notC.2.2]
    obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_five hn6 u a b c v hnd5 M₁ M₂
    obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
    obtain ⟨h_ua, h_ab, h_bc, h_cv⟩ := hpath A hAst
    have hA2 := hG_core2 A hAG
    rw [hC_eq] at hA2
    have hb_notA : b ∉ A.val := by
      intro hbA
      have ha_notA : a ∉ A.val := fun haA => h_ab ⟨haA, hbA⟩
      have hc_notA : c ∉ A.val := fun hcA => h_bc ⟨hbA, hcA⟩
      have hsub_b : A.val ∩ {a, b, c} ⊆ {b} := by
        intro q hq
        obtain ⟨hqA, hqC⟩ := Finset.mem_inter.mp hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqC ⊢
        rcases hqC with rfl | rfl | rfl
        · exact (ha_notA hqA).elim
        · rfl
        · exact (hc_notA hqA).elim
      have hle1 : (A.val ∩ {a, b, c}).card ≤ 1 := (Finset.card_le_card hsub_b).trans (by simp)
      omega
    have hac_inA : a ∈ A.val ∧ c ∈ A.val := by
      by_contra! hnot_both
      have hsub_1 : (A.val ∩ {a, b, c}).card ≤ 1 := by
        by_cases haA : a ∈ A.val
        · have hc_notA := hnot_both haA
          have hs : A.val ∩ {a, b, c} ⊆ {a} := by
            intro q hq
            obtain ⟨hqA, hqC⟩ := Finset.mem_inter.mp hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqC ⊢
            rcases hqC with rfl | rfl | rfl
            · rfl
            · exact (hb_notA hqA).elim
            · exact (hc_notA hqA).elim
          exact (Finset.card_le_card hs).trans (by simp)
        · have hs : A.val ∩ {a, b, c} ⊆ {c} := by
            intro q hq
            obtain ⟨hqA, hqC⟩ := Finset.mem_inter.mp hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqC ⊢
            rcases hqC with rfl | rfl | rfl
            · exact (haA hqA).elim
            · exact (hb_notA hqA).elim
            · rfl
          exact (Finset.card_le_card hs).trans (by simp)
      omega
    have hu_notA : u ∉ A.val := fun huA => h_ua ⟨huA, hac_inA.1⟩
    have hv_notA : v ∉ A.val := fun hvA => h_cv ⟨hac_inA.2, hvA⟩
    apply hhit A.val (Finset.mem_image_of_mem _ hAG)
    rw [← Finset.insert_erase hbT, huv_eq]
    refine Finset.disjoint_insert_left.mpr ⟨hb_notA, ?_⟩
    exact Finset.disjoint_insert_left.mpr ⟨hu_notA, Finset.disjoint_singleton_left.mpr hv_notA⟩
  have hno_one : ∀ T ∈ 𝒯, (T ∩ C₃).card ≠ 1 := by
    intro T hT h1
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hwC : w ∈ C₃ := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
    simp only [C₃, Finset.mem_insert, Finset.mem_singleton] at hwC
    rcases hwC with rfl | rfl | rfl
    · exact no_single_core y w z hxV hxy.symm hyz hxz
        (by ext q; simp [C₃, or_left_comm]) T hT hw_eq
    · exact no_single_core x w z hyV hxy hxz hyz rfl T hT hw_eq
    · exact no_single_core x w y hzV hxz hxy hyz.symm
        (by ext q; simp [C₃, or_comm]) T hT hw_eq
  -- Split 𝒯 into 𝒯_ge2 (|T ∩ C₃| ≥ 2) and 𝒯_0 (Disjoint T C₃)
  set 𝒯_ge2 := 𝒯.filter fun T => 2 ≤ (T ∩ C₃).card
  set 𝒯_0   := 𝒯.filter fun T => Disjoint T C₃
  have h𝒯_part : 𝒯.card = 𝒯_ge2.card + 𝒯_0.card := by
    have hp := Finset.card_filter_add_card_filter_not (s := 𝒯) (fun T => 2 ≤ (T ∩ C₃).card)
    have heq0 : 𝒯.filter (fun T => ¬ 2 ≤ (T ∩ C₃).card) = 𝒯_0 := by
      ext T
      simp only [𝒯_0, Finset.mem_filter]
      refine ⟨fun ⟨hT, hlt2⟩ => ⟨hT, ?_⟩, fun ⟨hT, hd⟩ => ⟨hT, ?_⟩⟩
      · have hne1 := hno_one T hT
        have h0 : (T ∩ C₃).card = 0 := by omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
        decide
    rw [heq0] at hp
    change 𝒯_ge2.card + 𝒯_0.card = 𝒯.card at hp
    omega
  -- Bound 𝒯_ge2.card ≤ 3 * (W.card - 3) + 1
  have h𝒯_ge2_le : 𝒯_ge2.card ≤ 3 * (W.card - 3) + 1 := by
    by_cases hC_sub_W : C₃ ⊆ W
    · set 𝒯_3 := 𝒯_ge2.filter fun T => T = C₃
      set 𝒯_2 := 𝒯_ge2.filter fun T => T ≠ C₃
      have hp32 := Finset.card_filter_add_card_filter_not (s := 𝒯_ge2) (fun T => T = C₃)
      have h3_le1 : 𝒯_3.card ≤ 1 := by
        have hs : 𝒯_3 ⊆ {C₃} := fun T hT => Finset.mem_singleton.mpr (Finset.mem_filter.mp hT).2
        exact (Finset.card_le_card hs).trans (by simp)
      have h2_le : 𝒯_2.card ≤ 3 * (W.card - 3) := by
        let Cand := C₃.powersetCard 2 ×ˢ (W \ C₃).powersetCard 1
        have hCand_card : Cand.card = 3 * (W.card - 3) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              hC₃_card, Finset.card_sdiff_of_subset hC_sub_W, hC₃_card]
          simp
        rw [← hCand_card]
        refine Finset.card_le_card_of_injOn (fun T => (T ∩ C₃, T \ C₃)) ?_ ?_
        · intro T hT
          obtain ⟨hT2, hTne⟩ := Finset.mem_filter.mp hT
          obtain ⟨hT𝒯, hge2⟩ := Finset.mem_filter.mp hT2
          obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT𝒯).1
          have hlt3 : (T ∩ C₃).card < 3 := by
            rw [← hC₃_card]
            refine Finset.card_lt_card ⟨Finset.inter_subset_right, fun hs => hTne ?_⟩
            exact Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_left)
              (by rw [hC₃_card, hT3]) |>.symm
          have hi2 : (T ∩ C₃).card = 2 := by omega
          have hd1 : (T \ C₃).card = 1 := by
            have he := Finset.card_sdiff_add_card_inter T C₃; omega
          refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hi2⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hsubW (Finset.Subset.refl _), hd1⟩⟩
        · intro T₁ _ T₂ _ heq
          have h1 : T₁ ∩ C₃ = T₂ ∩ C₃ := congrArg Prod.fst heq
          have h2 : T₁ \ C₃ = T₂ \ C₃ := congrArg Prod.snd heq
          rw [← Finset.sdiff_union_inter T₁ C₃, ← Finset.sdiff_union_inter T₂ C₃, h1, h2]
      change 𝒯_3.card + 𝒯_2.card = 𝒯_ge2.card at hp32
      omega
    · -- C₃ not contained in W -> (W ∩ C₃).card ≤ 2
      have hWC_lt3 : (W ∩ C₃).card < 3 := by
        rw [← hC₃_card]
        exact Finset.card_lt_card ⟨Finset.inter_subset_right,
          fun hs => hC_sub_W (hs.trans Finset.inter_subset_left)⟩
      by_cases hWC2 : (W ∩ C₃).card = 2
      · have hinj : 𝒯_ge2.card ≤ ((W \ (W ∩ C₃)).powersetCard 1).card := by
          refine Finset.card_le_card_of_injOn (fun T => T \ (W ∩ C₃)) ?_ ?_
          · intro T hT
            obtain ⟨hT𝒯, hge2⟩ := Finset.mem_filter.mp hT
            obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT𝒯).1
            have hTC_sub : T ∩ C₃ ⊆ W ∩ C₃ := Finset.inter_subset_inter hsubW (Finset.Subset.refl C₃)
            have hTC_eq : T ∩ C₃ = W ∩ C₃ :=
              Finset.eq_of_subset_of_card_le hTC_sub (by omega)
            have hWC_sub_T : W ∩ C₃ ⊆ T := hTC_eq ▸ Finset.inter_subset_left
            refine Finset.mem_powersetCard.mpr
              ⟨Finset.sdiff_subset_sdiff hsubW (Finset.Subset.refl _), ?_⟩
            rw [Finset.card_sdiff_of_subset hWC_sub_T, hT3, hWC2]
          · intro T₁ h1 T₂ h2 heq
            dsimp only at heq
            have hs1 : W ∩ C₃ ⊆ T₁ := by
              obtain ⟨hT𝒯, hge2⟩ := Finset.mem_filter.mp h1
              have hsubW := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT𝒯).1).1
              have hTC_eq : T₁ ∩ C₃ = W ∩ C₃ :=
                Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter hsubW (Finset.Subset.refl C₃)) (by omega)
              exact hTC_eq ▸ Finset.inter_subset_left
            have hs2 : W ∩ C₃ ⊆ T₂ := by
              obtain ⟨hT𝒯, hge2⟩ := Finset.mem_filter.mp h2
              have hsubW := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT𝒯).1).1
              have hTC_eq : T₂ ∩ C₃ = W ∩ C₃ :=
                Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter hsubW (Finset.Subset.refl C₃)) (by omega)
              exact hTC_eq ▸ Finset.inter_subset_left
            rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
        rw [Finset.card_powersetCard, Nat.choose_one_right,
            Finset.card_sdiff_of_subset Finset.inter_subset_left, hWC2] at hinj
        omega
      · have hemp : 𝒯_ge2 = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun T hT hge2 => ?_
          have hsubW := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
          have hle := Finset.card_le_card (Finset.inter_subset_inter hsubW (Finset.Subset.refl C₃))
          omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
  -- Bound 𝒯_0.card ≤ 2^3 = 8
  have h𝒯_0_le8 : 𝒯_0.card ≤ 8 := by
    let RC := G.image fun B => B.val \ C₃
    let W' := W \ C₃
    let V' := V \ C₃
    have hsub : 𝒯_0 ⊆ transOn RC W' 3 := by
      intro T hT
      obtain ⟨hT𝒯, hdC⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
      obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hT3⟩, ?_⟩
      · exact fun q hq => Finset.mem_sdiff.mpr ⟨hsubW hq, Finset.disjoint_left.mp hdC hq⟩
      · intro E hE hd
        obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
        apply hhit B.val (Finset.mem_image_of_mem _ hBG)
        refine Finset.disjoint_left.mpr fun q hqT hqB => ?_
        exact Finset.disjoint_left.mp hd hqT
          (Finset.mem_sdiff.mpr ⟨hqB, Finset.disjoint_left.mp hdC hqT⟩)
    have htau : ∀ S ⊆ W', S.card < 3 → ∃ E ∈ RC, Disjoint S E := by
      intro S hSW' hS3
      have hSV' : S ⊆ V' := hSW'.trans (Finset.sdiff_subset_sdiff hWV (Finset.Subset.refl _))
      rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]
        obtain ⟨B, hBG⟩ := hG_ne
        exact ⟨B.val \ C₃, Finset.mem_image_of_mem _ hBG, disjoint_empty_left' _⟩
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
        have huV : u ∈ V := (Finset.mem_sdiff.mp (hSV' (Finset.mem_singleton_self u))).1
        obtain ⟨B, hBG, huB⟩ := hno_ctr u huV
        exact ⟨B.val \ C₃, Finset.mem_image_of_mem _ hBG,
          Finset.disjoint_singleton_left.mpr fun h => huB (Finset.mem_sdiff.mp h).1⟩
      · by_contra! hall_S
        have hS_in : S ∈ transOn ℋ V 2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSV'.trans Finset.sdiff_subset, h2⟩, ?_⟩
          intro E hE
          obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
          exact fun hd => hall_S (B.val \ C₃) (Finset.mem_image_of_mem _ hBG)
            (hd.mono_right Finset.sdiff_subset)
        rw [hE₂] at hS_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS_in
        rcases hS_in with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp (hSV' (Finset.mem_insert_self x {y}))).2 (by simp [C₃])
        · exact (Finset.mem_sdiff.mp (hSV' (Finset.mem_insert_self x {z}))).2 (by simp [C₃])
        · exact (Finset.mem_sdiff.mp (hSV' (Finset.mem_insert_self y {z}))).2 (by simp [C₃])
    have hk2 : ∀ E ∈ RC, (E ∩ W').card ≤ 2 := by
      intro E hE
      obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
      have hge2 := hG_core2 B hBG
      have hs2 : (B.val \ C₃).card ≤ 2 := by
        have he := Finset.card_sdiff_add_card_inter B.val C₃
        rw [B.property] at he; omega
      exact (Finset.card_le_card Finset.inter_subset_left).trans hs2
    exact (Finset.card_le_card hsub).trans (transOn_pow_bound RC W' 2 3 htau hk2)
  omega

/-! ## 6. Branch 4: Multi-Edge Star (`≤ 4w + 10`) -/

theorem branch_multi_star_le {n : ℕ} (hn6 : 6 ≤ n) (G : ColorFamily n)
    (hiG : IsIntersecting G) (hwit : HasShortPathWitness G)
    (V : Finset (Fin n)) (hGV : ∀ A ∈ G, A.val ⊆ V)
    (hno_ctr : ∀ w ∈ V, ∃ A ∈ G, w ∉ A.val)
    (x y z : Fin n) (hxV : x ∈ V) (hyV : y ∈ V) (hzV : z ∈ V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy_E : {x, y} ∈ transOn (G.image Subtype.val) V 2)
    (hxz_E : {x, z} ∈ transOn (G.image Subtype.val) V 2)
    (hall_x : ∀ e ∈ transOn (G.image Subtype.val) V 2, x ∈ e)
    (W : Finset (Fin n)) (hWV : W ⊆ V) (hw5 : 5 ≤ W.card) :
    (transOn (G.image Subtype.val) W 3).card ≤ 4 * W.card + 10 := by
  classical
  set ℋ := G.image Subtype.val
  set 𝒯 := transOn ℋ W 3
  -- Fix a member A₀ ∈ G missing x (must contain both y and z)
  obtain ⟨A₀, hA₀, hxA₀⟩ := hno_ctr x hxV
  have hout_yz : ∀ B ∈ G, x ∉ B.val → y ∈ B.val ∧ z ∈ B.val := by
    intro B hBG hxB
    obtain ⟨w1, hw1, hw1B⟩ := Finset.not_disjoint_iff.mp
      ((Finset.mem_filter.mp hxy_E).2 B.val (Finset.mem_image_of_mem _ hBG))
    obtain ⟨w2, hw2, hw2B⟩ := Finset.not_disjoint_iff.mp
      ((Finset.mem_filter.mp hxz_E).2 B.val (Finset.mem_image_of_mem _ hBG))
    have hyB : y ∈ B.val := by
      rcases Finset.mem_insert.mp hw1 with rfl | h'
      · exact (hxB hw1B).elim
      · exact (Finset.mem_singleton.mp h') ▸ hw1B
    have hzB : z ∈ B.val := by
      rcases Finset.mem_insert.mp hw2 with rfl | h'
      · exact (hxB hw2B).elim
      · exact (Finset.mem_singleton.mp h') ▸ hw2B
    exact ⟨hyB, hzB⟩
  set 𝒯_in  := 𝒯.filter fun T => x ∈ T
  set 𝒯_out := 𝒯.filter fun T => x ∉ T
  have h𝒯_part : 𝒯_in.card + 𝒯_out.card = 𝒯.card :=
    Finset.card_filter_add_card_filter_not (s := 𝒯) (fun T => x ∈ T)
  -- 1. Bound 𝒯_in.card ≤ 4 * W.card - 14
  have h𝒯_in_le : 𝒯_in.card ≤ 4 * W.card - 14 := by
    by_cases hxW : x ∈ W
    · let Wx := W.erase x
      have hWx_card : Wx.card = W.card - 1 := Finset.card_erase_of_mem hxW
      have hinj : 𝒯_in.card ≤ (Wx.powersetCard 2 \ (Wx \ A₀.val).powersetCard 2).card := by
        refine Finset.card_le_card_of_injOn (fun T => T.erase x) ?_ ?_
        · intro T hT
          obtain ⟨hT𝒯, hxT⟩ := Finset.mem_filter.mp hT
          obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
          obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase x hsubW, by rw [Finset.card_erase_of_mem hxT, hT3]⟩, ?_⟩
          intro hmiss
          have hsub_diff := (Finset.mem_powersetCard.mp hmiss).1
          apply hhit A₀.val (Finset.mem_image_of_mem _ hA₀)
          rw [← Finset.insert_erase hxT]
          refine Finset.disjoint_insert_left.mpr ⟨hxA₀, ?_⟩
          exact Finset.disjoint_left.mpr fun q hq_er hqA =>
            (Finset.mem_sdiff.mp (hsub_diff hq_er)).2 hqA
        · intro T₁ h1 T₂ h2 heq
          dsimp only at heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
              ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
      rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono Finset.sdiff_subset),
          Finset.card_powersetCard, Finset.card_powersetCard] at hinj
      have hb_le4 : (Wx ∩ A₀.val).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans A₀.property.le
      have hsdiff_ge : W.card - 5 ≤ (Wx \ A₀.val).card := by
        have he := Finset.card_sdiff_add_card_inter Wx A₀.val
        omega
      have hch_ge : (W.card - 5).choose 2 ≤ (Wx \ A₀.val).card.choose 2 :=
        Nat.choose_le_choose 2 hsdiff_ge
      have hstep : 𝒯_in.card ≤ (W.card - 1).choose 2 - (W.card - 5).choose 2 := by
        rw [hWx_card] at hinj
        exact hinj.trans (Nat.sub_le_sub_left hch_ge _)
      have hdiff2 : (W.card - 1).choose 2 - (W.card - 5).choose 2 = 4 * W.card - 14 := by
        have hc1 : 2 * (W.card - 1).choose 2 = (W.card - 1) * (W.card - 2) := by
          have hd := (Nat.descFactorial_eq_factorial_mul_choose (W.card - 1) 2).symm
          simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at hd
          rw [show W.card - 1 - 1 = W.card - 2 by omega] at hd
          exact hd.trans (by ring)
        have hc2 : 2 * (W.card - 5).choose 2 = (W.card - 5) * (W.card - 6) := by
          by_cases hw6 : 6 ≤ W.card
          · have hd := (Nat.descFactorial_eq_factorial_mul_choose (W.card - 5) 2).symm
            simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at hd
            rw [show W.card - 5 - 1 = W.card - 6 by omega] at hd
            exact hd.trans (by ring)
          · have hw_eq5 : W.card = 5 := by omega
            rw [hw_eq5]; decide
        have hle2 : (W.card - 5).choose 2 ≤ (W.card - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        by_cases hw6 : 6 ≤ W.card
        · obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hw6
          rw [hd_eq] at hc1 hc2 hle2 ⊢
          rw [show 6 + d - 1 = 5 + d by omega] at hc1 hle2 ⊢
          rw [show 6 + d - 2 = 4 + d by omega] at hc1
          rw [show 6 + d - 5 = 1 + d by omega] at hc2 hle2 ⊢
          rw [show 6 + d - 6 = d by omega] at hc2
          have hid : (1 + d) * d + 2 * (4 * (6 + d) - 14) = (5 + d) * (4 + d) := by
            rw [show 4 * (6 + d) - 14 = 10 + 4 * d by omega]; ring
          omega
        · have hw_eq5 : W.card = 5 := by omega
          rw [hw_eq5]; decide
      exact hstep.trans hdiff2.le
    · have hemp : 𝒯_in = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun T hT hxT => hxW ?_
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1 hxT
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  -- 2. Link family ℒ = {B.val.erase x : B ∈ G, x ∈ B.val} has τ_{V \ {x}}(ℒ) ≥ 3
  let Vx := V.erase x
  let Wx := W.erase x
  have hWxVx : Wx ⊆ Vx := Finset.erase_subset_erase x hWV
  let ℒ := (G.filter fun B => x ∈ B.val).image fun B => B.val.erase x
  have hℒ_ne : ℒ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨B, hBG, hyB⟩ := hno_ctr y hyV
    by_cases hxB : x ∈ B.val
    · have hmem : B.val.erase x ∈ ℒ :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hxB⟩)
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · exact hyB (hout_yz B hBG hxB).1
  have hℒ_props : ∀ L ∈ ℒ, L.card = 3 ∧ L ⊆ Vx ∧ ¬ Disjoint L A₀.val := by
    intro L hL
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBf
    refine ⟨by rw [Finset.card_erase_of_mem hxB, B.property],
      Finset.erase_subset_erase x (hGV B hBG), ?_⟩
    intro hd
    have hBA₀ : B ≠ A₀ := fun eq => hxA₀ (eq ▸ hxB)
    apply hBA₀
    refine hiG hBG hA₀ ?_
    change Disjoint B.val A₀.val
    rw [← Finset.insert_erase hxB]
    exact Finset.disjoint_insert_left.mpr ⟨hxA₀, hd⟩
  have hℒ_no_two : ∀ e ⊆ Vx, e.card = 2 → ∃ L ∈ ℒ, Disjoint e L := by
    intro e heVx he2
    by_contra! hall_L
    by_cases he_yz : e = {y, z}
    · have hyz_in : ({y, z} : Finset (Fin n)) ∈ transOn ℋ V 2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hyz⟩, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hyV
          · exact (Finset.mem_singleton.mp hq') ▸ hzV
        · intro E hE
          obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hE
          by_cases hxB : x ∈ B.val
          · have hnd := hall_L (B.val.erase x)
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBG, hxB⟩))
            rw [he_yz] at hnd
            exact fun hd => hnd (hd.mono_right (Finset.erase_subset _ _))
          · exact Finset.not_disjoint_iff.mpr ⟨y, by simp, (hout_yz B hBG hxB).1⟩
      have hx_in := hall_x {y, z} hyz_in
      simp [hxy, hxz] at hx_in
    · obtain ⟨M₁, M₂, hM⟩ := hwit.exists_markers
      have hi_lt2 : (e ∩ {y, z}).card < 2 := by
        rw [← he2]
        exact Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs =>
          he_yz (Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_right)
            (by rw [Finset.card_pair hyz, he2]))⟩
      rcases (show (e ∩ {y, z}).card = 0 ∨ (e ∩ {y, z}).card = 1 by omega) with hi0 | hi1
      · -- Disjoint e {y, z}: [u, x, v] + [y, z]
        have hd_eyz : Disjoint e {y, z} :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi0)
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
        have hux : u ≠ x := (Finset.mem_erase.mp (heVx (Finset.mem_insert_self u {v}))).1
        have hvx : v ≠ x := (Finset.mem_erase.mp (heVx (by simp : v ∈ ({u, v} : Finset _)))).1
        have huy : u ≠ y := ne_of_disjoint_mem hd_eyz (by simp) (by simp)
        have huz : u ≠ z := ne_of_disjoint_mem hd_eyz (by simp) (by simp)
        have hvy : v ≠ y := ne_of_disjoint_mem hd_eyz (by simp) (by simp)
        have hvz : v ≠ z := ne_of_disjoint_mem hd_eyz (by simp) (by simp)
        have hnd5 : [u, x, v, y, z].Nodup := by
          simp [List.nodup_cons, hux, huv, huy, huz, hvx.symm, hxy, hxz, hvy, hvz, hyz]
        obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_three_two hn6 u x v y z hnd5 M₁ M₂
        obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
        obtain ⟨h_ux, h_xv, h_yz⟩ := hpath A hAst
        by_cases hxA : x ∈ A.val
        · have huA : u ∉ A.val := fun huA => h_ux ⟨huA, hxA⟩
          have hvA : v ∉ A.val := fun hvA => h_xv ⟨hxA, hvA⟩
          apply hall_L (A.val.erase x)
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAG, hxA⟩))
          refine Finset.disjoint_insert_left.mpr ⟨fun h => huA (Finset.mem_of_mem_erase h), ?_⟩
          exact Finset.disjoint_singleton_left.mpr fun h => hvA (Finset.mem_of_mem_erase h)
        · exact h_yz (hout_yz A hAG hxA)
      · -- |e ∩ {y, z}| = 1: e = {a, w'}, {y, z} = {b, a}, 4-point path [b, a, x, w']
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hi1
        have ha_in : a ∈ e ∩ {y, z} := ha_eq ▸ Finset.mem_singleton_self a
        obtain ⟨hae, ha_yz⟩ := Finset.mem_inter.mp ha_in
        obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp
          (show (e.erase a).card = 1 by rw [Finset.card_erase_of_mem hae, he2])
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp
          (show (({y, z} : Finset (Fin n)).erase a).card = 1 by
            rw [Finset.card_erase_of_mem ha_yz, Finset.card_pair hyz])
        have hw'_er : w' ∈ e.erase a := hw'_eq ▸ Finset.mem_singleton_self w'
        have hb_er : b ∈ ({y, z} : Finset (Fin n)).erase a := hb_eq ▸ Finset.mem_singleton_self b
        obtain ⟨hw'a, hw'e⟩ := Finset.mem_erase.mp hw'_er
        obtain ⟨hba, hb_yz⟩ := Finset.mem_erase.mp hb_er
        have he_eq : e = {a, w'} := by rw [← Finset.insert_erase hae, hw'_eq]
        have hyz_eq : ({y, z} : Finset (Fin n)) = {a, b} := by rw [← Finset.insert_erase ha_yz, hb_eq]
        have hw'b : w' ≠ b := fun eq => by
          have : w' ∈ e ∩ {y, z} := Finset.mem_inter.mpr ⟨hw'e, eq ▸ hb_yz⟩
          rw [ha_eq] at this
          exact hw'a (Finset.mem_singleton.mp this)
        have hax : a ≠ x := (Finset.mem_erase.mp (heVx hae)).1
        have hw'x : w' ≠ x := (Finset.mem_erase.mp (heVx hw'e)).1
        have hbx : b ≠ x := by
          rcases Finset.mem_insert.mp hb_yz with rfl | h'
          · exact hxy.symm
          · exact (Finset.mem_singleton.mp h') ▸ hxz.symm
        have hnd4 : [b, a, x, w'].Nodup := by
          simp [List.nodup_cons, hba, hbx, hw'b.symm, hax, hw'a.symm, hw'x.symm]
        obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_four hn6 b a x w' hnd4 M₁ M₂
        obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
        obtain ⟨h_ba, h_ax, h_xw'⟩ := hpath A hAst
        by_cases hxA : x ∈ A.val
        · have haA : a ∉ A.val := fun haA => h_ax ⟨haA, hxA⟩
          have hw'A : w' ∉ A.val := fun hw'A => h_xw' ⟨hxA, hw'A⟩
          apply hall_L (A.val.erase x)
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAG, hxA⟩))
          rw [he_eq]
          refine Finset.disjoint_insert_left.mpr ⟨fun h => haA (Finset.mem_of_mem_erase h), ?_⟩
          exact Finset.disjoint_singleton_left.mpr fun h => hw'A (Finset.mem_of_mem_erase h)
        · obtain ⟨hyA, hzA⟩ := hout_yz A hAG hxA
          have hab_sub : ({a, b} : Finset (Fin n)) ⊆ A.val := by
            rw [← hyz_eq]
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hyA
            · exact (Finset.mem_singleton.mp hq') ▸ hzA
          exact h_ba ⟨hab_sub (by simp), hab_sub (by simp)⟩
  have hℒ_tau : ∀ S ⊆ Vx, S.card < 3 → ∃ L ∈ ℒ, Disjoint S L := by
    intro S hSVx hS3
    rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      obtain ⟨L, hL⟩ := hℒ_ne
      exact ⟨L, hL, disjoint_empty_left' _⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have huVx : u ∈ Vx := hSVx (Finset.mem_singleton_self u)
      have hV_ge5 : 5 ≤ V.card := hw5.trans (Finset.card_le_card hWV)
      have hVx_er_pos : 0 < (Vx.erase u).card := by
        rw [Finset.card_erase_of_mem huVx, Finset.card_erase_of_mem hxV]
        omega
      obtain ⟨v, hv_er⟩ := Finset.card_pos.mp hVx_er_pos
      obtain ⟨hvu, hvVx⟩ := Finset.mem_erase.mp hv_er
      have huv_sub : ({u, v} : Finset (Fin n)) ⊆ Vx := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact huVx
        · exact (Finset.mem_singleton.mp hq') ▸ hvVx
      obtain ⟨L, hL, hd_uv⟩ := hℒ_no_two {u, v} huv_sub (Finset.card_pair hvu.symm)
      exact ⟨L, hL, hd_uv.mono_left (by simp)⟩
    · exact hℒ_no_two S hSVx h2
  -- 3. Bound 𝒯_out.card ≤ 24
  have h𝒯_out_props : ∀ T ∈ 𝒯_out,
      T.card = 3 ∧ T ⊆ Wx ∧ (∀ L ∈ ℒ, ¬ Disjoint T L) ∧ ¬ Disjoint T A₀.val := by
    intro T hT
    obtain ⟨hT𝒯, hxT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTW, hhit⟩ := Finset.mem_filter.mp hT𝒯
    obtain ⟨hsubW, hT3⟩ := Finset.mem_powersetCard.mp hTW
    refine ⟨hT3, fun q hq => Finset.mem_erase.mpr ⟨fun eq => hxT (eq ▸ hq), hsubW hq⟩, ?_,
      hhit A₀.val (Finset.mem_image_of_mem _ hA₀)⟩
    intro L hL hd
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hBG, hxB⟩ := Finset.mem_filter.mp hBf
    apply hhit B.val (Finset.mem_image_of_mem _ hBG)
    rw [← Finset.insert_erase hxB]
    exact Finset.disjoint_insert_right.mpr ⟨hxT, hd⟩
  have h𝒯_out_le24 : 𝒯_out.card ≤ 24 := by
    by_cases hℒ_disj : ∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, L₁ ≠ L₂ → Disjoint L₁ L₂
    · -- Subcase 4a: ℒ pairwise disjoint -> |ℒ| ≥ 3, pick 3 disjoint triples -> ≤ 27 - 4 = 23 ≤ 24
      have hℒ_ge3 : 3 ≤ ℒ.card := by
        by_contra! hlt3
        rcases (show ℒ.card = 0 ∨ ℒ.card = 1 ∨ ℒ.card = 2 by omega) with h0 | h1 | h2
        · exact hℒ_ne.ne_empty (Finset.card_eq_zero.mp h0)
        · obtain ⟨L₁, hL_eq⟩ := Finset.card_eq_one.mp h1
          have hL₁_in : L₁ ∈ ℒ := hL_eq ▸ Finset.mem_singleton_self L₁
          obtain ⟨u, huL₁⟩ := Finset.card_pos.mp (by rw [(hℒ_props L₁ hL₁_in).1]; decide)
          have huVx : ({u} : Finset (Fin n)) ⊆ Vx :=
            Finset.singleton_subset_iff.mpr ((hℒ_props L₁ hL₁_in).2.1 huL₁)
          obtain ⟨L', hL', hd⟩ := hℒ_tau {u} huVx (by simp)
          rw [hL_eq, Finset.mem_singleton] at hL'
          exact Finset.disjoint_singleton_left.mp hd (hL' ▸ huL₁)
        · obtain ⟨L₁, L₂, hne12, hL_eq⟩ := Finset.card_eq_two.mp h2
          have hL₁_in : L₁ ∈ ℒ := hL_eq ▸ (by simp)
          have hL₂_in : L₂ ∈ ℒ := hL_eq ▸ (by simp)
          obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [(hℒ_props L₁ hL₁_in).1]; decide)
          obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [(hℒ_props L₂ hL₂_in).1]; decide)
          have huv_sub : ({u₁, u₂} : Finset (Fin n)) ⊆ Vx := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact (hℒ_props L₁ hL₁_in).2.1 hu₁
            · exact (Finset.mem_singleton.mp hq') ▸ ((hℒ_props L₂ hL₂_in).2.1 hu₂)
          have huv_lt3 : ({u₁, u₂} : Finset (Fin n)).card < 3 :=
            Nat.lt_of_le_of_lt (Finset.card_insert_le u₁ {u₂}) (by simp)
          obtain ⟨L', hL', hd⟩ := hℒ_tau {u₁, u₂} huv_sub huv_lt3
          rw [hL_eq] at hL'
          rcases Finset.mem_insert.mp hL' with rfl | h'
          · exact Finset.disjoint_left.mp hd (by simp) hu₁
          · rw [Finset.mem_singleton.mp h'] at hd
            exact Finset.disjoint_left.mp hd (by simp) hu₂
      obtain ⟨ℒ₃, hℒ₃_sub, hℒ₃_3⟩ := Finset.exists_subset_card_eq hℒ_ge3
      obtain ⟨L₁, L₂, L₃, h12, h13, h23, hℒ₃_eq⟩ := Finset.card_eq_three.mp hℒ₃_3
      have hL₁ : L₁ ∈ ℒ := hℒ₃_sub (hℒ₃_eq ▸ by simp)
      have hL₂ : L₂ ∈ ℒ := hℒ₃_sub (hℒ₃_eq ▸ by simp)
      have hL₃ : L₃ ∈ ℒ := hℒ₃_sub (hℒ₃_eq ▸ by simp)
      have hd12 : Disjoint L₁ L₂ := hℒ_disj L₁ hL₁ L₂ hL₂ h12
      have hd13 : Disjoint L₁ L₃ := hℒ_disj L₁ hL₁ L₃ hL₃ h13
      have hd23 : Disjoint L₂ L₃ := hℒ_disj L₂ hL₂ L₃ hL₃ h23
      let mk3 : (Fin n × Fin n) × Fin n → Finset (Fin n) := fun p => {p.1.1, p.1.2, p.2}
      let Prod3 := ((L₁ ×ˢ L₂) ×ˢ L₃).image mk3
      have hProd3_le : Prod3.card ≤ 27 :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_product,
              (hℒ_props L₁ hL₁).1, (hℒ_props L₂ hL₂).1, (hℒ_props L₃ hL₃).1])
      let D₁ := L₁ \ A₀.val
      let D₂ := L₂ \ A₀.val
      let D₃ := L₃ \ A₀.val
      let Miss3 := ((D₁ ×ˢ D₂) ×ˢ D₃).image mk3
      have hMiss3_sub : Miss3 ⊆ Prod3 := Finset.image_subset_image
        (Finset.product_subset_product (Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset)
          Finset.sdiff_subset)
      have hMiss3_card : Miss3.card = D₁.card * D₂.card * D₃.card := by
        rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product]
        intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp₁_12, h1c⟩ := Finset.mem_product.mp hp₁
        obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁_12
        obtain ⟨hp₂_12, h2c⟩ := Finset.mem_product.mp hp₂
        obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂_12
        have h1L₁ := (Finset.mem_sdiff.mp h1a).1; have h1L₂ := (Finset.mem_sdiff.mp h1b).1; have h1L₃ := (Finset.mem_sdiff.mp h1c).1
        have h2L₁ := (Finset.mem_sdiff.mp h2a).1; have h2L₂ := (Finset.mem_sdiff.mp h2b).1; have h2L₃ := (Finset.mem_sdiff.mp h2c).1
        have eq1 : p₁.1.1 = p₂.1.1 := by
          have hm : p₁.1.1 ∈ mk3 p₂ := heq ▸ (by simp [mk3])
          simp only [mk3, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact h
          · exact (Finset.disjoint_left.mp hd12 h1L₁ (h ▸ h2L₂)).elim
          · exact (Finset.disjoint_left.mp hd13 h1L₁ (h ▸ h2L₃)).elim
        have eq2 : p₁.1.2 = p₂.1.2 := by
          have hm : p₁.1.2 ∈ mk3 p₂ := heq ▸ (by simp [mk3])
          simp only [mk3, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact (Finset.disjoint_left.mp hd12 (h ▸ h2L₁) h1L₂).elim
          · exact h
          · exact (Finset.disjoint_left.mp hd23 h1L₂ (h ▸ h2L₃)).elim
        have eq3 : p₁.2 = p₂.2 := by
          have hm : p₁.2 ∈ mk3 p₂ := heq ▸ (by simp [mk3])
          simp only [mk3, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact (Finset.disjoint_left.mp hd13 (h ▸ h2L₁) h1L₃).elim
          · exact (Finset.disjoint_left.mp hd23 (h ▸ h2L₂) h1L₃).elim
          · exact h
        exact Prod.ext (Prod.ext eq1 eq2) eq3
      have hMiss3_ge4 : 4 ≤ Miss3.card := by
        let a₁ := (L₁ ∩ A₀.val).card
        let a₂ := (L₂ ∩ A₀.val).card
        let a₃ := (L₃ ∩ A₀.val).card
        have ha₁_def : (L₁ ∩ A₀.val).card = a₁ := rfl
        have ha₂_def : (L₂ ∩ A₀.val).card = a₂ := rfl
        have ha₃_def : (L₃ ∩ A₀.val).card = a₃ := rfl
        have ha₁_pos : 1 ≤ a₁ := card_inter_pos_of_not_disjoint (hℒ_props L₁ hL₁).2.2
        have ha₂_pos : 1 ≤ a₂ := card_inter_pos_of_not_disjoint (hℒ_props L₂ hL₂).2.2
        have ha₃_pos : 1 ≤ a₃ := card_inter_pos_of_not_disjoint (hℒ_props L₃ hL₃).2.2
        have hsum_le4 : a₁ + a₂ + a₃ ≤ 4 := by
          have hd_a12 : Disjoint (L₁ ∩ A₀.val) (L₂ ∩ A₀.val) :=
            hd12.mono Finset.inter_subset_left Finset.inter_subset_left
          have hd_a12_3 : Disjoint ((L₁ ∩ A₀.val) ∪ (L₂ ∩ A₀.val)) (L₃ ∩ A₀.val) :=
            Finset.disjoint_union_left.mpr ⟨hd13.mono Finset.inter_subset_left Finset.inter_subset_left,
              hd23.mono Finset.inter_subset_left Finset.inter_subset_left⟩
          have hsub_A : ((L₁ ∩ A₀.val) ∪ (L₂ ∩ A₀.val)) ∪ (L₃ ∩ A₀.val) ⊆ A₀.val :=
            Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
              Finset.inter_subset_right
          have hle := Finset.card_le_card hsub_A
          rw [Finset.card_union_of_disjoint hd_a12_3, Finset.card_union_of_disjoint hd_a12,
              A₀.property, ha₁_def, ha₂_def, ha₃_def] at hle
          exact hle
        have hD1 : D₁.card = 3 - a₁ := by
          have he := Finset.card_sdiff_add_card_inter L₁ A₀.val
          change D₁.card + (L₁ ∩ A₀.val).card = L₁.card at he
          rw [(hℒ_props L₁ hL₁).1, ha₁_def] at he; omega
        have hD2 : D₂.card = 3 - a₂ := by
          have he := Finset.card_sdiff_add_card_inter L₂ A₀.val
          change D₂.card + (L₂ ∩ A₀.val).card = L₂.card at he
          rw [(hℒ_props L₂ hL₂).1, ha₂_def] at he; omega
        have hD3 : D₃.card = 3 - a₃ := by
          have he := Finset.card_sdiff_add_card_inter L₃ A₀.val
          change D₃.card + (L₃ ∩ A₀.val).card = L₃.card at he
          rw [(hℒ_props L₃ hL₃).1, ha₃_def] at he; omega
        rw [hMiss3_card, hD1, hD2, hD3]
        have hcases : (a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1) ∨ (a₁ = 2 ∧ a₂ = 1 ∧ a₃ = 1) ∨
            (a₁ = 1 ∧ a₂ = 2 ∧ a₃ = 1) ∨ (a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 2) := by omega
        rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp only [h1, h2, h3]; decide
        · simp only [h1, h2, h3]; decide
        · simp only [h1, h2, h3]; decide
        · simp only [h1, h2, h3]; decide
      have h𝒯_sub_diff : 𝒯_out ⊆ Prod3 \ Miss3 := by
        intro T hT
        obtain ⟨hT3, _, hhitℒ, hhitA₀⟩ := h𝒯_out_props T hT
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · obtain ⟨u₁, hu₁T, hu₁L⟩ := Finset.not_disjoint_iff.mp (hhitℒ L₁ hL₁)
          obtain ⟨u₂, hu₂T, hu₂L⟩ := Finset.not_disjoint_iff.mp (hhitℒ L₂ hL₂)
          obtain ⟨u₃, hu₃T, hu₃L⟩ := Finset.not_disjoint_iff.mp (hhitℒ L₃ hL₃)
          have hu12 : u₁ ≠ u₂ := fun eq => Finset.disjoint_left.mp hd12 hu₁L (eq ▸ hu₂L)
          have hu13 : u₁ ≠ u₃ := fun eq => Finset.disjoint_left.mp hd13 hu₁L (eq ▸ hu₃L)
          have hu23 : u₂ ≠ u₃ := fun eq => Finset.disjoint_left.mp hd23 hu₂L (eq ▸ hu₃L)
          have hT_eq : T = {u₁, u₂, u₃} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl
              · exact hu₁T
              · exact hu₂T
              · exact hu₃T
            · rw [hT3, Finset.card_insert_of_notMem (by simp [hu12, hu13]),
                  Finset.card_pair hu23]
          rw [hT_eq]
          exact Finset.mem_image.mpr ⟨((u₁, u₂), u₃),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu₁L, hu₂L⟩, hu₃L⟩, rfl⟩
        · intro hmiss
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmiss
          obtain ⟨hp12, hp3⟩ := Finset.mem_product.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
          apply hhitA₀
          simp only [mk3]
          refine Finset.disjoint_insert_left.mpr ⟨(Finset.mem_sdiff.mp hp1).2, ?_⟩
          exact Finset.disjoint_insert_left.mpr ⟨(Finset.mem_sdiff.mp hp2).2,
            Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hp3).2⟩
      have hle := Finset.card_le_card h𝒯_sub_diff
      rw [Finset.card_sdiff_of_subset hMiss3_sub] at hle
      omega
    · -- Subcase 4b: ∃ L₁ ≠ L₂ ∈ ℒ intersecting in r ∈ {1, 2} points -> double count gives (27 + 21)/2 = 24
      push Not at hℒ_disj
      obtain ⟨L₁, hL₁, L₂, hL₂, hne12, hnd12⟩ := hℒ_disj
      have hL₁_3 := (hℒ_props L₁ hL₁).1
      have hL₂_3 := (hℒ_props L₂ hL₂).1
      set r := (L₁ ∩ L₂).card
      have hr_def : (L₁ ∩ L₂).card = r := rfl
      have hr_pos : 1 ≤ r := card_inter_pos_of_not_disjoint hnd12
      have hr_lt3 : r < 3 := by
        rw [← hL₁_3]
        exact Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs =>
          hne12 (Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_right) (by omega))⟩
      have hdc := double_count_over_member 𝒯_out L₁
        (fun T hT => (h𝒯_out_props T hT).2.2.1 L₁ hL₁)
      have hℒu_tau : ∀ u ∈ L₁, ∀ U' ⊆ Wx.erase u,
          ∀ S ⊆ U', S.card < 2 → ∃ E ∈ ℒ.filter (fun L => u ∉ L), Disjoint S E := by
        intro u huL₁ U' hU' S hSU' hS2
        have huVx : u ∈ Vx := (hℒ_props L₁ hL₁).2.1 huL₁
        have hSWx : S ⊆ Wx.erase u := hSU'.trans hU'
        have huS : u ∉ S := fun h => (Finset.mem_erase.mp (hSWx h)).1 rfl
        have hins_Vx : insert u S ⊆ Vx := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact huVx
          · exact hWxVx (Finset.mem_of_mem_erase (hSWx hqS))
        obtain ⟨L, hL, hd⟩ := hℒ_tau (insert u S) hins_Vx
          (by rw [Finset.card_insert_of_notMem huS]; omega)
        obtain ⟨huL, hdSL⟩ := Finset.disjoint_insert_left.mp hd
        exact ⟨L, Finset.mem_filter.mpr ⟨hL, huL⟩, hdSL⟩
      have hdeg_9 : ∀ u ∈ L₁, (𝒯_out.filter fun T => u ∈ T).card ≤ 9 := by
        intro u huL₁
        let ℒu := ℒ.filter fun L => u ∉ L
        have hinj : (𝒯_out.filter fun T => u ∈ T).card ≤
            (transOn ℒu (Wx.erase u) 2).card := by
          refine Finset.card_le_card_of_injOn (fun T => T.erase u) ?_ ?_
          · intro T hT
            obtain ⟨hT_out, huT⟩ := Finset.mem_filter.mp hT
            obtain ⟨hT3, hTWx, hhitℒ, _⟩ := h𝒯_out_props T hT_out
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase u hTWx, by rw [Finset.card_erase_of_mem huT, hT3]⟩, ?_⟩
            intro L hLu hd
            obtain ⟨hL, huL⟩ := Finset.mem_filter.mp hLu
            apply hhitℒ L hL
            rw [← Finset.insert_erase huT]
            exact Finset.disjoint_insert_left.mpr ⟨huL, hd⟩
          · intro T₁ h1 T₂ h2 heq
            dsimp only at heq
            rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
                ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
        have hpow : (transOn ℒu (Wx.erase u) 2).card ≤ 3 ^ 2 := by
          refine transOn_pow_bound ℒu (Wx.erase u) 3 2
            (hℒu_tau u huL₁ (Wx.erase u) (Finset.Subset.refl _)) fun L hLu => ?_
          exact (Finset.card_le_card Finset.inter_subset_left).trans
            (hℒ_props L (Finset.mem_filter.mp hLu).1).1.le
        exact hinj.trans hpow
      have hsum1 : (∑ u ∈ L₁, (𝒯_out.filter fun T => u ∈ T).card) ≤ 27 := by
        calc
          ∑ u ∈ L₁, (𝒯_out.filter fun T => u ∈ T).card ≤ ∑ _u ∈ L₁, 9 :=
            Finset.sum_le_sum hdeg_9
          _ = L₁.card * 9 := by simp
          _ = 27 := by rw [hL₁_3]
      have hsingle_diff : ∀ u ∈ L₁ \ L₂,
          (𝒯_out.filter fun T => T ∩ L₁ = {u}).card ≤ 3 * (3 - r) := by
        intro u hu_diff
        obtain ⟨huL₁, huL₂⟩ := Finset.mem_sdiff.mp hu_diff
        let ℒu := ℒ.filter fun L => u ∉ L
        let U' := Wx \ L₁
        have hU'_sub : U' ⊆ Wx.erase u := by
          intro q hq
          obtain ⟨hqWx, hqL₁⟩ := Finset.mem_sdiff.mp hq
          exact Finset.mem_erase.mpr ⟨fun eq => hqL₁ (eq ▸ huL₁), hqWx⟩
        have hinj : (𝒯_out.filter fun T => T ∩ L₁ = {u}).card ≤
            (transOn ℒu U' 2).card := by
          refine Finset.card_le_card_of_injOn (fun T => T.erase u) ?_ ?_
          · intro T hT
            obtain ⟨hT_out, hTL₁⟩ := Finset.mem_filter.mp hT
            have huT : u ∈ T := (Finset.mem_inter.mp (hTL₁ ▸ Finset.mem_singleton_self u)).1
            obtain ⟨hT3, hTWx, hhitℒ, _⟩ := h𝒯_out_props T hT_out
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem huT, hT3]⟩, ?_⟩
            · intro q hq
              obtain ⟨hqu, hqT⟩ := Finset.mem_erase.mp hq
              refine Finset.mem_sdiff.mpr ⟨hTWx hqT, fun hqL₁ => ?_⟩
              have hqin : q ∈ T ∩ L₁ := Finset.mem_inter.mpr ⟨hqT, hqL₁⟩
              rw [hTL₁] at hqin
              exact hqu (Finset.mem_singleton.mp hqin)
            · intro L hLu hd
              obtain ⟨hL, huL⟩ := Finset.mem_filter.mp hLu
              apply hhitℒ L hL
              rw [← Finset.insert_erase huT]
              exact Finset.disjoint_insert_left.mpr ⟨huL, hd⟩
          · intro T₁ h1 T₂ h2 heq
            dsimp only at heq
            have hu1 : u ∈ T₁ := (Finset.mem_inter.mp ((Finset.mem_filter.mp h1).2 ▸ Finset.mem_singleton_self u)).1
            have hu2 : u ∈ T₂ := (Finset.mem_inter.mp ((Finset.mem_filter.mp h2).2 ▸ Finset.mem_singleton_self u)).1
            rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, heq]
        have hL₂_mem : L₂ ∈ ℒu := Finset.mem_filter.mpr ⟨hL₂, huL₂⟩
        have hL₂_U' : (L₂ ∩ U').card ≤ 3 - r := by
          have hsub : L₂ ∩ U' ⊆ L₂ \ L₁ := by
            intro q hq
            obtain ⟨hqL₂, hqU'⟩ := Finset.mem_inter.mp hq
            exact Finset.mem_sdiff.mpr ⟨hqL₂, (Finset.mem_sdiff.mp hqU').2⟩
          have hsdiff_card : (L₂ \ L₁).card = 3 - r := by
            have he := Finset.card_sdiff_add_card_inter L₂ L₁
            rw [hL₂_3, Finset.inter_comm, hr_def] at he; omega
          exact (Finset.card_le_card hsub).trans hsdiff_card.le
        have hwit_bd := transOn_first_witness_bound ℒu U' (3 - r) 3 1 hL₂_mem hL₂_U'
          (hℒu_tau u huL₁ U' hU'_sub) (fun L hLu =>
            (Finset.card_le_card Finset.inter_subset_left).trans
              (hℒ_props L (Finset.mem_filter.mp hLu).1).1.le)
        rw [Nat.pow_one, Nat.mul_comm] at hwit_bd
        exact hinj.trans hwit_bd
      have hsum2 : (∑ u ∈ L₁, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card) ≤ 21 := by
        have hsplit : (∑ u ∈ L₁, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card) =
            (∑ u ∈ L₁ \ L₂, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card) +
            (∑ u ∈ L₁ ∩ L₂, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card) := by
          have hu := Finset.sdiff_union_inter L₁ L₂
          have hd := Finset.disjoint_sdiff_inter L₁ L₂
          have hs := Finset.sum_union hd (f := fun u => (𝒯_out.filter fun T => T ∩ L₁ = {u}).card)
          rw [hu] at hs
          exact hs
        rw [hsplit]
        have hs_diff : (∑ u ∈ L₁ \ L₂, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card) ≤
            (3 - r) * (3 * (3 - r)) := by
          have hc_diff : (L₁ \ L₂).card = 3 - r := by
            have he := Finset.card_sdiff_add_card_inter L₁ L₂
            rw [hL₁_3, hr_def] at he; omega
          calc
            ∑ u ∈ L₁ \ L₂, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card
              ≤ ∑ _u ∈ L₁ \ L₂, 3 * (3 - r) := Finset.sum_le_sum hsingle_diff
            _ = (L₁ \ L₂).card * (3 * (3 - r)) := by simp
            _ = (3 - r) * (3 * (3 - r)) := by rw [hc_diff]
        have hs_inter : (∑ u ∈ L₁ ∩ L₂, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card) ≤ r * 9 := by
          have hle_deg : ∀ u ∈ L₁ ∩ L₂,
              (𝒯_out.filter fun T => T ∩ L₁ = {u}).card ≤ 9 := by
            intro u hu12
            have hsub_f : (𝒯_out.filter fun T => T ∩ L₁ = {u}) ⊆
                (𝒯_out.filter fun T => u ∈ T) := by
              intro T hT
              obtain ⟨hT_out, hTL₁⟩ := Finset.mem_filter.mp hT
              exact Finset.mem_filter.mpr
                ⟨hT_out, (Finset.mem_inter.mp (hTL₁ ▸ Finset.mem_singleton_self u)).1⟩
            exact (Finset.card_le_card hsub_f).trans (hdeg_9 u (Finset.mem_inter.mp hu12).1)
          calc
            ∑ u ∈ L₁ ∩ L₂, (𝒯_out.filter fun T => T ∩ L₁ = {u}).card
              ≤ ∑ _u ∈ L₁ ∩ L₂, 9 := Finset.sum_le_sum hle_deg
            _ = r * 9 := by simp [r]
        rcases (show r = 1 ∨ r = 2 by omega) with hr1 | hr2
        · rw [hr1] at hs_diff hs_inter; omega
        · rw [hr2] at hs_diff hs_inter; omega
      omega
  omega

/-! ## The `4w + 10` bound for triple transversals on a subset of size `w` -/

/-- **Triple transversal bound.**
For `6 ≤ n`, any nonempty intersecting 4-family `G` supported on `V`, having no common point
in `V` and satisfying `HasShortPathWitness G`, and any `W ⊆ V` with `10 ≤ W.card`,
`(transOn (G.image Subtype.val) W 3).card ≤ 4 * W.card + 10`. -/
theorem centerless_three_transversals_le {n : ℕ} (hn6 : 6 ≤ n) (G : ColorFamily n)
    (hG_ne : G.Nonempty) (hiG : IsIntersecting G) (hwit : HasShortPathWitness G)
    (V : Finset (Fin n)) (hGV : ∀ A ∈ G, A.val ⊆ V)
    (hno_ctr : ∀ x ∈ V, ∃ A ∈ G, x ∉ A.val)
    (W : Finset (Fin n)) (hWV : W ⊆ V) (hw10 : 10 ≤ W.card) :
    (transOn (G.image Subtype.val) W 3).card ≤ 4 * W.card + 10 := by
  classical
  set E₂ := transOn (G.image Subtype.val) V 2
  by_cases hE₂_emp : E₂ = ∅
  · have h44 := branch_no_two_transversal_le_44 G hG_ne hiG V hGV hno_ctr hE₂_emp W hWV
    omega
  · have hE₂_ne : E₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE₂_emp
    have hE₂_sub : E₂ ⊆ V.powersetCard 2 := Finset.filter_subset _ _
    have hE₂_int : ∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, ¬ Disjoint e₁ e₂ :=
      fun e₁ h1 e₂ h2 => two_transversals_intersect hn6 G hiG hwit V h1 h2
    rcases intersecting_pairs_trichotomy V E₂ hE₂_sub hE₂_ne hE₂_int with
      ⟨x, hxV, y, hyV, hxy, hsingle⟩ |
      ⟨x, hxV, y, hyV, z, hzV, hxy, hxz, hyz, htri⟩ |
      ⟨x, hxV, y, hyV, z, hzV, hxy, hxz, hyz, hxy_E, hxz_E, hall_x⟩
    · have hw34 := branch_single_edge_le hn6 G hG_ne hiG hwit V hGV hno_ctr
        x y hxV hyV hxy hsingle W hWV (by omega)
      omega
    · have h3w := branch_triangle_le hn6 G hG_ne hwit V hno_ctr
        x y z hxV hyV hzV hxy hxz hyz htri W hWV (by omega)
      omega
    · exact branch_multi_star_le hn6 G hiG hwit V hGV hno_ctr
        x y z hxV hyV hzV hxy hxz hyz hxy_E hxz_E hall_x W hWV (by omega)

end K4.Single

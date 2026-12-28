import K4.Double.OrdinaryWaste

namespace K4.Double

-- ============================================================
-- Truncate leaf sets and separate repeated leaves without increasing excess.
-- ============================================================

def hitCount {m q : ℕ} (L : Fin q → Finset (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin q)).filter fun i => ¬ Disjoint (L i) S).card

def hitExcess {m q : ℕ} (V : Finset (Fin m)) (k b : ℕ) (L : Fin q → Finset (Fin m)) : ℕ :=
  ∑ S ∈ V.powersetCard k, (hitCount L S - b)

theorem hitExcess_mono {m q : ℕ} (V : Finset (Fin m)) (k b : ℕ)
    {L' L : Fin q → Finset (Fin m)} (hsub : ∀ i : Fin q, L' i ⊆ L i) :
    hitExcess V k b L' ≤ hitExcess V k b L := by
  unfold hitExcess hitCount
  refine Finset.sum_le_sum fun S _ => Nat.sub_le_sub_right (Finset.card_le_card ?_) b
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hd => ?_⟩
  exact (Finset.mem_filter.mp hi).2 (hd.mono_left (hsub i))

/-- Arbitrary leaf deletion to an exact total count `M` without increasing `hitExcess`. -/
theorem truncate_leaves {m q : ℕ} (L : Fin q → Finset (Fin m)) (M : ℕ)
    (hM : M ≤ ∑ i : Fin q, (L i).card) :
    ∃ L' : Fin q → Finset (Fin m),
      (∀ i : Fin q, L' i ⊆ L i) ∧ (∑ i : Fin q, (L' i).card) = M := by
  classical
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hM
  induction d generalizing L with
  | zero =>
    exact ⟨L, fun _ => Finset.Subset.refl _, by omega⟩
  | succ d ih =>
    have hpos : 0 < ∑ i : Fin q, (L i).card := by omega
    have hex_ne : ∃ i₀ : Fin q, (L i₀).Nonempty := by
      by_contra hall
      push Not at hall
      have h0 : (∑ i : Fin q, (L i).card) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.card_eq_zero.mpr (hall i)
      omega
    obtain ⟨i₀, x₀, hx₀⟩ := hex_ne
    let L₁ : Fin q → Finset (Fin m) := Function.update L i₀ ((L i₀).erase x₀)
    have hsub₁ : ∀ i : Fin q, L₁ i ⊆ L i := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [L₁, Finset.erase_subset]
      · simp [L₁, hi]
    have hsum₁ : (∑ i : Fin q, (L₁ i).card) = M + d := by
      have hsplit_L := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
        (fun i => (L i).card) (Finset.mem_univ i₀)
      have hsplit_L₁ := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
        (fun i => (L₁ i).card) (Finset.mem_univ i₀)
      have her_eq : ∑ i ∈ (Finset.univ : Finset (Fin q)).erase i₀, (L₁ i).card =
          ∑ i ∈ (Finset.univ : Finset (Fin q)).erase i₀, (L i).card :=
        Finset.sum_congr rfl fun i hi => by simp [L₁, (Finset.mem_erase.mp hi).1]
      have hi₀_card : (L₁ i₀).card + 1 = (L i₀).card := by
        simp only [L₁, Function.update_self]
        exact Finset.card_erase_add_one hx₀
      omega
    obtain ⟨L', hsub', hsum'⟩ := ih L₁ (by omega) hsum₁
    exact ⟨L', fun i => (hsub' i).trans (hsub₁ i), hsum'⟩

private def leafOverlap {m q : ℕ} (L : Fin q → Finset (Fin m)) : ℕ :=
  (∑ i : Fin q, (L i).card) - ((Finset.univ : Finset (Fin q)).biUnion L).card

/-- When `∑_i |L_i| ≤ |V|` and `L_i ⊆ V`, splitting
shared leaves into unused vertices of `V` produces pairwise-disjoint leaf sets `L'_i ⊆ V`
preserving each `|L'_i| = |L_i|` without increasing `hitExcess V k b`. -/
theorem leaf_split_min {m q : ℕ} (V : Finset (Fin m)) (k b : ℕ)
    (L : Fin q → Finset (Fin m))
    (hLV : ∀ i : Fin q, L i ⊆ V)
    (hsum_le : (∑ i : Fin q, (L i).card) ≤ V.card) :
    ∃ L' : Fin q → Finset (Fin m),
      (∀ i : Fin q, L' i ⊆ V) ∧
      (∀ i : Fin q, (L' i).card = (L i).card) ∧
      (∀ i j : Fin q, i ≠ j → Disjoint (L' i) (L' j)) ∧
      hitExcess V k b L' ≤ hitExcess V k b L := by
  classical
  suffices hmain : ∀ (ov : ℕ) (L : Fin q → Finset (Fin m)),
      leafOverlap L = ov →
      (∀ i : Fin q, L i ⊆ V) →
      (∑ i : Fin q, (L i).card) ≤ V.card →
      ∃ L' : Fin q → Finset (Fin m),
        (∀ i : Fin q, L' i ⊆ V) ∧
        (∀ i : Fin q, (L' i).card = (L i).card) ∧
        (∀ i j : Fin q, i ≠ j → Disjoint (L' i) (L' j)) ∧
        hitExcess V k b L' ≤ hitExcess V k b L from
    hmain (leafOverlap L) L rfl hLV hsum_le
  intro ov
  induction ov using Nat.strong_induction_on with
  | ind ov ih =>
    intro L hov hLV hsum_le
    by_cases hpw : ∀ i j : Fin q, i ≠ j → Disjoint (L i) (L j)
    · exact ⟨L, hLV, fun _ => rfl, hpw, le_rfl⟩
    · push Not at hpw
      obtain ⟨i₁, i₂, hne12, hnd12⟩ := hpw
      obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.mp hnd12
      let U := (Finset.univ : Finset (Fin q)).biUnion L
      have hU_sub_V : U ⊆ V := Finset.biUnion_subset.mpr fun i _ => hLV i
      -- Show U.card < ∑ i, (L i).card ≤ V.card because p is covered twice (by i₁ and i₂)
      have hU_lt_sum : U.card < ∑ i : Fin q, (L i).card := by
        let U_rest := ((Finset.univ : Finset (Fin q)).erase i₁).biUnion L
        have hU_cov : U ⊆ U_rest ∪ (L i₁).erase p := by
          intro z hz
          obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hz
          by_cases hj1 : j = i₁
          · subst hj1
            by_cases hzp : z = p
            · subst hzp
              exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨i₂, Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩, hp2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzp, hzj⟩)
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩, hzj⟩)
        have hU_rest_le : U_rest.card ≤ ∑ j ∈ (Finset.univ : Finset (Fin q)).erase i₁, (L j).card :=
          Finset.card_biUnion_le
        have hLi1_er : ((L i₁).erase p).card + 1 = (L i₁).card :=
          Finset.card_erase_add_one hp1
        have hsum_split := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
          (fun j => (L j).card) (Finset.mem_univ i₁)
        have hU_le : U.card ≤ U_rest.card + ((L i₁).erase p).card :=
          (Finset.card_le_card hU_cov).trans (Finset.card_union_le _ _)
        omega
      have hVU_pos : 0 < (V \ U).card := by
        rw [Finset.card_sdiff_of_subset hU_sub_V]
        omega
      obtain ⟨q₀, hq₀_sdiff⟩ := Finset.card_pos.mp hVU_pos
      obtain ⟨hq₀V, hq₀_notU⟩ := Finset.mem_sdiff.mp hq₀_sdiff
      have hq₀_notL : ∀ i : Fin q, q₀ ∉ L i :=
        fun i hq => hq₀_notU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩)
      have hqp_ne : q₀ ≠ p := fun e => hq₀_notL i₁ (e ▸ hp1)
      -- Replace p by q₀ inside L i₁
      let L₁ : Fin q → Finset (Fin m) := Function.update L i₁ (insert q₀ ((L i₁).erase p))
      have hL₁_V : ∀ i : Fin q, L₁ i ⊆ V := by
        intro i
        by_cases hi : i = i₁
        · subst hi
          simp only [L₁, Function.update_self]
          exact Finset.insert_subset hq₀V ((Finset.erase_subset p (L i)).trans (hLV i))
        · simp only [L₁, Function.update_of_ne hi]
          exact hLV i
      have hL₁_card : ∀ i : Fin q, (L₁ i).card = (L i).card := by
        intro i
        by_cases hi : i = i₁
        · subst hi
          simp only [L₁, Function.update_self]
          have hq_not_er : q₀ ∉ (L i).erase p := fun h => hq₀_notL i (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hq_not_er, Finset.card_erase_of_mem hp1]
          have h1 : 1 ≤ (L i).card := Finset.card_pos.mpr ⟨p, hp1⟩
          omega
        · simp [L₁, hi]
      have hL₁_sum : (∑ i : Fin q, (L₁ i).card) = ∑ i : Fin q, (L i).card :=
        Finset.sum_congr rfl fun i _ => hL₁_card i
      have hU₁_eq : (Finset.univ : Finset (Fin q)).biUnion L₁ = insert q₀ U := by
        ext z
        simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨j, hzj⟩
          by_cases hj1 : j = i₁
          · subst hj1
            simp only [L₁, Function.update_self, Finset.mem_insert, Finset.mem_erase] at hzj
            rcases hzj with rfl | ⟨_, hzj'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hzj'⟩
          · simp only [L₁, Function.update_of_ne hj1] at hzj
            exact Or.inr ⟨j, hzj⟩
        · rintro (rfl | ⟨j, hzj⟩)
          · refine ⟨i₁, ?_⟩
            simp [L₁]
          · by_cases hj1 : j = i₁
            · subst hj1
              by_cases hzp : z = p
              · subst hzp
                refine ⟨i₂, ?_⟩
                simp [L₁, hne12.symm, hp2]
              · refine ⟨j, ?_⟩
                simp [L₁, hzp, hzj]
            · refine ⟨j, ?_⟩
              simp [L₁, hj1, hzj]
      have hov_lt : leafOverlap L₁ < ov := by
        rw [← hov]
        unfold leafOverlap
        rw [hL₁_sum, hU₁_eq, Finset.card_insert_of_notMem hq₀_notU]
        change (∑ i : Fin q, (L i).card) - (U.card + 1) < (∑ i : Fin q, (L i).card) - U.card
        omega
      -- Prove hitExcess V k b L₁ ≤ hitExcess V k b L via K4.Shape.split_pair
      have hexcess_le : hitExcess V k b L₁ ≤ hitExcess V k b L := by
        let Pk := V.powersetCard k
        let P_inv := Pk.filter fun S => (p ∈ S ∧ q₀ ∈ S) ∨ (p ∉ S ∧ q₀ ∉ S)
        let P_p := Pk.filter fun S => p ∈ S ∧ q₀ ∉ S
        let P_q := Pk.filter fun S => p ∉ S ∧ q₀ ∈ S
        have hd_inv_p : Disjoint P_inv P_p :=
          Finset.disjoint_left.mpr fun S h1 h2 => by
            have c1 := (Finset.mem_filter.mp h1).2
            have c2 := (Finset.mem_filter.mp h2).2
            tauto
        have hd_invp_q : Disjoint (P_inv ∪ P_p) P_q :=
          Finset.disjoint_left.mpr fun S h12 hq => by
            have cq := (Finset.mem_filter.mp hq).2
            rcases Finset.mem_union.mp h12 with h1 | h2
            · have c1 := (Finset.mem_filter.mp h1).2; tauto
            · have c2 := (Finset.mem_filter.mp h2).2; tauto
        have hPk_part : (P_inv ∪ P_p) ∪ P_q = Pk := by
          ext S
          simp only [P_inv, P_p, P_q, Finset.mem_union, Finset.mem_filter]
          by_cases hpS : p ∈ S <;> by_cases hqS : q₀ ∈ S <;> simp [hpS, hqS]
        -- 1. Invariant sets P_inv: hitCount L₁ S = hitCount L S
        have hinv_eq : ∀ S ∈ P_inv, hitCount L₁ S = hitCount L S := by
          intro S hS
          have hcond := (Finset.mem_filter.mp hS).2
          unfold hitCount
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi1 : i = i₁
          · subst hi1
            simp only [L₁, Function.update_self]
            rcases hcond with ⟨hpS, hqS⟩ | ⟨hpS, hqS⟩
            · constructor <;> intro _
              · exact Finset.not_disjoint_iff.mpr ⟨p, hp1, hpS⟩
              · exact Finset.not_disjoint_iff.mpr ⟨q₀, Finset.mem_insert_self _ _, hqS⟩
            · have hd_iff : Disjoint (insert q₀ ((L i).erase p)) S ↔ Disjoint (L i) S := by
                simp only [Finset.disjoint_insert_left, hqS, not_false_eq_true, true_and]
                constructor
                · intro hd
                  refine Finset.disjoint_left.mpr fun z hzL hzS => ?_
                  have hzp : z ≠ p := fun e => hpS (e ▸ hzS)
                  exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hzp, hzL⟩) hzS
                · intro hd
                  exact hd.mono_left (Finset.erase_subset p (L i))
              exact not_congr hd_iff
          · simp [L₁, hi1]
        -- 2. Bijection swap_pq : P_p → P_q
        let swap_pq : Finset (Fin m) → Finset (Fin m) := fun S => insert q₀ (S.erase p)
        have hswap_img : P_p.image swap_pq = P_q := by
          ext T
          simp only [P_p, P_q, Pk, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨S, ⟨⟨hSV, hSk⟩, hpS, hqS⟩, rfl⟩
            have hq_not_er : q₀ ∉ S.erase p := fun h => hqS (Finset.mem_of_mem_erase h)
            have hp_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
            refine ⟨⟨Finset.insert_subset hq₀V ((Finset.erase_subset p S).trans hSV), ?_⟩, ?_,
              Finset.mem_insert_self q₀ (S.erase p)⟩
            · rw [Finset.card_insert_of_notMem hq_not_er, Finset.card_erase_of_mem hpS]; omega
            · simp [swap_pq, hqp_ne.symm]
          · rintro ⟨⟨hTV, hTk⟩, hpT, hqT⟩
            let S := insert p (T.erase q₀)
            have hp_not_er : p ∉ T.erase q₀ := fun h => hpT (Finset.mem_of_mem_erase h)
            have hq_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨q₀, hqT⟩
            refine ⟨S, ⟨⟨Finset.insert_subset (hLV i₁ hp1) ((Finset.erase_subset q₀ T).trans hTV), ?_⟩,
              Finset.mem_insert_self p (T.erase q₀), ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem hp_not_er, Finset.card_erase_of_mem hqT]; omega
            · simp [S, hqp_ne]
            · dsimp only [swap_pq, S]
              rw [Finset.erase_insert hp_not_er, Finset.insert_erase hqT]
        have hswap_inj : Set.InjOn swap_pq ↑P_p := by
          intro S₁ hS₁ S₂ hS₂ heq
          dsimp only [swap_pq] at heq
          obtain ⟨_, hpS₁, hqS₁⟩ := Finset.mem_filter.mp hS₁
          obtain ⟨_, hpS₂, hqS₂⟩ := Finset.mem_filter.mp hS₂
          have hnot1 : q₀ ∉ S₁.erase p := fun h => hqS₁ (Finset.mem_of_mem_erase h)
          have hnot2 : q₀ ∉ S₂.erase p := fun h => hqS₂ (Finset.mem_of_mem_erase h)
          have her := congrArg (fun X => X.erase q₀) heq
          rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at her
          rw [← Finset.insert_erase hpS₁, ← Finset.insert_erase hpS₂, her]
        -- 3. Pairwise local inequality on each S ∈ P_p via K4.Shape.split_pair
        have hpair_le : ∀ S ∈ P_p,
            (hitCount L₁ S - b) + (hitCount L₁ (swap_pq S) - b) ≤
              (hitCount L S - b) + (hitCount L (swap_pq S) - b) := by
          intro S hS
          obtain ⟨_, hpS, hqS⟩ := Finset.mem_filter.mp hS
          let S₀ := S.erase p
          have hS_eq : S = insert p S₀ := (Finset.insert_erase hpS).symm
          have hT_eq : swap_pq S = insert q₀ S₀ := rfl
          have hpS₀ : p ∉ S₀ := Finset.notMem_erase p S
          have hqS₀ : q₀ ∉ S₀ := fun h => hqS (Finset.mem_of_mem_erase h)
          let restIdx := (Finset.univ : Finset (Fin q)).erase i₁
          let u := (restIdx.filter fun i => ¬ Disjoint (L i) S).card
          let w := (restIdx.filter fun i => ¬ Disjoint (L i) (swap_pq S)).card
          have hw_le_u : w ≤ u := by
            refine Finset.card_le_card fun i hi => ?_
            obtain ⟨hi_rest, hnd_T⟩ := Finset.mem_filter.mp hi
            refine Finset.mem_filter.mpr ⟨hi_rest, ?_⟩
            obtain ⟨z, hzL, hzT⟩ := Finset.not_disjoint_iff.mp hnd_T
            rw [hT_eq] at hzT
            rcases Finset.mem_insert.mp hzT with rfl | hzS₀
            · exact (hq₀_notL i hzL).elim
            · exact Finset.not_disjoint_iff.mpr ⟨z, hzL, hS_eq ▸ Finset.mem_insert_of_mem hzS₀⟩
          have hhit_split : ∀ (M : Fin q → Finset (Fin m)) (X : Finset (Fin m)),
              hitCount M X = (if ¬ Disjoint (M i₁) X then 1 else 0) +
                (restIdx.filter fun i => ¬ Disjoint (M i) X).card := by
            intro M X
            unfold hitCount
            have hins : insert i₁ restIdx = Finset.univ := Finset.insert_erase (Finset.mem_univ i₁)
            rw [← hins, Finset.filter_insert]
            by_cases hM1 : Disjoint (M i₁) X
            · simp only [hM1, not_true_eq_false, ↓reduceIte, Nat.zero_add]
            · simp only [hM1, not_false_eq_true, ↓reduceIte]
              rw [Finset.card_insert_of_notMem (fun h =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
              exact Nat.add_comm _ 1
          have hrest_eq : ∀ X : Finset (Fin m),
              (restIdx.filter fun i => ¬ Disjoint (L₁ i) X) =
                (restIdx.filter fun i => ¬ Disjoint (L i) X) := by
            intro X
            refine Finset.filter_congr fun i hi => ?_
            simp [L₁, (Finset.mem_erase.mp hi).1]
          have hL_S_i1 : ¬ Disjoint (L i₁) S :=
            Finset.not_disjoint_iff.mpr ⟨p, hp1, hpS⟩
          have hL1_T_i1 : ¬ Disjoint (L₁ i₁) (swap_pq S) := by
            simp only [L₁, Function.update_self]
            exact Finset.not_disjoint_iff.mpr
              ⟨q₀, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          have hL_T_iff : Disjoint (L i₁) (swap_pq S) ↔ Disjoint (L i₁) S₀ := by
            rw [hT_eq, Finset.disjoint_insert_right]
            simp [hq₀_notL i₁]
          have hL1_S_iff : Disjoint (L₁ i₁) S ↔ Disjoint (L i₁) S₀ := by
            simp only [L₁, Function.update_self, hS_eq, Finset.disjoint_insert_left,
              Finset.disjoint_insert_right, Finset.mem_insert, Finset.notMem_erase,
              hqp_ne.symm, or_false, hqS₀, not_false_eq_true, true_and]
            constructor
            · intro hd
              refine Finset.disjoint_left.mpr fun z hzL hzS₀ => ?_
              have hzp : z ≠ p := fun e => hpS₀ (e ▸ hzS₀)
              exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hzp, hzL⟩) hzS₀
            · intro hd
              exact hd.mono_left (Finset.erase_subset p (L i₁))
          rw [hhit_split L₁ S, hhit_split L₁ (swap_pq S), hhit_split L S, hhit_split L (swap_pq S),
              hrest_eq S, hrest_eq (swap_pq S)]
          change ((if ¬ Disjoint (L₁ i₁) S then 1 else 0) + u - b) +
              ((if ¬ Disjoint (L₁ i₁) (swap_pq S) then 1 else 0) + w - b) ≤
            ((if ¬ Disjoint (L i₁) S then 1 else 0) + u - b) +
              ((if ¬ Disjoint (L i₁) (swap_pq S) then 1 else 0) + w - b)
          simp only [hL_S_i1, hL1_T_i1, not_false_eq_true, ↓reduceIte,
            not_congr hL_T_iff, not_congr hL1_S_iff]
          by_cases hd0 : ¬ Disjoint (L i₁) S₀
          · simp only [hd0]
            exact le_rfl
          · simp only [hd0, ↓reduceIte, Nat.zero_add]
            rw [Nat.add_comm 1 w, Nat.add_comm 1 u]
            exact K4.Shape.split_pair u w b hw_le_u
        -- Sum over Pk = (P_inv ∪ P_p) ∪ P_q
        unfold hitExcess
        change ∑ S ∈ Pk, (hitCount L₁ S - b) ≤ ∑ S ∈ Pk, (hitCount L S - b)
        rw [← hPk_part, Finset.sum_union hd_invp_q, Finset.sum_union hd_inv_p,
            Finset.sum_union hd_invp_q, Finset.sum_union hd_inv_p,
            ← hswap_img, Finset.sum_image hswap_inj, Finset.sum_image hswap_inj]
        have hsum_inv : ∑ S ∈ P_inv, (hitCount L₁ S - b) = ∑ S ∈ P_inv, (hitCount L S - b) :=
          Finset.sum_congr rfl fun S hS => by rw [hinv_eq S hS]
        have hsum_pq : (∑ S ∈ P_p, (hitCount L₁ S - b)) + (∑ S ∈ P_p, (hitCount L₁ (swap_pq S) - b)) ≤
            (∑ S ∈ P_p, (hitCount L S - b)) + (∑ S ∈ P_p, (hitCount L (swap_pq S) - b)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun S hS => hpair_le S hS
        omega
      obtain ⟨L', hL'V, hL'card, hL'pw, hL'ex⟩ :=
        ih (leafOverlap L₁) hov_lt L₁ rfl hL₁_V (by omega)
      exact ⟨L', hL'V, fun i => (hL'card i).trans (hL₁_card i), hL'pw, hL'ex.trans hexcess_le⟩

-- ============================================================
-- Disjoint elementary symmetric lower bounds (e₂ and e₃)
-- ============================================================

def e2List : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * xs.sum + e2List xs

def e3List : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * e2List xs + e3List xs

private def s2List : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ^ 2 + s2List xs

private def s3List : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ^ 3 + s3List xs

private theorem e2_sq_ident : ∀ xs : List ℕ, 2 * e2List xs + s2List xs = (xs.sum) ^ 2
  | [] => rfl
  | x :: xs => by
    simp only [e2List, s2List, List.sum_cons]
    calc
      2 * (x * xs.sum + e2List xs) + (x ^ 2 + s2List xs)
        = x ^ 2 + 2 * x * xs.sum + (2 * e2List xs + s2List xs) := by ring
      _ = x ^ 2 + 2 * x * xs.sum + xs.sum ^ 2 := by rw [e2_sq_ident xs]
      _ = (x + xs.sum) ^ 2 := by ring

private theorem e3_cube_ident :
    ∀ xs : List ℕ, 6 * e3List xs + 3 * s2List xs * xs.sum = (xs.sum) ^ 3 + 2 * s3List xs
  | [] => rfl
  | x :: xs => by
    simp only [e3List, s2List, s3List, List.sum_cons]
    calc
      6 * (x * e2List xs + e3List xs) + 3 * (x ^ 2 + s2List xs) * (x + xs.sum)
        = 3 * x * (2 * e2List xs + s2List xs) + 3 * x ^ 2 * xs.sum +
          (6 * e3List xs + 3 * s2List xs * xs.sum) + 3 * x ^ 3 := by ring
      _ = 3 * x * (xs.sum ^ 2) + 3 * x ^ 2 * xs.sum +
          (xs.sum ^ 3 + 2 * s3List xs) + 3 * x ^ 3 := by
          rw [e2_sq_ident xs, e3_cube_ident xs]
      _ = (x + xs.sum) ^ 3 + 2 * (x ^ 3 + s3List xs) := by ring

private theorem poly_list_nonneg :
    ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ 3) → 21 * s2List xs ≤ 2 * s3List xs + 45 * xs.sum
  | [], _ => Nat.zero_le _
  | x :: xs, hle => by
    simp only [s2List, s3List, List.sum_cons]
    have hx3 : x ≤ 3 := hle x List.mem_cons_self
    have hx_ineq : 21 * x ^ 2 ≤ 2 * x ^ 3 + 45 * x := by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    have hih := poly_list_nonneg xs fun y hy => hle y (List.mem_cons_of_mem x hy)
    omega

private theorem poly_list_strict :
    ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ 3) → (∃ x ∈ xs, x = 1 ∨ x = 2) →
      21 * s2List xs + 22 ≤ 2 * s3List xs + 45 * xs.sum
  | [], _, ⟨_, hmem, _⟩ => (List.not_mem_nil hmem).elim
  | x :: xs, hle, ⟨w, hw_mem, hw12⟩ => by
    simp only [s2List, s3List, List.sum_cons]
    have hx3 : x ≤ 3 := hle x List.mem_cons_self
    have hrest : ∀ y ∈ xs, y ≤ 3 := fun y hy => hle y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp hw_mem with rfl | hw_xs
    · have hx_strict : 21 * w ^ 2 + 22 ≤ 2 * w ^ 3 + 45 * w := by
        rcases hw12 with rfl | rfl <;> decide
      have hih := poly_list_nonneg xs hrest
      omega
    · have hx_ineq : 21 * x ^ 2 ≤ 2 * x ^ 3 + 45 * x := by
        rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      have hih := poly_list_strict xs hrest ⟨w, hw_xs, hw12⟩
      omega

private theorem sum_dvd_three_of_zero_or_three :
    ∀ xs : List ℕ, (∀ x ∈ xs, x = 0 ∨ x = 3) → 3 ∣ xs.sum
  | [], _ => ⟨0, rfl⟩
  | x :: xs, h => by
    obtain ⟨k, hk⟩ := sum_dvd_three_of_zero_or_three xs fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, hk]
    rcases h x List.mem_cons_self with rfl | rfl
    · exact ⟨k, by omega⟩
    · exact ⟨k + 1, by omega⟩

/-- If `∑ l_i = 7` and each `l_i ≤ 3`, then `∑_{i<j<k} l_i l_j l_k ≥ 9`. -/
theorem e3List_ge_nine (xs : List ℕ) (hsum : xs.sum = 7) (hle3 : ∀ x ∈ xs, x ≤ 3) :
    9 ≤ e3List xs := by
  have hex12 : ∃ x ∈ xs, x = 1 ∨ x = 2 := by
    by_contra hno
    push Not at hno
    have hall03 : ∀ x ∈ xs, x = 0 ∨ x = 3 := by
      intro x hx
      have hx3 := hle3 x hx
      have hne := hno x hx
      omega
    obtain ⟨k, hk⟩ := sum_dvd_three_of_zero_or_three xs hall03
    omega
  have hpoly := poly_list_strict xs hle3 hex12
  have hcube := e3_cube_ident xs
  rw [hsum] at hpoly hcube
  omega

private def unionLs {m : ℕ} : List (Finset (Fin m)) → Finset (Fin m)
  | [] => ∅
  | A :: Ls => A ∪ unionLs Ls

private def DisjointLs {m : ℕ} : List (Finset (Fin m)) → Prop
  | [] => True
  | A :: Ls => Disjoint A (unionLs Ls) ∧ DisjointLs Ls

private theorem unionLs_card {m : ℕ} :
    ∀ (Ls : List (Finset (Fin m))), DisjointLs Ls →
      (unionLs Ls).card = (Ls.map Finset.card).sum
  | [], _ => rfl
  | A :: Ls, ⟨hd, hrest⟩ => by
    simp only [unionLs, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hd, unionLs_card Ls hrest]

private def listHitCount {m : ℕ} : List (Finset (Fin m)) → Finset (Fin m) → ℕ
  | [], _ => 0
  | A :: Ls, S => (if ¬ Disjoint A S then 1 else 0) + listHitCount Ls S

private def e2Sets {m : ℕ} : List (Finset (Fin m)) → Finset (Finset (Fin m))
  | [] => ∅
  | A :: Ls => ((A ×ˢ unionLs Ls).image fun p => ({p.1, p.2} : Finset (Fin m))) ∪ e2Sets Ls

private def e3Sets {m : ℕ} : List (Finset (Fin m)) → Finset (Finset (Fin m))
  | [] => ∅
  | A :: Ls => ((A ×ˢ e2Sets Ls).image fun p => insert p.1 p.2) ∪ e3Sets Ls

private theorem e2Sets_spec {m : ℕ} :
    ∀ (Ls : List (Finset (Fin m))), DisjointLs Ls →
      e2Sets Ls ⊆ (unionLs Ls).powersetCard 2 ∧
      (e2Sets Ls).card = e2List (Ls.map Finset.card) ∧
      (∀ S ∈ e2Sets Ls, 2 ≤ listHitCount Ls S)
  | [], _ => ⟨Finset.empty_subset _, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | A :: Ls, ⟨hd, hrest⟩ => by
    obtain ⟨hsub_ih, hcard_ih, hhit_ih⟩ := e2Sets_spec Ls hrest
    let New2 := (A ×ˢ unionLs Ls).image fun p => ({p.1, p.2} : Finset (Fin m))
    have hNew_sub : New2 ⊆ (unionLs (A :: Ls)).powersetCard 2 := by
      intro S hS
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨haA, hbU⟩ := Finset.mem_product.mp hp
      have hab_ne : a ≠ b := fun e => Finset.disjoint_left.mp hd haA (e ▸ hbU)
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab_ne⟩
      intro z hz
      simp only [unionLs, Finset.mem_union]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Or.inl haA
      · exact Or.inr ((Finset.mem_singleton.mp hz') ▸ hbU)
    have hOld_sub : e2Sets Ls ⊆ (unionLs (A :: Ls)).powersetCard 2 :=
      hsub_ih.trans (Finset.powersetCard_mono Finset.subset_union_right)
    have hdisj_NO : Disjoint New2 (e2Sets Ls) := by
      refine Finset.disjoint_left.mpr fun S hSN hSO => ?_
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hSN
      obtain ⟨haA, _⟩ := Finset.mem_product.mp hp
      have hSU : ({a, b} : Finset (Fin m)) ⊆ unionLs Ls := (Finset.mem_powersetCard.mp (hsub_ih hSO)).1
      exact Finset.disjoint_left.mp hd haA (hSU (Finset.mem_insert_self a {b}))
    have hinj_N : Set.InjOn (fun p : Fin m × Fin m => ({p.1, p.2} : Finset (Fin m)))
        ↑(A ×ˢ unionLs Ls) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp₂
      have hb₁_notA : p₁.2 ∉ A := fun h => Finset.disjoint_left.mp hd h hb₁
      have hb₂_notA : p₂.2 ∉ A := fun h => Finset.disjoint_left.mp hd h hb₂
      have ha_eq : p₁.1 = p₂.1 := by
        have hmem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact h1
        · exact (hb₂_notA ((Finset.mem_singleton.mp h2) ▸ ha₁)).elim
      have hb_eq : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact (hb₁_notA (h1 ▸ ha₂)).elim
        · exact Finset.mem_singleton.mp h2
      exact Prod.ext ha_eq hb_eq
    have hhit_U : ∀ {Ulist : List (Finset (Fin m))} {b : Fin m},
        b ∈ unionLs Ulist → ∀ S : Finset (Fin m), b ∈ S → 1 ≤ listHitCount Ulist S := by
      intro Ulist
      induction Ulist with
      | nil => intro b hb; exact (Finset.notMem_empty b hb).elim
      | cons B Bs ihU =>
        intro b hb S hbS
        simp only [unionLs, Finset.mem_union] at hb
        simp only [listHitCount]
        rcases hb with hbB | hbBs
        · have hnd : ¬ Disjoint B S := Finset.not_disjoint_iff.mpr ⟨b, hbB, hbS⟩
          simp only [hnd, not_false_eq_true, ↓reduceIte]; omega
        · have h1 := ihU hbBs S hbS
          omega
    refine ⟨Finset.union_subset hNew_sub hOld_sub, ?_, ?_⟩
    · simp only [e2Sets, List.map_cons, e2List]
      rw [Finset.card_union_of_disjoint hdisj_NO, hcard_ih,
          Finset.card_image_of_injOn hinj_N, Finset.card_product, unionLs_card Ls hrest]
    · intro S hS
      simp only [e2Sets, Finset.mem_union] at hS
      simp only [listHitCount]
      rcases hS with hSN | hSO
      · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hSN
        obtain ⟨haA, hbU⟩ := Finset.mem_product.mp hp
        have hndA : ¬ Disjoint A {a, b} :=
          Finset.not_disjoint_iff.mpr ⟨a, haA, Finset.mem_insert_self a {b}⟩
        have h1 := hhit_U hbU {a, b} (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [hndA, not_false_eq_true, ↓reduceIte]
        omega
      · have h2 := hhit_ih S hSO
        omega

private theorem e3Sets_spec {m : ℕ} :
    ∀ (Ls : List (Finset (Fin m))), DisjointLs Ls →
      e3Sets Ls ⊆ (unionLs Ls).powersetCard 3 ∧
      (e3Sets Ls).card = e3List (Ls.map Finset.card) ∧
      (∀ T ∈ e3Sets Ls, 3 ≤ listHitCount Ls T)
  | [], _ => ⟨Finset.empty_subset _, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | A :: Ls, ⟨hd, hrest⟩ => by
    obtain ⟨hsub2, hcard2, hhit2⟩ := e2Sets_spec Ls hrest
    obtain ⟨hsub3_ih, hcard3_ih, hhit3_ih⟩ := e3Sets_spec Ls hrest
    let New3 := (A ×ˢ e2Sets Ls).image fun p => insert p.1 p.2
    have hNew_sub : New3 ⊆ (unionLs (A :: Ls)).powersetCard 3 := by
      intro T hT
      obtain ⟨⟨a, S⟩, hp, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨haA, hS2⟩ := Finset.mem_product.mp hp
      obtain ⟨hSU, hScard2⟩ := Finset.mem_powersetCard.mp (hsub2 hS2)
      have ha_notS : a ∉ S := fun haS => Finset.disjoint_left.mp hd haA (hSU haS)
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact Finset.insert_subset (Finset.mem_union_left _ haA)
          (hSU.trans Finset.subset_union_right)
      · rw [Finset.card_insert_of_notMem ha_notS, hScard2]
    have hOld_sub : e3Sets Ls ⊆ (unionLs (A :: Ls)).powersetCard 3 :=
      hsub3_ih.trans (Finset.powersetCard_mono Finset.subset_union_right)
    have hdisj_NO : Disjoint New3 (e3Sets Ls) := by
      refine Finset.disjoint_left.mpr fun T hTN hTO => ?_
      obtain ⟨⟨a, S⟩, hp, rfl⟩ := Finset.mem_image.mp hTN
      obtain ⟨haA, _⟩ := Finset.mem_product.mp hp
      have hTU : insert a S ⊆ unionLs Ls := (Finset.mem_powersetCard.mp (hsub3_ih hTO)).1
      exact Finset.disjoint_left.mp hd haA (hTU (Finset.mem_insert_self a S))
    have hinj_N : Set.InjOn (fun p : Fin m × Finset (Fin m) => insert p.1 p.2)
        ↑(A ×ˢ e2Sets Ls) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨ha₁, hS₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨ha₂, hS₂⟩ := Finset.mem_product.mp hp₂
      have hS₁U : p₁.2 ⊆ unionLs Ls := (Finset.mem_powersetCard.mp (hsub2 hS₁)).1
      have hS₂U : p₂.2 ⊆ unionLs Ls := (Finset.mem_powersetCard.mp (hsub2 hS₂)).1
      have hd₁ : Disjoint A p₁.2 := hd.mono_right hS₁U
      have hd₂ : Disjoint A p₂.2 := hd.mono_right hS₂U
      have ha_eq : p₁.1 = p₂.1 := by
        have hmem : p₁.1 ∈ insert p₂.1 p₂.2 := by rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact h1
        · exact (Finset.disjoint_left.mp hd₂ ha₁ h2).elim
      have hS_eq : p₁.2 = p₂.2 := by
        have ha₁_not : p₁.1 ∉ p₁.2 := fun h => Finset.disjoint_left.mp hd₁ ha₁ h
        have ha₂_not : p₂.1 ∉ p₂.2 := fun h => Finset.disjoint_left.mp hd₂ ha₂ h
        have her := congrArg (fun X => X.erase p₁.1) heq
        rw [Finset.erase_insert ha₁_not, ha_eq, Finset.erase_insert ha₂_not] at her
        exact her
      exact Prod.ext ha_eq hS_eq
    have hhit_mono : ∀ {Ulist : List (Finset (Fin m))} {S T : Finset (Fin m)},
        S ⊆ T → listHitCount Ulist S ≤ listHitCount Ulist T := by
      intro Ulist
      induction Ulist with
      | nil => intros; exact le_rfl
      | cons B Bs ihU =>
        intro S T hST
        simp only [listHitCount]
        have hih := ihU hST
        have hB : (if ¬ Disjoint B S then 1 else 0) ≤ (if ¬ Disjoint B T then 1 else 0) := by
          by_cases hBS : Disjoint B S <;> by_cases hBT : Disjoint B T
          · simp [hBS, hBT]
          · simp [hBS, hBT]
          · exact (hBS (hBT.mono_right hST)).elim
          · simp [hBS, hBT]
        omega
    refine ⟨Finset.union_subset hNew_sub hOld_sub, ?_, ?_⟩
    · simp only [e3Sets, List.map_cons, e3List]
      rw [Finset.card_union_of_disjoint hdisj_NO, hcard3_ih,
          Finset.card_image_of_injOn hinj_N, Finset.card_product, hcard2]
    · intro T hT
      simp only [e3Sets, Finset.mem_union] at hT
      simp only [listHitCount]
      rcases hT with hTN | hTO
      · obtain ⟨⟨a, S⟩, hp, rfl⟩ := Finset.mem_image.mp hTN
        obtain ⟨haA, hS2⟩ := Finset.mem_product.mp hp
        have hndA : ¬ Disjoint A (insert a S) :=
          Finset.not_disjoint_iff.mpr ⟨a, haA, Finset.mem_insert_self a S⟩
        have h2 := (hhit2 S hS2).trans (hhit_mono (Finset.subset_insert a S))
        simp only [hndA, not_false_eq_true, ↓reduceIte]
        omega
      · have h3 := hhit3_ih T hTO
        omega

private theorem nodup_disjointLs {m q : ℕ} (V : Finset (Fin m)) (L : Fin q → Finset (Fin m))
    (hpw : ∀ i j : Fin q, i ≠ j → Disjoint (L i) (L j))
    (hLV : ∀ i : Fin q, L i ⊆ V) :
    ∀ (is : List (Fin q)), is.Nodup →
      DisjointLs (is.map L) ∧ unionLs (is.map L) ⊆ V ∧
      ∀ S : Finset (Fin m), listHitCount (is.map L) S ≤ hitCount L S := by
  have hhit_toFinset : ∀ (is : List (Fin q)), is.Nodup →
      ∀ S : Finset (Fin m),
        listHitCount (is.map L) S =
          (is.toFinset.filter fun i => ¬ Disjoint (L i) S).card := by
    intro is
    induction is with
    | nil => intro _; simp [listHitCount]
    | cons i rest ih =>
      intro hnd S
      obtain ⟨hi_not, hnd_rest⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, listHitCount, List.toFinset_cons, Finset.filter_insert]
      rw [ih hnd_rest S]
      by_cases hnd_i : Disjoint (L i) S
      · simp only [hnd_i, not_true_eq_false, ↓reduceIte, Nat.zero_add]
      · simp only [hnd_i, not_false_eq_true, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h =>
          hi_not (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))]
        omega
  have hdisj_rec : ∀ (is : List (Fin q)), is.Nodup →
      DisjointLs (is.map L) ∧ unionLs (is.map L) ⊆ V := by
    intro is
    induction is with
    | nil => intro _; exact ⟨trivial, Finset.empty_subset V⟩
    | cons i rest ih =>
      intro hnd
      obtain ⟨hi_not, hnd_rest⟩ := List.nodup_cons.mp hnd
      obtain ⟨hd_rest, hU_rest⟩ := ih hnd_rest
      have hd_head : Disjoint (L i) (unionLs (rest.map L)) := by
        clear ih hd_rest hU_rest hnd hnd_rest
        induction rest with
        | nil => simp [unionLs]
        | cons j rs ihr =>
          have hij : i ≠ j := fun e => hi_not (e ▸ List.mem_cons_self)
          have hi_rs : i ∉ rs := fun h => hi_not (List.mem_cons_of_mem j h)
          simp only [List.map_cons, unionLs]
          exact Finset.disjoint_union_right.mpr ⟨hpw i j hij, ihr hi_rs⟩
      exact ⟨⟨hd_head, hd_rest⟩, Finset.union_subset (hLV i) hU_rest⟩
  intro is hnd
  obtain ⟨hd, hUV⟩ := hdisj_rec is hnd
  refine ⟨hd, hUV, fun S => ?_⟩
  rw [hhit_toFinset is hnd S]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

private theorem hitExcess_ge_e2List {m q : ℕ} (V : Finset (Fin m))
    (L : Fin q → Finset (Fin m))
    (hLV : ∀ i : Fin q, L i ⊆ V)
    (hpw : ∀ i j : Fin q, i ≠ j → Disjoint (L i) (L j))
    (is : List (Fin q)) (hnd : is.Nodup) :
    e2List ((is.map L).map Finset.card) ≤ hitExcess V 2 1 L := by
  obtain ⟨hdLs, hUV, hhit_le⟩ := nodup_disjointLs V L hpw hLV is hnd
  obtain ⟨hsub2, hcard2, hhit2⟩ := e2Sets_spec (is.map L) hdLs
  have hsub_V : e2Sets (is.map L) ⊆ V.powersetCard 2 :=
    hsub2.trans (Finset.powersetCard_mono hUV)
  calc
    e2List ((is.map L).map Finset.card)
      = (e2Sets (is.map L)).card := hcard2.symm
    _ = ∑ _S ∈ e2Sets (is.map L), 1 := by simp
    _ ≤ ∑ S ∈ e2Sets (is.map L), (hitCount L S - 1) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have h2 := (hhit2 S hS).trans (hhit_le S)
        omega
    _ ≤ ∑ S ∈ V.powersetCard 2, (hitCount L S - 1) :=
        Finset.sum_le_sum_of_subset hsub_V

private theorem hitExcess_ge_e3List {m q : ℕ} (V : Finset (Fin m))
    (L : Fin q → Finset (Fin m))
    (hLV : ∀ i : Fin q, L i ⊆ V)
    (hpw : ∀ i j : Fin q, i ≠ j → Disjoint (L i) (L j))
    (is : List (Fin q)) (hnd : is.Nodup) :
    e3List ((is.map L).map Finset.card) ≤ hitExcess V 3 2 L := by
  obtain ⟨hdLs, hUV, hhit_le⟩ := nodup_disjointLs V L hpw hLV is hnd
  obtain ⟨hsub3, hcard3, hhit3⟩ := e3Sets_spec (is.map L) hdLs
  have hsub_V : e3Sets (is.map L) ⊆ V.powersetCard 3 :=
    hsub3.trans (Finset.powersetCard_mono hUV)
  calc
    e3List ((is.map L).map Finset.card)
      = (e3Sets (is.map L)).card := hcard3.symm
    _ = ∑ _T ∈ e3Sets (is.map L), 1 := by simp
    _ ≤ ∑ T ∈ e3Sets (is.map L), (hitCount L T - 2) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have h3 := (hhit3 T hT).trans (hhit_le T)
        omega
    _ ≤ ∑ T ∈ V.powersetCard 3, (hitCount L T - 2) :=
        Finset.sum_le_sum_of_subset hsub_V

-- ============================================================
-- The two single-point layers constrain the edges left on the joint layer.
-- ============================================================

/-- Waste in the layer containing exactly one of the two heavy points.
The total number `a` of designated edges connecting `S.x` to ordinary points in `{S.x, S.y}ᶜ`
is at most `6` (and by `DoubleSurvivor.swap`, the symmetric count `b` for `S.y` is also `≤ 6`). -/
private theorem survivor_layer_x_le_six (S : DoubleSurvivor) :
    (∑ i : Fin S.q,
      ((Finset.univ : Finset (Fin 3)).filter fun k =>
        S.x ∈ (S.T i).edges k ∧ S.y ∉ (S.T i).edges k).card) ≤ 6 := by
  classical
  let V : Finset (Fin S.m) := ({S.x, S.y} : Finset (Fin S.m))ᶜ
  have hV_card : V.card = S.m - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair S.hxy]
  have hV10 : 10 ≤ V.card := by have := S.hm12; omega
  let K_x : Fin S.q → Finset (Fin 3) := fun i =>
    Finset.univ.filter fun k => S.x ∈ (S.T i).edges k ∧ S.y ∉ (S.T i).edges k
  let L_x : Fin S.q → Finset (Fin S.m) := fun i =>
    V.filter fun u => ∃ k : Fin 3, (S.T i).edges k = {S.x, u}
  have hLx_card_eq : ∀ i : Fin S.q, (L_x i).card = (K_x i).card := by
    intro i
    have hform : ∀ k ∈ K_x i, ∃ u ∈ V, (S.T i).edges k = {S.x, u} := by
      intro k hk
      obtain ⟨_, hxE, hyE⟩ := Finset.mem_filter.mp hk
      have hc1 : (((S.T i).edges k).erase S.x).card = 1 := by
        rw [Finset.card_erase_of_mem hxE, (S.T i).edge_card k]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
      have hu_er : u ∈ ((S.T i).edges k).erase S.x := by
        rw [hu_eq]; exact Finset.mem_singleton_self u
      obtain ⟨hux, huE⟩ := Finset.mem_erase.mp hu_er
      have huy : u ≠ S.y := fun e => hyE (e ▸ huE)
      have huV : u ∈ V := by simp [V, hux, huy]
      refine ⟨u, huV, ?_⟩
      rw [← Finset.insert_erase hxE, hu_eq]
    choose u_of huV hu_edge using fun (k : ↥(K_x i)) => hform k.val k.property
    let g : ↥(K_x i) → Fin S.m := u_of
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hgu
      dsimp only [g] at hgu
      apply Subtype.ext
      apply (S.T i).edge_inj
      rw [hu_edge k₁, hu_edge k₂, hgu]
    have hg_img : (Finset.univ : Finset ↥(K_x i)).image g = L_x i := by
      ext u
      simp only [L_x, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨huV k, k.val, hu_edge k⟩
      · rintro ⟨huV', k, hk_eq⟩
        have hux : u ≠ S.x := fun e => (Finset.mem_compl.mp huV') (by simp [e])
        have huy : u ≠ S.y := fun e => (Finset.mem_compl.mp huV') (by simp [e])
        have hkK : k ∈ K_x i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩
          · rw [hk_eq]; simp
          · rw [hk_eq]; simp [S.hxy.symm, huy.symm]
        refine ⟨⟨k, hkK⟩, ?_⟩
        have heq := (hu_edge ⟨k, hkK⟩).symm.trans hk_eq
        have hmem : g ⟨k, hkK⟩ ∈ ({S.x, u} : Finset (Fin S.m)) := by
          rw [← heq]; simp [g]
        rcases Finset.mem_insert.mp hmem with hgx | hgu
        · exfalso
          exact (Finset.mem_compl.mp (huV ⟨k, hkK⟩)) (by simp [g] at hgx; simp [hgx])
        · exact Finset.mem_singleton.mp hgu
    rw [← hg_img, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
  have hLx_le3 : ∀ i : Fin S.q, (L_x i).card ≤ 3 := by
    intro i
    rw [hLx_card_eq i]
    exact (Finset.card_le_univ _).trans (by decide)
  -- Bound hitExcess V 3 2 L_x ≤ 5 from S.waste_x
  have hexcess_le5 : hitExcess V 3 2 L_x ≤ 5 := by
    have hx_notV : S.x ∉ V := by simp [V]
    have hy_notV : S.y ∉ V := by simp [V]
    let mkVtx : {X : Finset (Fin S.m) // X ∈ V.powersetCard 3} → Vertex S.m := fun ⟨X, hX⟩ =>
      ⟨insert S.x X, by
        obtain ⟨hXV, hX3⟩ := Finset.mem_powersetCard.mp hX
        rw [Finset.card_insert_of_notMem (fun hx => hx_notV (hXV hx)), hX3]⟩
    have hmk_inj : Function.Injective mkVtx := by
      intro ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ heq
      have h1 : S.x ∉ X₁ := fun hx => hx_notV ((Finset.mem_powersetCard.mp hX₁).1 hx)
      have h2 : S.x ∉ X₂ := fun hx => hx_notV ((Finset.mem_powersetCard.mp hX₂).1 hx)
      have her := congrArg (fun A : Vertex S.m => A.val.erase S.x) heq
      dsimp only [mkVtx] at her
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
      exact Subtype.ext her
    let LayerX : ColorFamily S.m :=
      Finset.univ.filter fun A => S.x ∈ A.val ∧ S.y ∉ A.val
    have hmk_mem : ∀ Xsub : {X // X ∈ V.powersetCard 3}, mkVtx Xsub ∈ LayerX := by
      intro ⟨X, hX⟩
      have hXV := (Finset.mem_powersetCard.mp hX).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
      simp only [mkVtx, Finset.mem_insert, not_or]
      exact ⟨S.hxy.symm, fun hyX => hy_notV (hXV hyX)⟩
    have hhit_le_col : ∀ Xsub : {X // X ∈ V.powersetCard 3},
        hitCount L_x Xsub.val ≤
          ((Finset.univ : Finset (Fin S.q)).filter fun i => mkVtx Xsub ∈ (S.T i).family).card := by
      intro ⟨X, hX⟩
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨_, hnd⟩ := Finset.mem_filter.mp hi
      obtain ⟨u, huL, huX⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨_, k, hk_eq⟩ := Finset.mem_filter.mp huL
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (S.T i).pair_star k _ ?_⟩
      rw [hk_eq]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_self S.x X
      · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp hz') ▸ huX)
    calc
      hitExcess V 3 2 L_x
        = ∑ Xsub : {X // X ∈ V.powersetCard 3}, (hitCount L_x Xsub.val - 2) := by
            unfold hitExcess
            rw [← Finset.sum_coe_sort (V.powersetCard 3)]
      _ ≤ ∑ Xsub : {X // X ∈ V.powersetCard 3},
            (((Finset.univ : Finset (Fin S.q)).filter fun i => mkVtx Xsub ∈ (S.T i).family).card - 2) :=
          Finset.sum_le_sum fun Xsub _ => Nat.sub_le_sub_right (hhit_le_col Xsub) 2
      _ = ∑ A ∈ (Finset.univ : Finset {X // X ∈ V.powersetCard 3}).image mkVtx,
            (((Finset.univ : Finset (Fin S.q)).filter fun i => A ∈ (S.T i).family).card - 2) :=
          (Finset.sum_image (s := Finset.univ)
            (f := fun A => ((Finset.univ : Finset (Fin S.q)).filter fun i => A ∈ (S.T i).family).card - 2)
            (g := mkVtx) (fun _ _ _ _ h => hmk_inj h)).symm
      _ ≤ ∑ A ∈ LayerX,
            (((Finset.univ : Finset (Fin S.q)).filter fun i => A ∈ (S.T i).family).card - 2) :=
          Finset.sum_le_sum_of_subset (by
            intro A hA
            obtain ⟨Xsub, _, rfl⟩ := Finset.mem_image.mp hA
            exact hmk_mem Xsub)
      _ ≤ 5 := S.waste_x
  -- Refute 7 ≤ ∑ i, (L_x i).card via truncate_leaves + leaf_split_min + e3List_ge_nine
  have hsum_Lx_le6 : (∑ i : Fin S.q, (L_x i).card) ≤ 6 := by
    by_contra! hge7
    obtain ⟨L₁, hsub₁, hsum₁⟩ := truncate_leaves L_x 7 (by omega)
    have hL₁_V : ∀ i : Fin S.q, L₁ i ⊆ V :=
      fun i => (hsub₁ i).trans (Finset.filter_subset _ V)
    obtain ⟨L₂, hL₂_V, hL₂_card, hL₂_pw, hex₂⟩ :=
      leaf_split_min V 3 2 L₁ hL₁_V (by omega)
    let allIdx : List (Fin S.q) := List.finRange S.q
    have hnd_all : allIdx.Nodup := List.nodup_finRange S.q
    have hnodup_sum : ∀ (fn : Fin S.q → ℕ) (l : List (Fin S.q)),
        l.Nodup → (l.map fn).sum = ∑ a ∈ l.toFinset, fn a := by
      intro fn l
      induction l with
      | nil => intro _; rfl
      | cons a rest ihl =>
        intro hndl
        obtain ⟨ha_not, hndr⟩ := List.nodup_cons.mp hndl
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (fun h => ha_not (List.mem_toFinset.mp h)), ihl hndr]
    have hxs_sum : (((allIdx.map L₂).map Finset.card)).sum = 7 := by
      have htoF : allIdx.toFinset = Finset.univ := by ext i; simp [allIdx]
      have h1 : ((allIdx.map L₂).map Finset.card).sum = ∑ i : Fin S.q, (L₂ i).card := by
        rw [List.map_map, hnodup_sum (Finset.card ∘ L₂) allIdx hnd_all, htoF]
        rfl
      have h2 : (∑ i : Fin S.q, (L₂ i).card) = ∑ i : Fin S.q, (L₁ i).card :=
        Finset.sum_congr rfl fun i _ => hL₂_card i
      omega
    have hxs_le3 : ∀ c ∈ (allIdx.map L₂).map Finset.card, c ≤ 3 := by
      intro c hc
      rw [List.map_map, List.mem_map] at hc
      obtain ⟨i, _, rfl⟩ := hc
      dsimp only [Function.comp_apply]
      rw [hL₂_card i]
      exact (Finset.card_le_card (hsub₁ i)).trans (hLx_le3 i)
    have h9 : 9 ≤ e3List ((allIdx.map L₂).map Finset.card) :=
      e3List_ge_nine _ hxs_sum hxs_le3
    have hge9 : 9 ≤ hitExcess V 3 2 L_x :=
      h9.trans ((hitExcess_ge_e3List V L₂ hL₂_V hL₂_pw allIdx hnd_all).trans
        (hex₂.trans (hitExcess_mono V 3 2 hsub₁)))
    omega
  calc
    ∑ i : Fin S.q, (K_x i).card = ∑ i : Fin S.q, (L_x i).card :=
      Finset.sum_congr rfl fun i _ => (hLx_card_eq i).symm
    _ ≤ 6 := hsum_Lx_le6

/-- No `DoubleSurvivor` can exist. -/
theorem not_doubleSurvivor (S : DoubleSurvivor) : False := by
  classical
  let V : Finset (Fin S.m) := ({S.x, S.y} : Finset (Fin S.m))ᶜ
  have hV_card : V.card = S.m - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair S.hxy]
  have hV10 : 10 ≤ V.card := by have := S.hm12; omega
  have hx_notV : S.x ∉ V := by simp [V]
  have hy_notV : S.y ∉ V := by simp [V]
  let K_non : Fin S.q → Finset (Fin 3) := fun i =>
    Finset.univ.filter fun k => ¬ ((S.T i).edges k ⊆ V)
  let K_x : Fin S.q → Finset (Fin 3) := fun i =>
    Finset.univ.filter fun k => S.x ∈ (S.T i).edges k ∧ S.y ∉ (S.T i).edges k
  let K_y : Fin S.q → Finset (Fin 3) := fun i =>
    Finset.univ.filter fun k => S.y ∈ (S.T i).edges k ∧ S.x ∉ (S.T i).edges k
  let K_xy : Fin S.q → Finset (Fin 3) := fun i =>
    Finset.univ.filter fun k => S.x ∈ (S.T i).edges k ∧ S.y ∈ (S.T i).edges k
  -- 1. Bound a ≤ 6 and b ≤ 6
  have ha_le6 : (∑ i : Fin S.q, (K_x i).card) ≤ 6 := survivor_layer_x_le_six S
  have hb_le6 : (∑ i : Fin S.q, (K_y i).card) ≤ 6 := survivor_layer_x_le_six S.swap
  -- 2. Partition K_non i = (K_x i ∪ K_y i) ∪ K_xy i and deduce c ≥ 2
  have hK_part : ∀ i : Fin S.q, (K_non i).card = (K_x i).card + (K_y i).card + (K_xy i).card := by
    intro i
    have hd_xy : Disjoint (K_x i) (K_y i) :=
      Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    have hd_xy_b : Disjoint (K_x i ∪ K_y i) (K_xy i) :=
      Finset.disjoint_left.mpr fun k h12 h3 => by
        have c3 := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.2 c3.2
        · exact (Finset.mem_filter.mp h2).2.2 c3.1
    have hunion : (K_x i ∪ K_y i) ∪ K_xy i = K_non i := by
      ext k
      simp only [K_non, K_x, K_y, K_xy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hy, _⟩) | ⟨hx, _⟩) <;> intro hsub
        · exact hx_notV (hsub hx)
        · exact hy_notV (hsub hy)
        · exact hx_notV (hsub hx)
      · intro hnotV
        by_cases hx : S.x ∈ (S.T i).edges k <;> by_cases hy : S.y ∈ (S.T i).edges k
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inl (Or.inl ⟨hx, hy⟩)
        · exact Or.inl (Or.inr ⟨hy, hx⟩)
        · exfalso
          apply hnotV
          intro z hz
          apply Finset.mem_compl.mpr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hx (e ▸ hz), fun e => hy (e ▸ hz)⟩
    rw [← hunion, Finset.card_union_of_disjoint hd_xy_b, Finset.card_union_of_disjoint hd_xy]
  have hKxy_iff_eq : ∀ (i : Fin S.q) (k : Fin 3),
      k ∈ K_xy i ↔ (S.T i).edges k = {S.x, S.y} := by
    intro i k
    simp only [K_xy, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hy⟩
      have hsub : ({S.x, S.y} : Finset (Fin S.m)) ⊆ (S.T i).edges k := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx
        · exact (Finset.mem_singleton.mp hz') ▸ hy
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [(S.T i).edge_card k, Finset.card_pair S.hxy])).symm
    · intro heq
      rw [heq]; simp
  let C_xy : Finset (Fin S.q) :=
    Finset.univ.filter fun i => ∃ k : Fin 3, (S.T i).edges k = {S.x, S.y}
  have hKxy_sum : (∑ i : Fin S.q, (K_xy i).card) = C_xy.card := by
    have hcard_one_or_zero : ∀ i : Fin S.q,
        (K_xy i).card = if i ∈ C_xy then 1 else 0 := by
      intro i
      by_cases hi : i ∈ C_xy
      · simp only [hi, ↓reduceIte]
        obtain ⟨_, k₀, hk₀⟩ := Finset.mem_filter.mp hi
        have heq_sing : K_xy i = {k₀} := by
          ext k
          rw [hKxy_iff_eq, Finset.mem_singleton]
          constructor
          · intro hk; exact (S.T i).edge_inj (hk.trans hk₀.symm)
          · rintro rfl; exact hk₀
        rw [heq_sing, Finset.card_singleton]
      · simp only [hi, ↓reduceIte]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk => ?_)
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, (hKxy_iff_eq i k).mp hk⟩)
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcard_one_or_zero i]
    simp [C_xy]
  have hN_decomp : (∑ i : Fin S.q, (K_non i).card) =
      (∑ i : Fin S.q, (K_x i).card) + (∑ i : Fin S.q, (K_y i).card) + C_xy.card := by
    calc
      ∑ i : Fin S.q, (K_non i).card
        = ∑ i : Fin S.q, ((K_x i).card + (K_y i).card + (K_xy i).card) :=
          Finset.sum_congr rfl fun i _ => hK_part i
      _ = (∑ i : Fin S.q, (K_x i).card) + (∑ i : Fin S.q, (K_y i).card) +
            (∑ i : Fin S.q, (K_xy i).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by rw [hKxy_sum]
  have hc_ge2 : 2 ≤ C_xy.card := by
    have hN := S.hN
    change 14 ≤ ∑ i : Fin S.q, (K_non i).card at hN
    omega
  -- 3. Embedding V.powersetCard 2 into Layer_xy ({x, y} ∪ Y)
  let mkXY : {Y : Finset (Fin S.m) // Y ∈ V.powersetCard 2} → Vertex S.m := fun ⟨Y, hY⟩ =>
    ⟨{S.x, S.y} ∪ Y, by
      obtain ⟨hYV, hY2⟩ := Finset.mem_powersetCard.mp hY
      have hd : Disjoint ({S.x, S.y} : Finset (Fin S.m)) Y := by
        refine Finset.disjoint_left.mpr fun z hz hzY => ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx_notV (hYV hzY)
        · exact hy_notV ((Finset.mem_singleton.mp hz') ▸ hYV hzY)
      rw [Finset.card_union_of_disjoint hd, Finset.card_pair S.hxy, hY2]⟩
  have hmkXY_inj : Function.Injective mkXY := by
    intro ⟨Y₁, hY₁⟩ ⟨Y₂, hY₂⟩ heq
    have hYV₁ := (Finset.mem_powersetCard.mp hY₁).1
    have hYV₂ := (Finset.mem_powersetCard.mp hY₂).1
    have hrec : ∀ {Y : Finset (Fin S.m)}, Y ⊆ V → ({S.x, S.y} ∪ Y) ∩ V = Y := by
      intro Y hYV
      ext z
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hzxy | hzY, hzV⟩
        · exact ((Finset.mem_compl.mp hzV) hzxy).elim
        · exact hzY
      · intro hzY
        exact ⟨Or.inr hzY, hYV hzY⟩
    have hint := congrArg (fun A : Vertex S.m => A.val ∩ V) heq
    dsimp only [mkXY] at hint
    rw [hrec hYV₁, hrec hYV₂] at hint
    exact Subtype.ext hint
  have hpow2_waste :
      ∑ Ysub : {Y // Y ∈ V.powersetCard 2},
        (((Finset.univ : Finset (Fin S.q)).filter fun i => mkXY Ysub ∈ (S.T i).family).card - 3) ≤ 5 := by
    let LayerXY : ColorFamily S.m :=
      Finset.univ.filter fun A => S.x ∈ A.val ∧ S.y ∈ A.val
    calc
      ∑ Ysub : {Y // Y ∈ V.powersetCard 2},
          (((Finset.univ : Finset (Fin S.q)).filter fun i => mkXY Ysub ∈ (S.T i).family).card - 3)
        = ∑ A ∈ (Finset.univ : Finset {Y // Y ∈ V.powersetCard 2}).image mkXY,
            (((Finset.univ : Finset (Fin S.q)).filter fun i => A ∈ (S.T i).family).card - 3) :=
          (Finset.sum_image (s := Finset.univ)
            (f := fun A => ((Finset.univ : Finset (Fin S.q)).filter fun i => A ∈ (S.T i).family).card - 3)
            (g := mkXY) (fun _ _ _ _ h => hmkXY_inj h)).symm
      _ ≤ ∑ A ∈ LayerXY,
            (((Finset.univ : Finset (Fin S.q)).filter fun i => A ∈ (S.T i).family).card - 3) :=
          Finset.sum_le_sum_of_subset (by
            intro A hA
            obtain ⟨Ysub, _, rfl⟩ := Finset.mem_image.mp hA
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;> simp [mkXY])
      _ ≤ 5 := S.waste_xy
  have hCxy_in_mkXY : ∀ (Ysub : {Y // Y ∈ V.powersetCard 2}) (i : Fin S.q),
      i ∈ C_xy → mkXY Ysub ∈ (S.T i).family := by
    intro Ysub i hi
    obtain ⟨_, k, hk_eq⟩ := Finset.mem_filter.mp hi
    exact (S.T i).pair_star k _ (by rw [hk_eq]; exact Finset.subset_union_left)
  -- Helper: any non-ordinary edge of i ∉ C_xy is a mixed edge {w, u} with w ∈ {x, y} and u ∈ V
  have hmixed_edge : ∀ {i : Fin S.q}, i ∉ C_xy → ∀ {k : Fin 3}, k ∈ K_non i →
      ∃ w ∈ ({S.x, S.y} : Finset (Fin S.m)), ∃ u ∈ V, (S.T i).edges k = {w, u} := by
    intro i hi_not k hk_non
    have hnotV : ¬ ((S.T i).edges k ⊆ V) := (Finset.mem_filter.mp hk_non).2
    have hnotXY : ¬ ((S.T i).edges k ⊆ ({S.x, S.y} : Finset (Fin S.m))) := by
      intro hsub
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair S.hxy, (S.T i).edge_card k])
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, heq⟩)
    obtain ⟨w, hwE, hw_notV⟩ := Finset.not_subset.mp hnotV
    obtain ⟨u, huE, hu_notXY⟩ := Finset.not_subset.mp hnotXY
    have hwXY : w ∈ ({S.x, S.y} : Finset (Fin S.m)) := by
      by_contra h
      exact hw_notV (Finset.mem_compl.mpr h)
    have huV : u ∈ V := Finset.mem_compl.mpr hu_notXY
    have hwu_ne : w ≠ u := fun e => hu_notXY (e ▸ hwXY)
    have hsub : ({w, u} : Finset (Fin S.m)) ⊆ (S.T i).edges k := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hwE
      · exact (Finset.mem_singleton.mp hz') ▸ huE
    exact ⟨w, hwXY, u, huV, (Finset.eq_of_subset_of_card_le hsub
      (by rw [(S.T i).edge_card k, Finset.card_pair hwu_ne])).symm⟩
  -- 4. Refute c ≥ 4, c = 3, and c = 2
  by_cases hc4 : 4 ≤ C_xy.card
  · -- Case c ≥ 4: every Y ∈ V.powersetCard 2 wastes ≥ 1, giving C(V.card, 2) ≥ 45 ≤ 5
    have hpow2_ge45 : 45 ≤ (V.powersetCard 2).card := by
      rw [Finset.card_powersetCard]
      calc (45 : ℕ) = Nat.choose 10 2 := by decide
        _ ≤ V.card.choose 2 := Nat.choose_le_choose 2 hV10
    have hsum_ge : (V.powersetCard 2).card ≤ 5 := by
      calc
        (V.powersetCard 2).card
          = ∑ _Ysub : {Y // Y ∈ V.powersetCard 2}, 1 := by
              simp
        _ ≤ ∑ Ysub : {Y // Y ∈ V.powersetCard 2},
              (((Finset.univ : Finset (Fin S.q)).filter fun i => mkXY Ysub ∈ (S.T i).family).card - 3) := by
            refine Finset.sum_le_sum fun Ysub _ => ?_
            have hsub : C_xy ⊆ (Finset.univ : Finset (Fin S.q)).filter
                (fun i => mkXY Ysub ∈ (S.T i).family) :=
              fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCxy_in_mkXY Ysub i hi⟩
            have hc := hc4.trans (Finset.card_le_card hsub)
            omega
        _ ≤ 5 := hpow2_waste
    omega
  · have hKnon_le3 : ∀ i : Fin S.q, (K_non i).card ≤ 3 :=
      fun i => (Finset.card_le_univ _).trans (by decide)
    have hrest_N := (Finset.sum_add_sum_compl C_xy (fun i => (K_non i).card)).symm
    have hCxy_N_le : ∑ i ∈ C_xy, (K_non i).card ≤ 3 * C_xy.card := by
      calc
        ∑ i ∈ C_xy, (K_non i).card ≤ ∑ _i ∈ C_xy, 3 :=
          Finset.sum_le_sum fun i _ => hKnon_le3 i
        _ = 3 * C_xy.card := by simp [Nat.mul_comm]
    have hN_ge14 : 14 ≤ ∑ i : Fin S.q, (K_non i).card := S.hN
    rcases (show C_xy.card = 2 ∨ C_xy.card = 3 by omega) with hc2 | hc3
    · -- Case c = 2: at least 8 mixed edges across C_xyᶜ
      have hrest8 : 8 ≤ ∑ i ∈ C_xyᶜ, (K_non i).card := by omega
      let L_mix : Fin S.q → Finset (Fin S.m) := fun i =>
        if i ∈ C_xyᶜ then V.filter (fun u => ∃ k ∈ K_non i, u ∈ (S.T i).edges k) else ∅
      have hLmix_V : ∀ i : Fin S.q, L_mix i ⊆ V := by
        intro i
        dsimp only [L_mix]
        split_ifs
        · exact Finset.filter_subset _ V
        · exact Finset.empty_subset V
      have hexcess_mix_le5 : hitExcess V 2 1 L_mix ≤ 5 := by
        unfold hitExcess
        rw [← Finset.sum_coe_sort (V.powersetCard 2)]
        refine le_trans ?_ hpow2_waste
        refine Finset.sum_le_sum fun Ysub _ => ?_
        let HitY := (Finset.univ : Finset (Fin S.q)).filter fun i => ¬ Disjoint (L_mix i) Ysub.val
        have hd_C_Hit : Disjoint C_xy HitY := by
          refine Finset.disjoint_left.mpr fun i hiC hiH => ?_
          have hemp : L_mix i = ∅ := by simp [L_mix, hiC]
          exact (Finset.mem_filter.mp hiH).2 (by rw [hemp]; simp)
        have hsub_col : C_xy ∪ HitY ⊆
            (Finset.univ : Finset (Fin S.q)).filter (fun i => mkXY Ysub ∈ (S.T i).family) := by
          intro i hi
          rcases Finset.mem_union.mp hi with hiC | hiH
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCxy_in_mkXY Ysub i hiC⟩
          · obtain ⟨_, hnd⟩ := Finset.mem_filter.mp hiH
            obtain ⟨u, huL, huY⟩ := Finset.not_disjoint_iff.mp hnd
            have hiCc : i ∈ C_xyᶜ := by
              by_contra hnot
              have hiC' : i ∈ C_xy := by simpa using hnot
              have hemp : L_mix i = ∅ := by simp [L_mix, hiC']
              rw [hemp] at huL
              exact Finset.notMem_empty u huL
            simp only [L_mix, hiCc, ↓reduceIte, Finset.mem_filter] at huL
            obtain ⟨huV, k, hk_non, huk⟩ := huL
            obtain ⟨w, hwXY, u', hu'V, hk_eq⟩ := hmixed_edge (Finset.mem_compl.mp hiCc) hk_non
            have hu_eq : u = u' := by
              rw [hk_eq] at huk
              rcases Finset.mem_insert.mp huk with rfl | hu'
              · exact ((Finset.mem_compl.mp huV) hwXY).elim
              · exact Finset.mem_singleton.mp hu'
            subst hu_eq
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (S.T i).pair_star k _ ?_⟩
            rw [hk_eq]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_union_left _ hwXY
            · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp hz') ▸ huY)
        have hcard_col := Finset.card_le_card hsub_col
        rw [Finset.card_union_of_disjoint hd_C_Hit, hc2] at hcard_col
        change hitCount L_mix Ysub.val - 1 ≤ _
        have hHitY_eq : HitY.card = hitCount L_mix Ysub.val := rfl
        omega
      let Act : Finset (Fin S.q) := C_xyᶜ.filter fun i => 0 < (K_non i).card
      have hAct_sum : (∑ i ∈ Act, (K_non i).card) = ∑ i ∈ C_xyᶜ, (K_non i).card := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiCc hinot => ?_
        have hnp : ¬ (0 < (K_non i).card) :=
          fun hp => hinot (Finset.mem_filter.mpr ⟨hiCc, hp⟩)
        omega
      by_cases hAct4 : 4 ≤ Act.card
      · -- Subcase ≥ 4 active colors: pick 1 leaf from each of 4 active colors → C(4,2) = 6 ≤ 5
        obtain ⟨Act4, hAct4_sub, hAct4_card⟩ := Finset.exists_subset_card_eq hAct4
        have hAct_nonempty : ∀ i ∈ Act4, (L_mix i).Nonempty := by
          intro i hi4
          obtain ⟨hiCc, hpos⟩ := Finset.mem_filter.mp (hAct4_sub hi4)
          obtain ⟨k, hk_non⟩ := Finset.card_pos.mp hpos
          obtain ⟨w, _, u, huV, hk_eq⟩ := hmixed_edge (Finset.mem_compl.mp hiCc) hk_non
          refine ⟨u, ?_⟩
          simp only [L_mix, hiCc, ↓reduceIte, Finset.mem_filter]
          exact ⟨huV, k, hk_non, by rw [hk_eq]; simp⟩
        choose leaf_of hleaf_of using fun (i : ↥Act4) => hAct_nonempty i.val i.property
        let L₁ : Fin S.q → Finset (Fin S.m) := fun i =>
          if hi4 : i ∈ Act4 then {leaf_of ⟨i, hi4⟩} else ∅
        have hL₁_sub : ∀ i : Fin S.q, L₁ i ⊆ L_mix i := by
          intro i
          dsimp only [L₁]
          split_ifs with hi4
          · exact Finset.singleton_subset_iff.mpr (hleaf_of ⟨i, hi4⟩)
          · exact Finset.empty_subset _
        have hL₁_sum : (∑ i : Fin S.q, (L₁ i).card) = 4 := by
          have hsplit := (Finset.sum_add_sum_compl Act4 (fun i => (L₁ i).card)).symm
          have hs1 : (∑ i ∈ Act4, (L₁ i).card) = 4 := by
            calc
              ∑ i ∈ Act4, (L₁ i).card = ∑ _i ∈ Act4, 1 := by
                refine Finset.sum_congr rfl fun i hi4 => ?_
                simp [L₁, hi4]
              _ = Act4.card := by simp
              _ = 4 := hAct4_card
          have hs2 : (∑ i ∈ Act4ᶜ, (L₁ i).card) = 0 := by
            refine Finset.sum_eq_zero fun i hic => ?_
            have hnot : i ∉ Act4 := Finset.mem_compl.mp hic
            simp [L₁, hnot]
          omega
        obtain ⟨L₂, hL₂_V, hL₂_card, hL₂_pw, hex₂⟩ :=
          leaf_split_min V 2 1 L₁ (fun i => (hL₁_sub i).trans (hLmix_V i)) (by omega)
        let is4 : List (Fin S.q) := Act4.toList
        have hmap_rep : ((is4.map L₂).map Finset.card) = [1, 1, 1, 1] := by
          rw [List.map_map]
          have hrep : is4.map (Finset.card ∘ L₂) = List.replicate is4.length 1 := by
            refine list_map_const_eq_replicate (Finset.card ∘ L₂) 1 is4 fun i hi => ?_
            have hi4 : i ∈ Act4 := Finset.mem_toList.mp hi
            change (L₂ i).card = 1
            rw [hL₂_card i]
            simp [L₁, hi4]
          have hlen : is4.length = 4 := by rw [Finset.length_toList, hAct4_card]
          rw [hrep, hlen]
          rfl
        have hge6 : 6 ≤ hitExcess V 2 1 L_mix := by
          have h1 := hitExcess_ge_e2List V L₂ hL₂_V hL₂_pw is4 (Finset.nodup_toList Act4)
          rw [hmap_rep] at h1
          have he2_6 : e2List [1, 1, 1, 1] = 6 := by decide
          rw [he2_6] at h1
          exact h1.trans (hex₂.trans (hitExcess_mono V 2 1 hL₁_sub))
        omega
      · -- Subcase ≤ 3 active colors: at least two have all 3 edges mixed → 3 * 3 = 9 ≤ 5
        let Full3 : Finset (Fin S.q) := Act.filter fun i => (K_non i).card = 3
        have hFull3_ge2 : 2 ≤ Full3.card := by
          by_contra! hlt2
          have hsplit_Act : (∑ i ∈ Act, (K_non i).card) =
              (∑ i ∈ Act \ Full3, (K_non i).card) + (∑ i ∈ Full3, (K_non i).card) :=
            (Finset.sum_sdiff (f := fun i => (K_non i).card) (Finset.filter_subset _ Act)).symm
          have hs_full : (∑ i ∈ Full3, (K_non i).card) ≤ 3 * Full3.card := by
            calc
              ∑ i ∈ Full3, (K_non i).card ≤ ∑ _i ∈ Full3, 3 :=
                Finset.sum_le_sum fun i _ => hKnon_le3 i
              _ = 3 * Full3.card := by simp [Nat.mul_comm]
          have hs_rem : (∑ i ∈ Act \ Full3, (K_non i).card) ≤ 2 * (Act \ Full3).card := by
            calc
              ∑ i ∈ Act \ Full3, (K_non i).card ≤ ∑ _i ∈ Act \ Full3, 2 := by
                refine Finset.sum_le_sum fun i hi => ?_
                obtain ⟨hiA, hnot3⟩ := Finset.mem_sdiff.mp hi
                have hne3 : (K_non i).card ≠ 3 :=
                  fun h3 => hnot3 (Finset.mem_filter.mpr ⟨hiA, h3⟩)
                have hle3 := hKnon_le3 i
                omega
              _ = 2 * (Act \ Full3).card := by simp [Nat.mul_comm]
          have hcard_sdiff : (Act \ Full3).card + Full3.card = Act.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Act)
          omega
        obtain ⟨i₁, hi₁F, i₂, hi₂F, hne12⟩ := Finset.one_lt_card.mp (show 1 < Full3.card by omega)
        have h3leaves : ∀ i ∈ Full3, (L_mix i).card = 3 := by
          intro i hiF
          obtain ⟨hiAct, hK3⟩ := Finset.mem_filter.mp hiF
          have hiCc : i ∈ C_xyᶜ := (Finset.mem_filter.mp hiAct).1
          have hK_univ : K_non i = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hK3]; decide)
          have hnot_ord : ∀ k : Fin 3, ¬ ((S.T i).edges k ⊆ V) := by
            intro k
            have hk : k ∈ K_non i := by rw [hK_univ]; exact Finset.mem_univ k
            exact (Finset.mem_filter.mp hk).2
          have hnot_xy : ∀ k : Fin 3, ¬ ((S.T i).edges k ⊆ ({S.x, S.y} : Finset (Fin S.m))) := by
            intro k hsub
            have heq := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair S.hxy, (S.T i).edge_card k])
            exact (Finset.mem_compl.mp hiCc) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, heq⟩)
          have hLmix_eq : L_mix i = V.filter (fun u => ∃ k : Fin 3, u ∈ (S.T i).edges k) := by
            simp only [L_mix, hiCc, ↓reduceIte, hK_univ, Finset.mem_univ, true_and]
          rw [hLmix_eq]
          exact (S.T i).three_mixed_leaves S.x S.y S.hxy hnot_ord hnot_xy
        let Pair12 : Finset (Fin S.q) := {i₁, i₂}
        let L₁ : Fin S.q → Finset (Fin S.m) := fun i =>
          if i ∈ Pair12 then L_mix i else ∅
        have hL₁_sub : ∀ i : Fin S.q, L₁ i ⊆ L_mix i := by
          intro i
          dsimp only [L₁]
          split_ifs
          · exact Finset.Subset.refl _
          · exact Finset.empty_subset _
        have hL₁_sum : (∑ i : Fin S.q, (L₁ i).card) = 6 := by
          have hsplit := (Finset.sum_add_sum_compl Pair12 (fun i => (L₁ i).card)).symm
          have hs1 : (∑ i ∈ Pair12, (L₁ i).card) = 6 := by
            rw [Finset.sum_pair hne12]
            simp only [L₁, Pair12, Finset.mem_insert,
              Finset.mem_singleton, true_or, or_true, ↓reduceIte]
            rw [h3leaves i₁ hi₁F, h3leaves i₂ hi₂F]
          have hs2 : (∑ i ∈ Pair12ᶜ, (L₁ i).card) = 0 := by
            refine Finset.sum_eq_zero fun i hic => ?_
            have hnot : i ∉ Pair12 := Finset.mem_compl.mp hic
            simp [L₁, hnot]
          omega
        obtain ⟨L₂, hL₂_V, hL₂_card, hL₂_pw, hex₂⟩ :=
          leaf_split_min V 2 1 L₁ (fun i => (hL₁_sub i).trans (hLmix_V i)) (by omega)
        let is2 : List (Fin S.q) := [i₁, i₂]
        have hnd2 : is2.Nodup := by simp [is2, hne12]
        have hmap33 : ((is2.map L₂).map Finset.card) = [3, 3] := by
          simp only [is2, List.map_cons, List.map_nil, hL₂_card]
          simp only [L₁, Pair12, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true, ↓reduceIte]
          rw [h3leaves i₁ hi₁F, h3leaves i₂ hi₂F]
        have hge9 : 9 ≤ hitExcess V 2 1 L_mix := by
          have h1 := hitExcess_ge_e2List V L₂ hL₂_V hL₂_pw is2 hnd2
          rw [hmap33] at h1
          have he2_9 : e2List [3, 3] = 9 := by decide
          rw [he2_9] at h1
          exact h1.trans (hex₂.trans (hitExcess_mono V 2 1 hL₁_sub))
        omega
    · -- Case c = 3: at least 5 mixed edges in C_xyᶜ; pick one → ≥ V.card - 1 ≥ 9 ≤ 5
      have hrest5 : 5 ≤ ∑ i ∈ C_xyᶜ, (K_non i).card := by omega
      have hex_mix : ∃ i₀ ∈ C_xyᶜ, ∃ k₀ ∈ K_non i₀, True := by
        by_contra hno
        push Not at hno
        have h0 : (∑ i ∈ C_xyᶜ, (K_non i).card) = 0 := by
          refine Finset.sum_eq_zero fun i hiCc => Finset.card_eq_zero.mpr
            (Finset.eq_empty_iff_forall_notMem.mpr fun k hk => hno i hiCc k hk)
        omega
      obtain ⟨i₀, hi₀Cc, k₀, hk₀_non, _⟩ := hex_mix
      obtain ⟨w₀, hw₀XY, u₀, hu₀V, hk₀_eq⟩ := hmixed_edge (Finset.mem_compl.mp hi₀Cc) hk₀_non
      let Pairs_u₀ : Finset (Finset (Fin S.m)) :=
        (V.erase u₀).image fun v₀ => ({u₀, v₀} : Finset (Fin S.m))
      have hPairs_sub : Pairs_u₀ ⊆ V.powersetCard 2 := by
        intro Y hY
        obtain ⟨v₀, hv₀_er, rfl⟩ := Finset.mem_image.mp hY
        obtain ⟨hvu, hv₀V⟩ := Finset.mem_erase.mp hv₀_er
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hvu.symm⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu₀V
        · exact (Finset.mem_singleton.mp hz') ▸ hv₀V
      have hPairs_card : Pairs_u₀.card = V.card - 1 := by
        have hinj : Set.InjOn (fun v₀ : Fin S.m => ({u₀, v₀} : Finset (Fin S.m)))
            ↑(V.erase u₀) := by
          intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          have hne1 : v₁ ≠ u₀ := (Finset.mem_erase.mp hv₁).1
          have hmem : v₁ ∈ ({u₀, v₂} : Finset (Fin S.m)) := by
            rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact (hne1 h1).elim
          · exact Finset.mem_singleton.mp h2
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hu₀V]
      let PairsSub : Finset {Y // Y ∈ V.powersetCard 2} :=
        Finset.univ.filter fun Ysub => Ysub.val ∈ Pairs_u₀
      have hPairsSub_card : PairsSub.card = V.card - 1 := by
        have himg : PairsSub.image Subtype.val = Pairs_u₀ := by
          ext Y
          simp only [PairsSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨Ysub, hYp, rfl⟩; exact hYp
          · intro hYp; exact ⟨⟨Y, hPairs_sub hYp⟩, hYp, rfl⟩
        calc
          PairsSub.card = (PairsSub.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ = Pairs_u₀.card := by rw [himg]
          _ = V.card - 1 := hPairs_card
      have hPairs_le5 : PairsSub.card ≤ 5 := by
        calc
          PairsSub.card = ∑ _Ysub ∈ PairsSub, 1 := by simp
          _ ≤ ∑ Ysub ∈ PairsSub,
                (((Finset.univ : Finset (Fin S.q)).filter
                  fun i => mkXY Ysub ∈ (S.T i).family).card - 3) := by
              refine Finset.sum_le_sum fun Ysub hYs => ?_
              have hYp : Ysub.val ∈ Pairs_u₀ := (Finset.mem_filter.mp hYs).2
              obtain ⟨v₀, _, hv₀_eq⟩ := Finset.mem_image.mp hYp
              have hu₀Y : u₀ ∈ Ysub.val := by rw [← hv₀_eq]; exact Finset.mem_insert_self _ _
              have hi₀_mem : mkXY Ysub ∈ (S.T i₀).family := by
                refine (S.T i₀).pair_star k₀ _ ?_
                rw [hk₀_eq]
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_union_left _ hw₀XY
                · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp hz') ▸ hu₀Y)
              have hi₀_notC : i₀ ∉ C_xy := Finset.mem_compl.mp hi₀Cc
              have hsub4 : insert i₀ C_xy ⊆ (Finset.univ : Finset (Fin S.q)).filter
                  (fun i => mkXY Ysub ∈ (S.T i).family) := by
                intro i hi
                rcases Finset.mem_insert.mp hi with rfl | hiC
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_mem⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCxy_in_mkXY Ysub i hiC⟩
              have hc4' := Finset.card_le_card hsub4
              rw [Finset.card_insert_of_notMem hi₀_notC, hc3] at hc4'
              omega
          _ ≤ ∑ Ysub : {Y // Y ∈ V.powersetCard 2},
                (((Finset.univ : Finset (Fin S.q)).filter
                  fun i => mkXY Ysub ∈ (S.T i).family).card - 3) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ PairsSub)
          _ ≤ 5 := hpow2_waste
      omega

/-- The layer bounds exclude every witness of `K4.Sieve.DoubleGap`. -/
theorem no_double_gap : ¬ K4.Sieve.DoubleGap := by
  intro hgap
  obtain ⟨S⟩ := doubleGap_implies_survivor hgap
  exact not_doubleSurvivor S

end K4.Double

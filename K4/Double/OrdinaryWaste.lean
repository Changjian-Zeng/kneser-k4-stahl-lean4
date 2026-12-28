import K4.Double.LargeEccentric
import K4.Weighted.Finite

namespace K4.Double

/-- The frequency inequalities leave only a split weight on two points.
The parameters satisfy `12 ≤ m ≤ 14`, two distinct weight-1 points `x ≠ y`,
`q ≤ m - 5` template colors `T : Fin q → EdgeTemplate m` with `N ≥ 14` non-ordinary designated
edges and `≤ 5` excess color appearances on each of the three non-ordinary layers (`x`, `y`, `xy`). -/
structure DoubleSurvivor where
  m : ℕ
  hm12 : 12 ≤ m
  hm14 : m ≤ 14
  q : ℕ
  hq_le : q ≤ m - 5
  x : Fin m
  y : Fin m
  hxy : x ≠ y
  T : Fin q → EdgeTemplate m
  hN : 14 ≤ ∑ i : Fin q,
    ((Finset.univ : Finset (Fin 3)).filter fun k =>
      ¬ ((T i).edges k ⊆ ({x, y} : Finset (Fin m))ᶜ)).card
  waste_x :
    ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter (fun A => x ∈ A.val ∧ y ∉ A.val),
      (((Finset.univ : Finset (Fin q)).filter fun i => A ∈ (T i).family).card - 2) ≤ 5
  waste_y :
    ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter (fun A => y ∈ A.val ∧ x ∉ A.val),
      (((Finset.univ : Finset (Fin q)).filter fun i => A ∈ (T i).family).card - 2) ≤ 5
  waste_xy :
    ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter (fun A => x ∈ A.val ∧ y ∈ A.val),
      (((Finset.univ : Finset (Fin q)).filter fun i => A ∈ (T i).family).card - 3) ≤ 5

/-- Symmetry of `DoubleSurvivor` under swapping the two weight-1 points `x` and `y`. -/
def DoubleSurvivor.swap (S : DoubleSurvivor) : DoubleSurvivor where
  m := S.m
  hm12 := S.hm12
  hm14 := S.hm14
  q := S.q
  hq_le := S.hq_le
  x := S.y
  y := S.x
  hxy := S.hxy.symm
  T := S.T
  hN := by
    rw [Finset.pair_comm S.y S.x]
    exact S.hN
  waste_x := S.waste_y
  waste_y := S.waste_x
  waste_xy := by
    have heq : ((Finset.univ : Finset (Vertex S.m)).filter fun A => S.y ∈ A.val ∧ S.x ∈ A.val) =
        ((Finset.univ : Finset (Vertex S.m)).filter fun A => S.x ∈ A.val ∧ S.y ∈ A.val) := by
      ext A; simp [and_comm]
    rw [heq]
    exact S.waste_xy

/-- Maximum global waste budget `E`
before subtracting `d * (m - 5)` for `d` small colors (`11, 21, 26, 21` for `m = 12..15`). -/
def eBudget (m : ℕ) : ℕ :=
  (m - 5) * K4.Sieve.general m + (29 - m) - m.choose 4 - 2 * (m - 1).choose 3

/-- Accumulate a lower bound on ordinary waste in order.
`W = ∑_i min(v - 3, r_i * ∑_{j < i} r_j)`. -/
def seqWasteAux (v prev : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => min (v - 3) (r * prev) + seqWasteAux v (prev + r) rs

def seqWaste (v : ℕ) (rs : List ℕ) : ℕ :=
  seqWasteAux v 0 rs

private theorem eBudget_lt_pairStar {m v : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (hv : v = m - 1 ∨ v = m - 2) :
    eBudget m < (v - 2).choose 2 := by
  rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl <;> decide

private theorem d_le_two_of_budget {m d : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15)
    (hbud : d * (m - 5) ≤ eBudget m) : d ≤ 2 := by
  have he : (m = 12 ∧ eBudget 12 = 11) ∨ (m = 13 ∧ eBudget 13 = 21) ∨
      (m = 14 ∧ eBudget 14 = 26) ∨ (m = 15 ∧ eBudget 15 = 21) := by
    rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

private theorem general_ge_m_sub_five {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15) :
    m - 5 ≤ K4.Sieve.general m := by
  rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem demand_le_cap {m : ℕ} (hm12 : 12 ≤ m) (hm15 : m ≤ 15) :
    m.choose 4 + 2 * (m - 1).choose 3 ≤ (m - 5) * K4.Sieve.general m + (29 - m) := by
  rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 by omega) with rfl | rfl | rfl | rfl <;> decide

private def ordEdgeCount {m : ℕ} (V : Finset (Fin m)) (T : EdgeTemplate m) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter fun k => T.edges k ⊆ V).card

private def partOrdWaste {m : ℕ} {ι : Type*} (T : ι → EdgeTemplate m)
    (V : Finset (Fin m)) (seen : Finset ι) : ℕ :=
  ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter (fun A => A.val ⊆ V),
    ((seen.filter fun i => A ∈ (T i).family).card - 1)

/-- Lower bound for the waste added by one more ordinary edge family. -/
private theorem seq_waste_step {m : ℕ} {ι : Type*} [DecidableEq ι]
    (T : ι → EdgeTemplate m) (V : Finset (Fin m)) (_hV4 : 4 ≤ V.card)
    (seen : Finset ι) (c : ι) (hc_not : c ∉ seen)
    (hno_share : ∀ c₁ ∈ insert c seen, ∀ c₂ ∈ insert c seen, c₁ ≠ c₂ →
      ∀ k₁ k₂ : Fin 3, (T c₁).edges k₁ ⊆ V → (T c₁).edges k₁ ≠ (T c₂).edges k₂) :
    partOrdWaste T V seen +
      min (V.card - 3) (ordEdgeCount V (T c) * ∑ i ∈ seen, ordEdgeCount V (T i)) ≤
        partOrdWaste T V (insert c seen) := by
  classical
  let Ord4 : ColorFamily m := Finset.univ.filter fun A => A.val ⊆ V
  let Hit : ColorFamily m :=
    Ord4.filter fun A => A ∈ (T c).family ∧ ∃ i ∈ seen, A ∈ (T i).family
  have hinc : partOrdWaste T V (insert c seen) = partOrdWaste T V seen + Hit.card := by
    unfold partOrdWaste
    change ∑ A ∈ Ord4, (((insert c seen).filter fun i => A ∈ (T i).family).card - 1) =
      (∑ A ∈ Ord4, ((seen.filter fun i => A ∈ (T i).family).card - 1)) + Hit.card
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hAc : A ∈ (T c).family
    · rw [Finset.filter_insert]
      simp only [hAc, true_and, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => hc_not (Finset.mem_filter.mp h).1)]
      by_cases hex : ∃ i ∈ seen, A ∈ (T i).family
      · obtain ⟨i₀, hi₀s, hi₀A⟩ := hex
        have hpos : 1 ≤ (seen.filter fun i => A ∈ (T i).family).card :=
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀s, hi₀A⟩⟩
        have hex' : ∃ i ∈ seen, A ∈ (T i).family := ⟨i₀, hi₀s, hi₀A⟩
        simp only [hex', ↓reduceIte]
        omega
      · have hemp : (seen.filter fun i => A ∈ (T i).family) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun i his hiA => hex ⟨i, his, hiA⟩
        simp only [hex, ↓reduceIte, hemp, Finset.card_empty]
    · rw [Finset.filter_insert]
      simp only [hAc, false_and, ↓reduceIte, Nat.add_zero]
  let ordEdges : ι → Finset (Finset (Fin m)) := fun i =>
    ((Finset.univ : Finset (Fin 3)).filter fun k => (T i).edges k ⊆ V).image (T i).edges
  have hordEdges_card : ∀ i : ι, (ordEdges i).card = ordEdgeCount V (T i) :=
    fun i => Finset.card_image_of_injective _ (T i).edge_inj
  let E_curr := ordEdges c
  let E_prev := seen.biUnion ordEdges
  have hEprev_card : E_prev.card = ∑ i ∈ seen, ordEdgeCount V (T i) := by
    have hpw : (seen : Set ι).PairwiseDisjoint ordEdges := by
      intro i₁ hi₁ i₂ hi₂ hne
      refine Finset.disjoint_left.mpr fun E hE₁ hE₂ => ?_
      obtain ⟨k₁, hk₁f, rfl⟩ := Finset.mem_image.mp hE₁
      obtain ⟨k₂, _, hk₂eq⟩ := Finset.mem_image.mp hE₂
      exact hno_share i₁ (Finset.mem_insert_of_mem hi₁) i₂ (Finset.mem_insert_of_mem hi₂) hne
        k₁ k₂ (Finset.mem_filter.mp hk₁f).2 hk₂eq.symm
    rw [Finset.card_biUnion hpw]
    exact Finset.sum_congr rfl fun i _ => hordEdges_card i
  have hEcurr_spec : ∀ E ∈ E_curr,
      E ⊆ V ∧ E.card = 2 ∧ ∀ A : Vertex m, E ⊆ A.val → A ∈ (T c).family := by
    intro E hE
    obtain ⟨k, hkf, rfl⟩ := Finset.mem_image.mp hE
    exact ⟨(Finset.mem_filter.mp hkf).2, (T c).edge_card k, (T c).pair_star k⟩
  have hEprev_spec : ∀ E' ∈ E_prev,
      E' ⊆ V ∧ E'.card = 2 ∧ ∃ i ∈ seen, ∀ A : Vertex m, E' ⊆ A.val → A ∈ (T i).family := by
    intro E' hE'
    obtain ⟨i, his, hEi⟩ := Finset.mem_biUnion.mp hE'
    obtain ⟨k, hkf, rfl⟩ := Finset.mem_image.mp hEi
    exact ⟨(Finset.mem_filter.mp hkf).2, (T i).edge_card k, i, his, (T i).pair_star k⟩
  have hcurr_ne_prev : ∀ E ∈ E_curr, ∀ E' ∈ E_prev, E ≠ E' := by
    intro E hE E' hE' heq
    obtain ⟨k₁, hk₁f, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨i, his, hEi⟩ := Finset.mem_biUnion.mp hE'
    obtain ⟨k₂, _, hk₂eq⟩ := Finset.mem_image.mp hEi
    have hci : c ≠ i := fun e => hc_not (e ▸ his)
    exact hno_share c (Finset.mem_insert_self c seen) i (Finset.mem_insert_of_mem his) hci
      k₁ k₂ (Finset.mem_filter.mp hk₁f).2 (heq.trans hk₂eq.symm)
  rw [hinc]
  apply Nat.add_le_add_left
  by_cases hmeet : ∃ E ∈ E_curr, ∃ E' ∈ E_prev, ¬ Disjoint E E'
  · obtain ⟨E, hE, E', hE', hnd⟩ := hmeet
    obtain ⟨hEV, hE2, hEstar⟩ := hEcurr_spec E hE
    obtain ⟨hE'V, hE'2, i₀, hi₀s, hE'star⟩ := hEprev_spec E' hE'
    have hneEE' : E ≠ E' := hcurr_ne_prev E hE E' hE'
    have hU_sub : E ∪ E' ⊆ V := Finset.union_subset hEV hE'V
    have hU_card : (E ∪ E').card = 3 := by
      obtain ⟨z₀, hz₀1, hz₀2⟩ := Finset.not_disjoint_iff.mp hnd
      have hi_pos : 1 ≤ (E ∩ E').card :=
        Finset.card_pos.mpr ⟨z₀, Finset.mem_inter.mpr ⟨hz₀1, hz₀2⟩⟩
      have hi_lt2 : (E ∩ E').card < 2 := by
        by_contra hge2
        have hsub12 : E ⊆ E' := by
          have heq := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_left (s₁ := E) (s₂ := E')) (by omega)
          rw [← heq]; exact Finset.inter_subset_right
        exact hneEE' (Finset.eq_of_subset_of_card_le hsub12 (by omega))
      have hu := Finset.card_union_add_card_inter E E'
      omega
    let Star3 := (V.powersetCard 4).filter fun X => E ∪ E' ⊆ X
    have hStar3_card : Star3.card = V.card - 3 := by
      have hc := Finset.card_filter_powersetCard_subset (E ∪ E') V 4 hU_sub
        (by rw [hU_card]; decide)
      change Star3.card = (V.card - (E ∪ E').card).choose (4 - (E ∪ E').card) at hc
      rw [hU_card] at hc
      simpa using hc
    have hStar3_sub : Star3 ⊆ Hit.image Subtype.val := by
      intro X hX
      obtain ⟨hXpow, hUX⟩ := Finset.mem_filter.mp hX
      obtain ⟨hXV, hX4⟩ := Finset.mem_powersetCard.mp hXpow
      let A : Vertex m := ⟨X, hX4⟩
      refine Finset.mem_image.mpr ⟨A, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ A, hXV⟩, ?_, ?_⟩
      · exact hEstar A (Finset.subset_union_left.trans hUX)
      · exact ⟨i₀, hi₀s, hE'star A (Finset.subset_union_right.trans hUX)⟩
    have hHit_ge : V.card - 3 ≤ Hit.card := by
      calc
        V.card - 3 = Star3.card := hStar3_card.symm
        _ ≤ (Hit.image Subtype.val).card := Finset.card_le_card hStar3_sub
        _ = Hit.card := Finset.card_image_of_injective _ Subtype.val_injective
    exact (Nat.min_le_left _ _).trans hHit_ge
  · push Not at hmeet
    let P_prod := E_curr ×ˢ E_prev
    let U_curr := E_curr.biUnion id
    have hinj_union : Set.InjOn (fun p : Finset (Fin m) × Finset (Fin m) => p.1 ∪ p.2) ↑P_prod := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨hE₁, hE₁'⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hE₂, hE₂'⟩ := Finset.mem_product.mp hp₂
      have hrec : ∀ {E E' : Finset (Fin m)}, E ∈ E_curr → E' ∈ E_prev →
          (E ∪ E') ∩ U_curr = E ∧ (E ∪ E') \ E = E' := by
        intro E E' hEc hEp
        have hEU : E ⊆ U_curr := fun z hz => Finset.mem_biUnion.mpr ⟨E, hEc, hz⟩
        have hdE'U : Disjoint E' U_curr := by
          refine Finset.disjoint_left.mpr fun z hz' hzU => ?_
          obtain ⟨E₀, hE₀, hz₀⟩ := Finset.mem_biUnion.mp hzU
          exact Finset.disjoint_left.mp (hmeet E₀ hE₀ E' hEp) hz₀ hz'
        have hdEE' : Disjoint E E' := hmeet E hEc E' hEp
        refine ⟨?_, ?_⟩
        · ext z
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hzE | hzE', hzU⟩
            · exact hzE
            · exact (Finset.disjoint_left.mp hdE'U hzE' hzU).elim
          · intro hzE
            exact ⟨Or.inl hzE, hEU hzE⟩
        · ext z
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzE | hzE', hnotE⟩
            · exact (hnotE hzE).elim
            · exact hzE'
          · intro hzE'
            exact ⟨Or.inr hzE', fun hzE => Finset.disjoint_left.mp hdEE' hzE hzE'⟩
      have hr₁ := hrec hE₁ hE₁'
      have hr₂ := hrec hE₂ hE₂'
      have heq1 : p₁.1 = p₂.1 := by rw [← hr₁.1, ← hr₂.1, heq]
      have heq2 : p₁.2 = p₂.2 := by rw [← hr₁.2, ← hr₂.2, heq, heq1]
      exact Prod.ext heq1 heq2
    have hsub_hit : P_prod.image (fun p => p.1 ∪ p.2) ⊆ Hit.image Subtype.val := by
      intro X hX
      obtain ⟨⟨E, E'⟩, hp, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hE, hE'⟩ := Finset.mem_product.mp hp
      obtain ⟨hEV, hE2, hEstar⟩ := hEcurr_spec E hE
      obtain ⟨hE'V, hE'2, i₀, hi₀s, hE'star⟩ := hEprev_spec E' hE'
      have hd := hmeet E hE E' hE'
      have hcard4 : (E ∪ E').card = 4 := by
        rw [Finset.card_union_of_disjoint hd, hE2, hE'2]
      let A : Vertex m := ⟨E ∪ E', hcard4⟩
      refine Finset.mem_image.mpr ⟨A, ?_, rfl⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.union_subset hEV hE'V⟩,
          hEstar A Finset.subset_union_left,
          ⟨i₀, hi₀s, hE'star A Finset.subset_union_right⟩⟩
    have hHit_ge : ordEdgeCount V (T c) * (∑ i ∈ seen, ordEdgeCount V (T i)) ≤ Hit.card := by
      calc
        ordEdgeCount V (T c) * (∑ i ∈ seen, ordEdgeCount V (T i))
          = E_curr.card * E_prev.card := by rw [hordEdges_card c, hEprev_card]
        _ = P_prod.card := (Finset.card_product E_curr E_prev).symm
        _ = (P_prod.image fun p => p.1 ∪ p.2).card :=
            (Finset.card_image_of_injOn hinj_union).symm
        _ ≤ (Hit.image Subtype.val).card := Finset.card_le_card hsub_hit
        _ = Hit.card := Finset.card_image_of_injective _ Subtype.val_injective
    exact (Nat.min_le_right _ _).trans hHit_ge

/-- Sequential ordinary waste induction along a duplicate-free list `cs`. -/
private theorem seq_waste_list {m : ℕ} {ι : Type*} [DecidableEq ι]
    (T : ι → EdgeTemplate m) (V : Finset (Fin m)) (hV4 : 4 ≤ V.card) :
    ∀ (cs : List ι) (seen : Finset ι),
      cs.Nodup →
      (∀ x ∈ cs, x ∉ seen) →
      (∀ c₁ ∈ seen ∪ cs.toFinset, ∀ c₂ ∈ seen ∪ cs.toFinset, c₁ ≠ c₂ →
        ∀ k₁ k₂ : Fin 3, (T c₁).edges k₁ ⊆ V → (T c₁).edges k₁ ≠ (T c₂).edges k₂) →
      partOrdWaste T V seen +
        seqWasteAux V.card (∑ i ∈ seen, ordEdgeCount V (T i)) (cs.map (fun i => ordEdgeCount V (T i))) ≤
          partOrdWaste T V (seen ∪ cs.toFinset)
  | [], seen, _, _, _ => by simp [seqWasteAux]
  | c :: rest, seen, hnd, hdisj, hno_share => by
    obtain ⟨hc_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hc_not : c ∉ seen := hdisj c List.mem_cons_self
    have hsub_step : insert c seen ⊆ seen ∪ (c :: rest).toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.mem_union_left _ hxs
    have hstep := seq_waste_step T V hV4 seen c hc_not
      (fun c₁ hc₁ c₂ hc₂ hne => hno_share c₁ (hsub_step hc₁) c₂ (hsub_step hc₂) hne)
    have hunion_eq : insert c seen ∪ rest.toFinset = seen ∪ (c :: rest).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    have hdisj_rest : ∀ x ∈ rest, x ∉ insert c seen := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxs
      · exact hc_rest hx
      · exact hdisj x (List.mem_cons_of_mem c hx) hxs
    have hih := seq_waste_list T V hV4 rest (insert c seen) hnd_rest hdisj_rest
      (by rw [hunion_eq]; exact hno_share)
    have hsum_ins : (∑ i ∈ insert c seen, ordEdgeCount V (T i)) =
        (∑ i ∈ seen, ordEdgeCount V (T i)) + ordEdgeCount V (T c) := by
      rw [Finset.sum_insert hc_not, Nat.add_comm]
    rw [hsum_ins, hunion_eq] at hih
    simp only [List.map_cons, seqWasteAux]
    omega

theorem list_map_const_eq_replicate {α β : Type*} (f : α → β) (b : β) :
    ∀ (l : List α), (∀ x ∈ l, f x = b) → l.map f = List.replicate l.length b
  | [], _ => rfl
  | a :: rest, h => by
    have ha : f a = b := h a List.mem_cons_self
    have hrest : rest.map f = List.replicate rest.length b :=
      list_map_const_eq_replicate f b rest fun x hx => h x (List.mem_cons_of_mem a hx)
    simp [List.replicate_succ, ha, hrest]

/-- Finite frequency check over all `(m, isSingle, d, f₀, f₁, f₂)`
confirming that `v = m - 1` (`isSingle = true`) and `m = 15` have zero solutions, while every
surviving configuration satisfies `m ≤ 14`, `N ≥ 14`, and `J ≤ 5`. -/
private def checkFreqs (mIdx : Fin 4) (isSingle : Bool) (d : Fin 3)
    (f0 f1 f2 : Fin 11) : Bool :=
  let m := mIdx.val + 12
  let t := m - 5
  let v := if isSingle then m - 1 else m - 2
  if d.val + f0.val + f1.val + f2.val ≤ t then
    let f3 := t - (d.val + f0.val + f1.val + f2.val)
    let rs := List.replicate f0.val 0 ++ List.replicate f1.val 1 ++
              List.replicate f2.val 2 ++ List.replicate f3 3
    let W := seqWaste v rs
    let E := eBudget m
    let bSum := f0.val * bBound m v 0 + f1.val * bBound m v 1 +
                f2.val * bBound m v 2 + f3 * bBound m v 3
    if W + d.val * t ≤ E ∧
       v.choose 4 + W ≤ (29 - m) + d.val * K4.Sieve.general v + bSum then
      decide (isSingle = false) &&
      decide (m ≤ 14) &&
      decide (14 ≤ 3 * f0.val + 2 * f1.val + f2.val) &&
      decide (E - d.val * t - W ≤ 5)
    else
      true
  else
    true

private theorem checkFreqs_all_ok :
    ∀ (mIdx : Fin 4) (isSingle : Bool) (d : Fin 3) (f0 f1 f2 : Fin 11),
      checkFreqs mIdx isSingle d f0 f1 f2 = true := by
  decide +kernel

/-- Any witness of `K4.Sieve.DoubleGap` yields a
`DoubleSurvivor` (`12 ≤ m ≤ 14`, two distinct weight-1 points `x ≠ y`, `N ≥ 14`, layer wastes `≤ 5`). -/
theorem doubleGap_implies_survivor : K4.Sieve.DoubleGap → Nonempty DoubleSurvivor := by
  classical
  rintro ⟨m, t, v, Q, hm12, hm15, ht, hv_sum, hsep, hshort, hrest, hclasses⟩
  -- 1. Partition colors into large (expanded to EdgeTemplate) and small
  let L_set : Finset (Fin t) :=
    Finset.univ.filter fun c => K4.Sieve.general m - (m - 5) < (colorClass Q c).card
  let S_set : Finset (Fin t) := L_setᶜ
  let d : ℕ := S_set.card
  have hLS_card : L_set.card + d = t := by
    have h := Finset.card_add_card_compl L_set
    rw [Fintype.card_fin] at h
    exact h
  have hex_T : ∀ c : ↥L_set, ∃ T : EdgeTemplate m, colorClass Q c.val ⊆ T.family := by
    intro ⟨c, hcL⟩
    have hlarge : K4.Sieve.general m - (m - 5) < (colorClass Q c).card :=
      (Finset.mem_filter.mp hcL).2
    exact large_color_in_template hm12 hm15 (colorClass Q c)
      (colorClass_isIntersecting Q hsep c) ((hclasses c).2.1 hlarge) hlarge
  choose T_sub hT_sub using hex_T
  let F' : Fin t → ColorFamily m := fun c =>
    if hc : c ∈ L_set then (T_sub ⟨c, hc⟩).family else colorClass Q c
  let Q' : PaletteAssignment m t := palettesOf F'
  have hQ_sub_Q' : ∀ A : Vertex m, Q A ⊆ Q' A := by
    intro A c hcQ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
    have hA_cc : A ∈ colorClass Q c := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hcQ⟩
    dsimp only [F']
    split_ifs with hcL
    · exact hT_sub ⟨c, hcL⟩ hA_cc
    · exact hA_cc
  have hshort' : shortfall (weightedDemand 1 v) Q' ≤ 29 - m := by
    refine le_trans ?_ hshort
    unfold shortfall
    refine Finset.sum_le_sum fun A _ => ?_
    have hc := Finset.card_le_card (hQ_sub_Q' A)
    omega
  -- 2. Global appearance & waste identity
  have hsum_Q'_eq : (∑ A : Vertex m, (Q' A).card) = ∑ c : Fin t, (F' c).card := by
    calc
      ∑ A : Vertex m, (Q' A).card
        = ∑ A : Vertex m, ∑ c : Fin t, if A ∈ F' c then 1 else 0 :=
          Finset.sum_congr rfl fun A _ => Finset.card_filter _ _
      _ = ∑ c : Fin t, ∑ A : Vertex m, if A ∈ F' c then 1 else 0 := Finset.sum_comm
      _ = ∑ c : Fin t, (F' c).card :=
          Finset.sum_congr rfl fun c _ => (Finset.card_filter (fun A => A ∈ F' c) Finset.univ).symm.trans
            (by congr; ext A; simp)
  have hsum_F'_le : (∑ c : Fin t, (F' c).card) + d * (m - 5) ≤ t * K4.Sieve.general m := by
    have hsplit := (Finset.sum_add_sum_compl L_set (fun c => (F' c).card)).symm
    have hL_sum : ∑ c ∈ L_set, (F' c).card ≤ L_set.card * K4.Sieve.general m := by
      calc
        ∑ c ∈ L_set, (F' c).card
          ≤ ∑ _c ∈ L_set, K4.Sieve.general m := by
            refine Finset.sum_le_sum fun c hc => ?_
            simp only [F', hc, ↓reduceDIte]
            exact (T_sub ⟨c, hc⟩).family_le
        _ = L_set.card * K4.Sieve.general m := by simp
    have hS_sum : ∑ c ∈ S_set, (F' c).card ≤ d * (K4.Sieve.general m - (m - 5)) := by
      calc
        ∑ c ∈ S_set, (F' c).card
          ≤ ∑ _c ∈ S_set, (K4.Sieve.general m - (m - 5)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hnotL : c ∉ L_set := Finset.mem_compl.mp hc
            simp only [F', hnotL, ↓reduceDIte]
            have hnot_gt : ¬ (K4.Sieve.general m - (m - 5) < (colorClass Q c).card) :=
              fun hgt => hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hgt⟩)
            omega
        _ = d * (K4.Sieve.general m - (m - 5)) := by simp [d]
    have hgen_ge := general_ge_m_sub_five hm12 hm15
    have hmul : L_set.card * K4.Sieve.general m + d * (K4.Sieve.general m - (m - 5)) + d * (m - 5) =
        t * K4.Sieve.general m := by
      have h1 : d * (K4.Sieve.general m - (m - 5)) + d * (m - 5) = d * K4.Sieve.general m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hgen_ge]
      rw [Nat.add_assoc, h1, ← Nat.add_mul, hLS_card]
    rw [hsplit]
    change (∑ c ∈ L_set, (F' c).card) + (∑ c ∈ S_set, (F' c).card) + d * (m - 5) ≤ _
    omega
  have hdemand_eq : (∑ A : Vertex m, weightedDemand 1 v A) =
      m.choose 4 + 2 * (m - 1).choose 3 := by
    rw [weightedDemand_sum_closed 1 v, hv_sum]
    omega
  have hglobal_waste :
      (∑ A : Vertex m, ((Q' A).card - weightedDemand 1 v A)) + d * (m - 5) ≤ eBudget m := by
    have hpt : (∑ A : Vertex m, ((Q' A).card - weightedDemand 1 v A)) +
        (∑ A : Vertex m, weightedDemand 1 v A) =
        (∑ A : Vertex m, (Q' A).card) + shortfall (weightedDemand 1 v) Q' := by
      unfold shortfall
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ => by omega
    have hcap := demand_le_cap hm12 hm15
    have hmul_t : t * K4.Sieve.general m = (m - 5) * K4.Sieve.general m :=
      congrArg (· * K4.Sieve.general m) ht
    unfold eBudget
    rw [hsum_Q'_eq, hdemand_eq] at hpt
    omega
  have hd_le2 : d ≤ 2 := d_le_two_of_budget hm12 hm15 (by omega)
  -- 3. Classify support of v (∑ i, v i = 2)
  unfold PointWeight at v
  let Supp : Finset (Fin m) := Finset.univ.filter fun i => 0 < v i
  let V_ord : Finset (Fin m) := Suppᶜ
  have hSupp_sum : (∑ i ∈ Supp, v i) = 2 := by
    rw [← hv_sum]
    refine Finset.sum_subset (Finset.subset_univ Supp) fun i _ hinot => ?_
    have hnot : ¬ (0 < v i) := fun hpos => hinot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    omega
  have hSupp_card_le2 : Supp.card ≤ 2 := by
    calc
      Supp.card = ∑ _i ∈ Supp, 1 := by simp
      _ ≤ ∑ i ∈ Supp, v i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ = 2 := hSupp_sum
  have hSupp_pos : 1 ≤ Supp.card := by
    by_contra h0
    have hemp : Supp = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hSupp_sum
    omega
  have hV_ord_card : V_ord.card = m - Supp.card := by
    have h := Finset.card_add_card_compl Supp
    rw [Fintype.card_fin] at h
    change Supp.card + V_ord.card = m at h
    omega
  have hSupp_cases : Supp.card = 1 ∨ Supp.card = 2 := by omega
  have hV_ord_cases : V_ord.card = m - 1 ∨ V_ord.card = m - 2 := by
    rcases hSupp_cases with h1 | h2 <;> [left; right] <;> omega
  have hV10 : 10 ≤ V_ord.card := by omega
  have hv_zero_on_V : ∀ i ∈ V_ord, v i = 0 := by
    intro i hi
    have hnot : i ∉ Supp := Finset.mem_compl.mp hi
    have hnp : ¬ (0 < v i) := fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
    omega
  let Ord4 : ColorFamily m := Finset.univ.filter fun A => A.val ⊆ V_ord
  have hOrd4_card : Ord4.card = V_ord.card.choose 4 := by
    have himg : Ord4.image Subtype.val = V_ord.powersetCard 4 := by
      ext X
      simp only [Ord4, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨A, hAV, rfl⟩; exact ⟨hAV, A.property⟩
      · rintro ⟨hXV, hX4⟩; exact ⟨⟨X, hX4⟩, hXV, rfl⟩
    calc
      Ord4.card = (Ord4.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ = (V_ord.powersetCard 4).card := by rw [himg]
      _ = V_ord.card.choose 4 := Finset.card_powersetCard 4 V_ord
  have hOrd4_demand : ∀ A ∈ Ord4, weightedDemand 1 v A = 1 := by
    intro A hA
    have hAV : A.val ⊆ V_ord := (Finset.mem_filter.mp hA).2
    change 1 + ∑ i ∈ A.val, v i = 1
    have h0 : (∑ i ∈ A.val, v i) = 0 :=
      Finset.sum_eq_zero fun i hi => hv_zero_on_V i (hAV hi)
    rw [h0]
  -- 4. Small color ordinary capacity via DoubleGap built-in restriction bound
  have hS_ord_le : ∀ c ∈ S_set, ((F' c).filter fun A => A.val ⊆ V_ord).card ≤
      K4.Sieve.general V_ord.card := by
    intro c hcS
    have hnotL : c ∉ L_set := Finset.mem_compl.mp hcS
    simp only [F', hnotL, ↓reduceDIte]
    let eV : ↥V_ord ≃ Fin V_ord.card := Finset.equivFin V_ord
    let fEmb : Fin V_ord.card ↪ Fin m :=
      ⟨fun i => (eV.symm i).val, fun _ _ h => eV.symm.injective (Subtype.ext h)⟩
    have hmap_eq : Finset.univ.map fEmb = V_ord := by
      ext z
      simp only [fEmb, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (eV.symm i).property
      · intro hz
        refine ⟨eV ⟨z, hz⟩, ?_⟩
        change (eV.symm (eV ⟨z, hz⟩)).val = z
        rw [Equiv.symm_apply_apply]
    have horig := K4.Shape.original_on_points Q fEmb (Function.Embedding.refl _) c
    change ((colorClass Q c).filter fun A => A.val ⊆ Finset.univ.map fEmb) = _ at horig
    rw [hmap_eq] at horig
    change ((colorClass Q c).filter fun A => A.val ⊆ V_ord).card ≤ _
    rw [horig, Finset.card_map]
    exact hrest (by omega) fEmb c
  -- 5. Distinct template colors cannot share an ordinary designated edge
  have hno_share_L : ∀ c₁ : ↥L_set, ∀ c₂ : ↥L_set, c₁ ≠ c₂ →
      ∀ k₁ k₂ : Fin 3, (T_sub c₁).edges k₁ ⊆ V_ord → (T_sub c₁).edges k₁ ≠ (T_sub c₂).edges k₂ := by
    intro c₁ c₂ hne k₁ k₂ hk₁V heq_e
    let E := (T_sub c₁).edges k₁
    have hE2 : E.card = 2 := (T_sub c₁).edge_card k₁
    let StarE := (V_ord.powersetCard 4).filter fun X => E ⊆ X
    have hStarE_card : StarE.card = (V_ord.card - 2).choose 2 := by
      have hc := Finset.card_filter_powersetCard_subset E V_ord 4 hk₁V (by rw [hE2]; decide)
      change StarE.card = (V_ord.card - E.card).choose (4 - E.card) at hc
      rwa [hE2] at hc
    let StarVtx : ColorFamily m := Ord4.filter fun A => E ⊆ A.val
    have hStarVtx_card : StarE.card ≤ StarVtx.card := by
      have hsub : StarE ⊆ StarVtx.image Subtype.val := by
        intro X hX
        obtain ⟨hXpow, hEX⟩ := Finset.mem_filter.mp hX
        obtain ⟨hXV, hX4⟩ := Finset.mem_powersetCard.mp hXpow
        exact Finset.mem_image.mpr ⟨⟨X, hX4⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXV⟩, hEX⟩, rfl⟩
      calc
        StarE.card ≤ (StarVtx.image Subtype.val).card := Finset.card_le_card hsub
        _ = StarVtx.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hwaste_on_Star : ∀ A ∈ StarVtx, 1 ≤ (Q' A).card - weightedDemand 1 v A := by
      intro A hAs
      obtain ⟨hAo, hEA⟩ := Finset.mem_filter.mp hAs
      rw [hOrd4_demand A hAo]
      have hc1_mem : c₁.val ∈ Q' A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [F', c₁.property, ↓reduceDIte]
        exact (T_sub c₁).pair_star k₁ A hEA
      have hc2_mem : c₂.val ∈ Q' A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [F', c₂.property, ↓reduceDIte]
        exact (T_sub c₂).pair_star k₂ A (heq_e ▸ hEA)
      have hne_val : c₁.val ≠ c₂.val := fun e => hne (Subtype.ext e)
      have hpair_sub : ({c₁.val, c₂.val} : Finset (Fin t)) ⊆ Q' A := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hc1_mem
        · exact (Finset.mem_singleton.mp hz') ▸ hc2_mem
      have hc := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hne_val] at hc
      omega
    have hsum_ge : (V_ord.card - 2).choose 2 ≤
        ∑ A : Vertex m, ((Q' A).card - weightedDemand 1 v A) := by
      calc
        (V_ord.card - 2).choose 2 = StarE.card := hStarE_card.symm
        _ ≤ StarVtx.card := hStarVtx_card
        _ = ∑ _A ∈ StarVtx, 1 := by simp
        _ ≤ ∑ A ∈ StarVtx, ((Q' A).card - weightedDemand 1 v A) :=
            Finset.sum_le_sum fun A hA => hwaste_on_Star A hA
        _ ≤ ∑ A : Vertex m, ((Q' A).card - weightedDemand 1 v A) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ StarVtx)
    have hlt := eBudget_lt_pairStar hm12 hm15 hV_ord_cases
    omega
  -- 6. Bucket L_set by r ∈ {0, 1, 2, 3} and establish sequential waste W
  let L_univ : Finset ↥L_set := Finset.univ
  let r_sub : ↥L_set → ℕ := fun c => ordEdgeCount V_ord (T_sub c)
  have hr_le3 : ∀ c : ↥L_set, r_sub c ≤ 3 :=
    fun c => (Finset.card_le_univ _).trans (by decide)
  let B0 : Finset ↥L_set := L_univ.filter fun c => r_sub c = 0
  let B1 : Finset ↥L_set := L_univ.filter fun c => r_sub c = 1
  let B2 : Finset ↥L_set := L_univ.filter fun c => r_sub c = 2
  let B3 : Finset ↥L_set := L_univ.filter fun c => r_sub c = 3
  let f0 := B0.card
  let f1 := B1.card
  let f2 := B2.card
  let f3 := B3.card
  have hdisj01 : Disjoint B0 B1 :=
    Finset.disjoint_left.mpr fun c h0 h1 => by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hdisj01_2 : Disjoint (B0 ∪ B1) B2 :=
    Finset.disjoint_left.mpr fun c h01 h2 => by
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
  have hdisj012_3 : Disjoint ((B0 ∪ B1) ∪ B2) B3 :=
    Finset.disjoint_left.mpr fun c h012 h3 => by
      have e3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h012 with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
  have hB_union : ((B0 ∪ B1) ∪ B2) ∪ B3 = L_univ := by
    ext c
    simp only [L_univ, B0, B1, B2, B3, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have hle := hr_le3 c
    omega
  have hf_sum : f0 + f1 + f2 + f3 = L_set.card := by
    have hc : (((B0 ∪ B1) ∪ B2) ∪ B3).card = L_univ.card := congrArg Finset.card hB_union
    rw [Finset.card_union_of_disjoint hdisj012_3, Finset.card_union_of_disjoint hdisj01_2,
        Finset.card_union_of_disjoint hdisj01, Finset.card_univ, Fintype.card_coe] at hc
    exact hc
  let cs : List ↥L_set := B0.toList ++ B1.toList ++ B2.toList ++ B3.toList
  have hcs_nodup : cs.Nodup := by
    have h01 : (B0.toList ++ B1.toList).Nodup :=
      List.nodup_append.mpr ⟨Finset.nodup_toList B0, Finset.nodup_toList B1,
        fun x hx0 y hy1 hxy => by
          subst hxy
          exact Finset.disjoint_left.mp hdisj01 (Finset.mem_toList.mp hx0) (Finset.mem_toList.mp hy1)⟩
    have h012 : (B0.toList ++ B1.toList ++ B2.toList).Nodup :=
      List.nodup_append.mpr ⟨h01, Finset.nodup_toList B2,
        fun x hx01 y hy2 hxy => by
          subst hxy
          rw [List.mem_append, Finset.mem_toList, Finset.mem_toList] at hx01
          exact Finset.disjoint_left.mp hdisj01_2 (Finset.mem_union.mpr hx01) (Finset.mem_toList.mp hy2)⟩
    exact List.nodup_append.mpr ⟨h012, Finset.nodup_toList B3,
      fun x hx012 y hy3 hxy => by
        subst hxy
        rw [List.mem_append, List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList] at hx012
        have hm : x ∈ (B0 ∪ B1) ∪ B2 := by
          rcases hx012 with (h0 | h1) | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2
        exact Finset.disjoint_left.mp hdisj012_3 hm (Finset.mem_toList.mp hy3)⟩
  have hcs_toFinset : cs.toFinset = L_univ := by
    simp only [cs, List.toFinset_append, Finset.toList_toFinset]
    exact hB_union
  let rs : List ℕ :=
    List.replicate f0 0 ++ List.replicate f1 1 ++ List.replicate f2 2 ++ List.replicate f3 3
  have hcs_map : cs.map r_sub = rs := by
    simp only [cs, rs, List.map_append]
    have hm0 : B0.toList.map r_sub = List.replicate f0 0 := by
      rw [list_map_const_eq_replicate r_sub 0 B0.toList
        (fun c hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2), Finset.length_toList]
    have hm1 : B1.toList.map r_sub = List.replicate f1 1 := by
      rw [list_map_const_eq_replicate r_sub 1 B1.toList
        (fun c hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2), Finset.length_toList]
    have hm2 : B2.toList.map r_sub = List.replicate f2 2 := by
      rw [list_map_const_eq_replicate r_sub 2 B2.toList
        (fun c hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2), Finset.length_toList]
    have hm3 : B3.toList.map r_sub = List.replicate f3 3 := by
      rw [list_map_const_eq_replicate r_sub 3 B3.toList
        (fun c hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2), Finset.length_toList]
    rw [hm0, hm1, hm2, hm3]
  let W := seqWaste V_ord.card rs
  have hW_le_part : W ≤ partOrdWaste T_sub V_ord L_univ := by
    have hseq := seq_waste_list T_sub V_ord (by omega) cs ∅ hcs_nodup
      (fun _ _ => Finset.notMem_empty _)
      (fun c₁ _ c₂ _ hne => hno_share_L c₁ c₂ hne)
    have hpart0 : partOrdWaste T_sub V_ord ∅ = 0 := by
      unfold partOrdWaste; simp
    rw [hpart0, Finset.sum_empty, Finset.empty_union, hcs_toFinset] at hseq
    change 0 + seqWasteAux V_ord.card 0 (cs.map r_sub) ≤ partOrdWaste T_sub V_ord L_univ at hseq
    rw [hcs_map] at hseq
    change seqWasteAux V_ord.card 0 rs ≤ partOrdWaste T_sub V_ord L_univ
    omega
  have hpart_le_Ord4 : partOrdWaste T_sub V_ord L_univ ≤
      ∑ A ∈ Ord4, ((Q' A).card - weightedDemand 1 v A) := by
    unfold partOrdWaste
    refine Finset.sum_le_sum fun A hAo => ?_
    rw [hOrd4_demand A hAo]
    have hcard_le : (L_univ.filter fun c => A ∈ (T_sub c).family).card ≤ (Q' A).card := by
      have himg : (L_univ.filter fun c => A ∈ (T_sub c).family).image Subtype.val ⊆ Q' A := by
        intro c hc
        obtain ⟨cSub, hcf, rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [F', cSub.property, ↓reduceDIte]
        exact (Finset.mem_filter.mp hcf).2
      calc
        (L_univ.filter fun c => A ∈ (T_sub c).family).card
          = ((L_univ.filter fun c => A ∈ (T_sub c).family).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Q' A).card := Finset.card_le_card himg
    omega
  have hW_le_Ord4 : W ≤ ∑ A ∈ Ord4, ((Q' A).card - weightedDemand 1 v A) :=
    hW_le_part.trans hpart_le_Ord4
  -- 7. Ordinary coverage inequality & non-ordinary waste bound
  have hsum_Q'_Ord4 : (∑ A ∈ Ord4, (Q' A).card) =
      ∑ c : Fin t, ((F' c).filter fun A => A.val ⊆ V_ord).card := by
    calc
      ∑ A ∈ Ord4, (Q' A).card
        = ∑ A ∈ Ord4, ∑ c : Fin t, if A ∈ F' c then 1 else 0 :=
          Finset.sum_congr rfl fun A _ => Finset.card_filter _ _
      _ = ∑ c : Fin t, ∑ A ∈ Ord4, if A ∈ F' c then 1 else 0 := Finset.sum_comm
      _ = ∑ c : Fin t, ((F' c).filter fun A => A.val ⊆ V_ord).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext A
          simp [Ord4, and_comm]
  have hL_ord_sum : ∑ c ∈ L_set, ((F' c).filter fun A => A.val ⊆ V_ord).card ≤
      f0 * bBound m V_ord.card 0 + f1 * bBound m V_ord.card 1 +
      f2 * bBound m V_ord.card 2 + f3 * bBound m V_ord.card 3 := by
    have hattach : (∑ c ∈ L_set, ((F' c).filter fun A => A.val ⊆ V_ord).card) =
        ∑ c ∈ L_univ, ((T_sub c).family.filter fun A => A.val ⊆ V_ord).card := by
      rw [← Finset.sum_attach L_set]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [F', c.property, ↓reduceDIte]
    have hle_b : ∑ c ∈ L_univ, ((T_sub c).family.filter fun A => A.val ⊆ V_ord).card ≤
        ∑ c ∈ L_univ, bBound m V_ord.card (r_sub c) :=
      Finset.sum_le_sum fun c _ => (T_sub c).ord_card_le V_ord hV10
    have hsum_b : (∑ c ∈ L_univ, bBound m V_ord.card (r_sub c)) =
        f0 * bBound m V_ord.card 0 + f1 * bBound m V_ord.card 1 +
        f2 * bBound m V_ord.card 2 + f3 * bBound m V_ord.card 3 := by
      rw [← hB_union, Finset.sum_union hdisj012_3, Finset.sum_union hdisj01_2,
          Finset.sum_union hdisj01]
      have hs0 : (∑ c ∈ B0, bBound m V_ord.card (r_sub c)) = f0 * bBound m V_ord.card 0 := by
        calc
          ∑ c ∈ B0, bBound m V_ord.card (r_sub c)
            = ∑ _c ∈ B0, bBound m V_ord.card 0 :=
              Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
          _ = f0 * bBound m V_ord.card 0 := by simp [f0]
      have hs1 : (∑ c ∈ B1, bBound m V_ord.card (r_sub c)) = f1 * bBound m V_ord.card 1 := by
        calc
          ∑ c ∈ B1, bBound m V_ord.card (r_sub c)
            = ∑ _c ∈ B1, bBound m V_ord.card 1 :=
              Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
          _ = f1 * bBound m V_ord.card 1 := by simp [f1]
      have hs2 : (∑ c ∈ B2, bBound m V_ord.card (r_sub c)) = f2 * bBound m V_ord.card 2 := by
        calc
          ∑ c ∈ B2, bBound m V_ord.card (r_sub c)
            = ∑ _c ∈ B2, bBound m V_ord.card 2 :=
              Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
          _ = f2 * bBound m V_ord.card 2 := by simp [f2]
      have hs3 : (∑ c ∈ B3, bBound m V_ord.card (r_sub c)) = f3 * bBound m V_ord.card 3 := by
        calc
          ∑ c ∈ B3, bBound m V_ord.card (r_sub c)
            = ∑ _c ∈ B3, bBound m V_ord.card 3 :=
              Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
          _ = f3 * bBound m V_ord.card 3 := by simp [f3]
      rw [hs0, hs1, hs2, hs3]
    rw [hattach]
    exact hle_b.trans_eq hsum_b
  have hS_ord_sum : ∑ c ∈ S_set, ((F' c).filter fun A => A.val ⊆ V_ord).card ≤
      d * K4.Sieve.general V_ord.card := by
    calc
      ∑ c ∈ S_set, ((F' c).filter fun A => A.val ⊆ V_ord).card
        ≤ ∑ _c ∈ S_set, K4.Sieve.general V_ord.card :=
          Finset.sum_le_sum fun c hc => hS_ord_le c hc
      _ = d * K4.Sieve.general V_ord.card := by simp [d]
  have hcov_ineq : V_ord.card.choose 4 + W ≤
      (29 - m) + d * K4.Sieve.general V_ord.card +
      (f0 * bBound m V_ord.card 0 + f1 * bBound m V_ord.card 1 +
       f2 * bBound m V_ord.card 2 + f3 * bBound m V_ord.card 3) := by
    have hpt_ord : Ord4.card + (∑ A ∈ Ord4, ((Q' A).card - weightedDemand 1 v A)) =
        (∑ A ∈ Ord4, (Q' A).card) + (∑ A ∈ Ord4, (weightedDemand 1 v A - (Q' A).card)) := by
      have h1 : Ord4.card = ∑ _A ∈ Ord4, 1 := by simp
      rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hAo => ?_
      rw [hOrd4_demand A hAo]
      omega
    have hshort_ord : (∑ A ∈ Ord4, (weightedDemand 1 v A - (Q' A).card)) ≤ 29 - m := by
      refine le_trans ?_ hshort'
      unfold shortfall
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ Ord4)
    have hsplit_ord := (Finset.sum_add_sum_compl L_set
      (fun c => ((F' c).filter fun A => A.val ⊆ V_ord).card)).symm
    change (∑ c : Fin t, ((F' c).filter fun A => A.val ⊆ V_ord).card) =
      (∑ c ∈ L_set, _) + (∑ c ∈ S_set, _) at hsplit_ord
    rw [hOrd4_card, hsum_Q'_Ord4, hsplit_ord] at hpt_ord
    omega
  have hwaste_split := (Finset.sum_add_sum_compl Ord4
    (fun A => (Q' A).card - weightedDemand 1 v A)).symm
  have hW_bud : W + d * (m - 5) ≤ eBudget m := by omega
  have hnonOrd_waste :
      ∑ A ∈ Ord4ᶜ, ((Q' A).card - weightedDemand 1 v A) ≤
        eBudget m - d * (m - 5) - W := by omega
  -- 8. Run kernel frequency screen checkFreqs_all_ok
  let isSingle : Bool := decide (Supp.card = 1)
  have hv_eq_if : V_ord.card = (if isSingle then m - 1 else m - 2) := by
    dsimp only [isSingle]
    rcases hSupp_cases with h1 | h2
    · simp [h1, hV_ord_card]
    · simp [h2, hV_ord_card]
  have hf_lt11 : f0 < 11 ∧ f1 < 11 ∧ f2 < 11 := by omega
  have hd_f012_le : d + f0 + f1 + f2 ≤ m - 5 := by omega
  have hf3_eq : f3 = (m - 5) - (d + f0 + f1 + f2) := by omega
  have hchk : checkFreqs ⟨m - 12, by omega⟩ isSingle ⟨d, by omega⟩
      ⟨f0, hf_lt11.1⟩ ⟨f1, hf_lt11.2.1⟩ ⟨f2, hf_lt11.2.2⟩ = true :=
    checkFreqs_all_ok ⟨m - 12, by omega⟩ isSingle ⟨d, by omega⟩
      ⟨f0, hf_lt11.1⟩ ⟨f1, hf_lt11.2.1⟩ ⟨f2, hf_lt11.2.2⟩
  unfold checkFreqs at hchk
  dsimp only at hchk
  have hm_add : m - 12 + 12 = m := by omega
  rw [hm_add, ← hv_eq_if, ← hf3_eq] at hchk
  have hcond1 : d + f0 + f1 + f2 ≤ m - 5 := hd_f012_le
  have hcond2 : W + d * (m - 5) ≤ eBudget m ∧
      V_ord.card.choose 4 + W ≤ (29 - m) + d * K4.Sieve.general V_ord.card +
        (f0 * bBound m V_ord.card 0 + f1 * bBound m V_ord.card 1 +
         f2 * bBound m V_ord.card 2 + f3 * bBound m V_ord.card 3) := ⟨hW_bud, hcov_ineq⟩
  have hhis : isSingle = false ∧ m ≤ 14 ∧ 14 ≤ 3 * f0 + 2 * f1 + f2 ∧
      eBudget m - d * (m - 5) - W ≤ 5 := by
    split_ifs at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  rcases hhis with ⟨hisSingle_false, hm14, hN_ge, hJ_le5⟩
  -- 9. Extract x ≠ y, v x = 1, v y = 1, V_ord = {x, y}ᶜ, and build DoubleSurvivor
  have hSupp2 : Supp.card = 2 := by
    have hnot1 : Supp.card ≠ 1 := by
      intro h1
      have : isSingle = true := decide_eq_true h1
      rw [hisSingle_false] at this
      exact Bool.false_ne_true this
    omega
  obtain ⟨x, y, hxy, hSupp_xy⟩ := Finset.card_eq_two.mp hSupp2
  have hx_Supp : x ∈ Supp := by rw [hSupp_xy]; simp
  have hy_Supp : y ∈ Supp := by rw [hSupp_xy]; simp
  have hvx_pos : 0 < v x := (Finset.mem_filter.mp hx_Supp).2
  have hvy_pos : 0 < v y := (Finset.mem_filter.mp hy_Supp).2
  have hvxy_sum : v x + v y = 2 := by
    rw [← hSupp_sum, hSupp_xy, Finset.sum_pair hxy]
  have hvx1 : v x = 1 := by omega
  have hvy1 : v y = 1 := by omega
  have hV_ord_xy : V_ord = ({x, y} : Finset (Fin m))ᶜ := by
    change Suppᶜ = _
    rw [hSupp_xy]
  let q_L := L_set.card
  let eL : ↥L_set ≃ Fin q_L := Finset.equivFin L_set
  let T_fin : Fin q_L → EdgeTemplate m := fun i => T_sub (eL.symm i)
  have hN_sum : (∑ i : Fin q_L,
      ((Finset.univ : Finset (Fin 3)).filter fun k =>
        ¬ ((T_fin i).edges k ⊆ ({x, y} : Finset (Fin m))ᶜ)).card) =
      3 * f0 + 2 * f1 + f2 := by
    rw [← hV_ord_xy]
    have heq_equiv : (∑ i : Fin q_L,
        ((Finset.univ : Finset (Fin 3)).filter fun k => ¬ ((T_fin i).edges k ⊆ V_ord)).card) =
        ∑ c ∈ L_univ, (3 - r_sub c) := by
      change (∑ i : Fin q_L,
        ((Finset.univ : Finset (Fin 3)).filter fun k => ¬ ((T_sub (eL.symm i)).edges k ⊆ V_ord)).card) = _
      rw [Equiv.sum_comp eL.symm (fun c =>
        ((Finset.univ : Finset (Fin 3)).filter fun k => ¬ ((T_sub c).edges k ⊆ V_ord)).card)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3))) (fun k => (T_sub c).edges k ⊆ V_ord)
      change r_sub c + ((Finset.univ : Finset (Fin 3)).filter fun k => ¬ ((T_sub c).edges k ⊆ V_ord)).card =
        (Finset.univ : Finset (Fin 3)).card at hp
      have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    rw [heq_equiv, ← hB_union, Finset.sum_union hdisj012_3, Finset.sum_union hdisj01_2,
        Finset.sum_union hdisj01]
    have g0 : (∑ c ∈ B0, (3 - r_sub c)) = 3 * f0 := by
      calc
        ∑ c ∈ B0, (3 - r_sub c) = ∑ _c ∈ B0, 3 :=
          Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
        _ = 3 * f0 := by simp [f0, Nat.mul_comm]
    have g1 : (∑ c ∈ B1, (3 - r_sub c)) = 2 * f1 := by
      calc
        ∑ c ∈ B1, (3 - r_sub c) = ∑ _c ∈ B1, 2 :=
          Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
        _ = 2 * f1 := by simp [f1, Nat.mul_comm]
    have g2 : (∑ c ∈ B2, (3 - r_sub c)) = f2 := by
      calc
        ∑ c ∈ B2, (3 - r_sub c) = ∑ _c ∈ B2, 1 :=
          Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
        _ = f2 := by simp [f2]
    have g3 : (∑ c ∈ B3, (3 - r_sub c)) = 0 := by
      calc
        ∑ c ∈ B3, (3 - r_sub c) = ∑ _c ∈ B3, 0 :=
          Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
        _ = 0 := by simp
    rw [g0, g1, g2, g3, Nat.add_zero]
  have hTfin_le_Q' : ∀ A : Vertex m,
      ((Finset.univ : Finset (Fin q_L)).filter fun i => A ∈ (T_fin i).family).card ≤ (Q' A).card := by
    intro A
    let φ : Fin q_L ↪ Fin t :=
      ⟨fun i => (eL.symm i).val, fun i₁ i₂ h => eL.symm.injective (Subtype.ext h)⟩
    have hsub : ((Finset.univ : Finset (Fin q_L)).filter fun i => A ∈ (T_fin i).family).map φ ⊆ Q' A := by
      intro c hc
      obtain ⟨i, hif, rfl⟩ := Finset.mem_map.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change A ∈ F' (eL.symm i).val
      simp only [F', (eL.symm i).property, ↓reduceDIte]
      exact (Finset.mem_filter.mp hif).2
    calc
      ((Finset.univ : Finset (Fin q_L)).filter fun i => A ∈ (T_fin i).family).card
        = (((Finset.univ : Finset (Fin q_L)).filter fun i => A ∈ (T_fin i).family).map φ).card :=
          (Finset.card_map φ).symm
      _ ≤ (Q' A).card := Finset.card_le_card hsub
  have hlayer_demand : ∀ A : Vertex m,
      (x ∈ A.val ∧ y ∉ A.val → weightedDemand 1 v A = 2) ∧
      (y ∈ A.val ∧ x ∉ A.val → weightedDemand 1 v A = 2) ∧
      (x ∈ A.val ∧ y ∈ A.val → weightedDemand 1 v A = 3) := by
    intro A
    have hv_other : ∀ z : Fin m, z ≠ x → z ≠ y → v z = 0 := by
      intro z hzx hzy
      apply hv_zero_on_V z
      rw [hV_ord_xy]
      simp [hzx, hzy]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hxA, hyA⟩
      change 1 + ∑ z ∈ A.val, v z = 2
      rw [← Finset.insert_erase hxA, Finset.sum_insert (Finset.notMem_erase x A.val), hvx1]
      have h0 : ∑ z ∈ A.val.erase x, v z = 0 :=
        Finset.sum_eq_zero fun z hz => hv_other z (Finset.mem_erase.mp hz).1
          (fun e => hyA (e ▸ Finset.mem_of_mem_erase hz))
      rw [h0]
      rfl
    · rintro ⟨hyA, hxA⟩
      change 1 + ∑ z ∈ A.val, v z = 2
      rw [← Finset.insert_erase hyA, Finset.sum_insert (Finset.notMem_erase y A.val), hvy1]
      have h0 : ∑ z ∈ A.val.erase y, v z = 0 :=
        Finset.sum_eq_zero fun z hz => hv_other z
          (fun e => hxA (e ▸ Finset.mem_of_mem_erase hz)) (Finset.mem_erase.mp hz).1
      rw [h0]
      rfl
    · rintro ⟨hxA, hyA⟩
      change 1 + ∑ z ∈ A.val, v z = 3
      have hy_er : y ∈ A.val.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyA⟩
      rw [← Finset.insert_erase hxA, Finset.sum_insert (Finset.notMem_erase x A.val), hvx1,
          ← Finset.insert_erase hy_er, Finset.sum_insert (Finset.notMem_erase y (A.val.erase x)), hvy1]
      have h0 : ∑ z ∈ (A.val.erase x).erase y, v z = 0 :=
        Finset.sum_eq_zero fun z hz => by
          obtain ⟨hzy, hz_erx⟩ := Finset.mem_erase.mp hz
          exact hv_other z (Finset.mem_erase.mp hz_erx).1 hzy
      rw [h0]
      rfl
  have hlayer_bound : ∀ (P : Vertex m → Prop) [DecidablePred P] (dem : ℕ),
      (∀ A : Vertex m, P A → A ∈ Ord4ᶜ ∧ weightedDemand 1 v A = dem) →
      ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter P,
        (((Finset.univ : Finset (Fin q_L)).filter fun i => A ∈ (T_fin i).family).card - dem) ≤ 5 := by
    intro P _ dem hP
    have hsub : (Finset.univ : Finset (Vertex m)).filter P ⊆ Ord4ᶜ :=
      fun A hA => (hP A (Finset.mem_filter.mp hA).2).1
    calc
      ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter P,
          (((Finset.univ : Finset (Fin q_L)).filter fun i => A ∈ (T_fin i).family).card - dem)
        ≤ ∑ A ∈ (Finset.univ : Finset (Vertex m)).filter P,
            ((Q' A).card - weightedDemand 1 v A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          rw [(hP A (Finset.mem_filter.mp hA).2).2]
          exact Nat.sub_le_sub_right (hTfin_le_Q' A) dem
      _ ≤ ∑ A ∈ Ord4ᶜ, ((Q' A).card - weightedDemand 1 v A) :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ eBudget m - d * (m - 5) - W := hnonOrd_waste
      _ ≤ 5 := hJ_le5
  have hnot_Ord4_of_x : ∀ A : Vertex m, x ∈ A.val → A ∈ Ord4ᶜ := by
    intro A hxA
    refine Finset.mem_compl.mpr fun hAo => ?_
    have hAV : A.val ⊆ ({x, y} : Finset (Fin m))ᶜ := hV_ord_xy ▸ (Finset.mem_filter.mp hAo).2
    exact (Finset.mem_compl.mp (hAV hxA)) (by simp)
  have hnot_Ord4_of_y : ∀ A : Vertex m, y ∈ A.val → A ∈ Ord4ᶜ := by
    intro A hyA
    refine Finset.mem_compl.mpr fun hAo => ?_
    have hAV : A.val ⊆ ({x, y} : Finset (Fin m))ᶜ := hV_ord_xy ▸ (Finset.mem_filter.mp hAo).2
    exact (Finset.mem_compl.mp (hAV hyA)) (by simp)
  exact ⟨{
    m := m
    hm12 := hm12
    hm14 := hm14
    q := q_L
    hq_le := by omega
    x := x
    y := y
    hxy := hxy
    T := T_fin
    hN := by rw [hN_sum]; exact hN_ge
    waste_x := hlayer_bound (fun A => x ∈ A.val ∧ y ∉ A.val) 2
      (fun A h => ⟨hnot_Ord4_of_x A h.1, (hlayer_demand A).1 h⟩)
    waste_y := hlayer_bound (fun A => y ∈ A.val ∧ x ∉ A.val) 2
      (fun A h => ⟨hnot_Ord4_of_y A h.1, (hlayer_demand A).2.1 h⟩)
    waste_xy := hlayer_bound (fun A => x ∈ A.val ∧ y ∈ A.val) 3
      (fun A h => ⟨hnot_Ord4_of_x A h.1, (hlayer_demand A).2.2 h⟩)
  }⟩

end K4.Double

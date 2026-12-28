import K4.Weighted.Single
import K4.Weighted.Peel
import K4.Single.ShortPathBoards

/-!
# Short-Path Circular Embeddings and Centered Off-Center Transversals

The circular obstruction uses the following embedding and transversal properties.
1. Embedding any duplicate-free vertex list `L : List (Fin n)` as consecutive positions
   `0, 1, ..., L.length - 1` of a circular ordering `σ : Equiv.Perm (Fin n)`.
2. Universal 6-point canonical lifting from `Fin 14` (`ShortPathBoards.lean`) to arbitrary `Fin n`
   for the three short-path templates avoiding any two 4-element markers `M₁, M₂ : Vertex n`.
3. Extraction of `G_c`-stable members under `Private w P`, and pairwise disjointness (`1 ≤ b_c ≤ 3`)
   of off-center 3-transversals when `G_c` has a common point `x ∈ V`.
-/

namespace K4.Single

open K4.Stahl K4.Sieve

/-! ## 1. From `Nodup` Lists to Circular Orderings `Equiv.Perm (Fin n)` -/

/-- Any duplicate-free list `L : List (Fin n)` extends to a permutation `σ : Equiv.Perm (Fin n)`
assigning `L[k]` to circular position `k` (`(σ L[k]).val = k`) for all `k < L.length`. -/
theorem perm_of_nodup_list {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k < L.length), (σ (L[k])).val = k := by
  classical
  let Rest := ((Finset.univ : Finset (Fin n)) \ L.toFinset).toList
  let Full := L ++ Rest
  have hnd_rest : Rest.Nodup := Finset.nodup_toList _
  have hdisj : ∀ a ∈ L, ∀ b ∈ Rest, a ≠ b := by
    intro a ha b hb heq
    have hm := Finset.mem_toList.mp (heq ▸ hb)
    exact (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr ha)
  have hnd_full : Full.Nodup := List.nodup_append.mpr ⟨hnd, hnd_rest, hdisj⟩
  have hL_card : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hlen : Full.length = n := by
    unfold Full Rest
    rw [List.length_append, Finset.length_toList,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hL_card]
    have hle : L.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_fin, hL_card] at hle
    omega
  let f : Fin n → Fin n := fun i => Full[i.val]'(by rw [hlen]; exact i.isLt)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have heq := (List.Nodup.getElem_inj_iff hnd_full).mp hij
    exact Fin.ext heq
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨e.symm, ?_⟩
  intro k hk
  have hkn : k < n := by
    have hle : L.length ≤ Full.length := List.length_append.symm ▸ Nat.le_add_right _ _
    omega
  have he_apply : e ⟨k, hkn⟩ = L[k] := by
    change Full[k]'(by rw [hlen]; exact hkn) = L[k]
    exact List.getElem_append_left hk
  have hsymm : e.symm (L[k]) = ⟨k, hkn⟩ := by
    rw [← he_apply, Equiv.symm_apply_apply]
  rw [hsymm]

theorem listHasAdj_map {α β : Type*} (f : α → β) {L : List α} {u v : α}
    (h : ListHasAdj L u v) : ListHasAdj (L.map f) (f u) (f v) := by
  obtain ⟨k, hk, hcase⟩ := h
  refine ⟨k, by rw [List.length_map]; exact hk, ?_⟩
  simp only [List.getElem_map]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg f h1, congrArg f h2⟩
  · exact Or.inr ⟨congrArg f h1, congrArg f h2⟩

theorem not_stable_of_listHasAdj {n : ℕ} {L : List (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ (k : ℕ) (hk : k < L.length), (σ (L[k])).val = k)
    {u v : Fin n} (hadj : ListHasAdj L u v)
    {A : Vertex n} (hu : u ∈ A.val) (hv : v ∈ A.val) :
    ¬ Stable σ A := by
  intro hst
  obtain ⟨k, hk, hcase⟩ := hadj
  have hk0 : k < L.length := Nat.lt_of_succ_lt hk
  have h0 := hσ k hk0
  have h1 := hσ (k + 1) hk
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hst _ hu _ hv).1 (by omega)
  · exact (hst _ hv _ hu).1 (by omega)

/-! ## 2. Universal 6-Point Lifting from `Fin 14` to Arbitrary `Fin n` -/

private def encodePred6 (f : Fin 6 → Bool) : Fin 64 :=
  ⟨(if f 0 then 1 else 0) +
   (if f 1 then 2 else 0) +
   (if f 2 then 4 else 0) +
   (if f 3 then 8 else 0) +
   (if f 4 then 16 else 0) +
   (if f 5 then 32 else 0), by
     cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> decide⟩

private theorem maskBit_encodePred6 (f : Fin 6 → Bool) (i : Fin 6) :
    maskBit (encodePred6 f) i = f i := by
  have htab : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (k : Fin 6),
      maskBit (encodePred6 (fun j =>
        match j.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5)) k =
      (match k.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5) := by
    decide +kernel
  have hfeq : (fun j : Fin 6 =>
      match j.val with
      | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | _ => f 5) = f := by
    funext j
    rcases j with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  have h := htab (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i
  rw [hfeq] at h
  rcases i with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · omega

private theorem maskPop_eq_card_filter (m : Fin 64) :
    maskPop m = ((Finset.univ : Finset (Fin 6)).filter fun i => maskBit m i = true).card := by
  revert m
  decide +kernel

/-- Core lifting theorem: given 6 distinct vertices `v₀..v₅ : Fin n`, two 4-sets `M₁, M₂ : Vertex n`,
and an option list `opts` of base edge sets on `Fin 6` (viewed inside `Fin 14`) verified by
`checkCanonPair opts`, there exists a circular ordering `σ : Equiv.Perm (Fin n)` making `M₁, M₂`
unstable and realizing every base edge of one of the options `be ∈ opts` as adjacent in `σ`. -/
private theorem lift_canon_six {n : ℕ} (v : Fin 6 → Fin n) (hv_inj : Function.Injective v)
    (M₁ M₂ : Vertex n) (opts : List (List (Fin 14 × Fin 14)))
    (hok : ∀ m₁ m₂ j, checkCanonPair opts m₁ m₂ j = true) :
    ∃ (σ : Equiv.Perm (Fin n)) (be : List (Fin 14 × Fin 14)),
      be ∈ opts ∧ ¬ Stable σ M₁ ∧ ¬ Stable σ M₂ ∧
      ∀ e ∈ be, ∀ (h1 : e.1.val < 6) (h2 : e.2.val < 6),
        ∀ A : Vertex n, Stable σ A →
          ¬ (v ⟨e.1.val, h1⟩ ∈ A.val ∧ v ⟨e.2.val, h2⟩ ∈ A.val) := by
  classical
  let Pset : Finset (Fin n) := Finset.univ.image v
  let f₁ : Fin 6 → Bool := fun i => decide (v i ∈ M₁.val)
  let f₂ : Fin 6 → Bool := fun i => decide (v i ∈ M₂.val)
  let m₁ := encodePred6 f₁
  let m₂ := encodePred6 f₂
  have hm₁_bit : ∀ i : Fin 6, (maskBit m₁ i = true) ↔ v i ∈ M₁.val := by
    intro i; rw [maskBit_encodePred6]; simp [f₁]
  have hm₂_bit : ∀ i : Fin 6, (maskBit m₂ i = true) ↔ v i ∈ M₂.val := by
    intro i; rw [maskBit_encodePred6]; simp [f₂]
  have hk₁_eq : maskPop m₁ = (M₁.val ∩ Pset).card := by
    rw [maskPop_eq_card_filter]
    have hmap : (((Finset.univ : Finset (Fin 6)).filter fun i => maskBit m₁ i = true).image v) =
        M₁.val ∩ Pset := by
      ext y
      simp only [Pset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, hm₁_bit]
      constructor
      · rintro ⟨i, hiM, rfl⟩; exact ⟨hiM, i, rfl⟩
      · rintro ⟨hyM, i, rfl⟩; exact ⟨i, hyM, rfl⟩
    rw [← hmap, Finset.card_image_of_injective _ hv_inj]
  have hk₂_eq : maskPop m₂ = (M₂.val ∩ Pset).card := by
    rw [maskPop_eq_card_filter]
    have hmap : (((Finset.univ : Finset (Fin 6)).filter fun i => maskBit m₂ i = true).image v) =
        M₂.val ∩ Pset := by
      ext y
      simp only [Pset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, hm₂_bit]
      constructor
      · rintro ⟨i, hiM, rfl⟩; exact ⟨hiM, i, rfl⟩
      · rintro ⟨hyM, i, rfl⟩; exact ⟨i, hyM, rfl⟩
    rw [← hmap, Finset.card_image_of_injective _ hv_inj]
  have hk₁_le4 : maskPop m₁ ≤ 4 := by
    rw [hk₁_eq]; exact (Finset.card_le_card Finset.inter_subset_left).trans M₁.property.le
  have hk₂_le4 : maskPop m₂ ≤ 4 := by
    rw [hk₂_eq]; exact (Finset.card_le_card Finset.inter_subset_left).trans M₂.property.le
  set E₁ := M₁.val \ Pset
  set E₂ := M₂.val \ Pset
  let E_both := (E₁ ∩ E₂).toList
  let E_only1 := (E₁ \ E₂).toList
  let E_only2 := (E₂ \ E₁).toList
  set r₁ := 4 - maskPop m₁
  set r₂ := 4 - maskPop m₂
  have hE₁_card : E₁.card = r₁ := by
    have he := Finset.card_sdiff_add_card_inter M₁.val Pset
    rw [M₁.property, ← hk₁_eq] at he
    change E₁.card + maskPop m₁ = 4 at he
    omega
  have hE₂_card : E₂.card = r₂ := by
    have he := Finset.card_sdiff_add_card_inter M₂.val Pset
    rw [M₂.property, ← hk₂_eq] at he
    change E₂.card + maskPop m₂ = 4 at he
    omega
  set j_nat := (E₁ ∩ E₂).card
  have hj_le_r₁ : j_nat ≤ r₁ := by
    rw [← hE₁_card]; exact Finset.card_le_card Finset.inter_subset_left
  have hj_le_r₂ : j_nat ≤ r₂ := by
    rw [← hE₂_card]; exact Finset.card_le_card Finset.inter_subset_right
  have hj_lt5 : j_nat < 5 := by omega
  have hsum_le8 : r₁ + r₂ - j_nat ≤ 8 := by omega
  have hlen_both : E_both.length = j_nat := Finset.length_toList _
  have hlen_only1 : E_only1.length = r₁ - j_nat := by
    rw [Finset.length_toList]
    have he := Finset.card_sdiff_add_card_inter E₁ E₂
    omega
  have hlen_only2 : E_only2.length = r₂ - j_nat := by
    rw [Finset.length_toList]
    have he := Finset.card_sdiff_add_card_inter E₂ E₁
    rw [Finset.inter_comm] at he
    omega
  let BaseList : List (Fin n) := [v 0, v 1, v 2, v 3, v 4, v 5]
  let AllVerts : List (Fin n) := BaseList ++ E_both ++ E_only1 ++ E_only2
  have hBase_len : BaseList.length = 6 := rfl
  have hBase_get : ∀ (k : ℕ) (hk : k < 6), BaseList[k]'(by rw [hBase_len]; exact hk) = v ⟨k, hk⟩ := by
    intro k hk
    rcases k with _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  have hBase_mem : ∀ x, x ∈ BaseList ↔ x ∈ Pset := by
    intro x
    simp only [BaseList, Pset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · rintro ⟨⟨_ | _ | _ | _ | _ | _ | k, hk⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · omega
  have hBase_nd : BaseList.Nodup := by
    have heq' : BaseList = [0, 1, 2, 3, 4, 5].map v := rfl
    rw [heq']
    exact List.Nodup.map hv_inj (by decide)
  have hAll_nd : AllVerts.Nodup := by
    have hnd1 : E_both.Nodup := Finset.nodup_toList _
    have hnd2 : E_only1.Nodup := Finset.nodup_toList _
    have hnd3 : E_only2.Nodup := Finset.nodup_toList _
    have hd01 : ∀ a ∈ BaseList, ∀ b ∈ E_both, a ≠ b := fun a ha b hb eq =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp (eq ▸ hb))).1).2 ((hBase_mem a).mp ha)
    have hnd_01 : (BaseList ++ E_both).Nodup := List.nodup_append.mpr ⟨hBase_nd, hnd1, hd01⟩
    have hd_01_2 : ∀ a ∈ BaseList ++ E_both, ∀ b ∈ E_only1, a ≠ b := by
      intro a ha b hb eq
      subst eq
      obtain ⟨hxE1, hxnotE2⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)
      rcases List.mem_append.mp ha with hB | hBoth
      · exact (Finset.mem_sdiff.mp hxE1).2 ((hBase_mem a).mp hB)
      · exact hxnotE2 (Finset.mem_inter.mp (Finset.mem_toList.mp hBoth)).2
    have hnd_012 : (BaseList ++ E_both ++ E_only1).Nodup :=
      List.nodup_append.mpr ⟨hnd_01, hnd2, hd_01_2⟩
    have hd_012_3 : ∀ a ∈ BaseList ++ E_both ++ E_only1, ∀ b ∈ E_only2, a ≠ b := by
      intro a ha b hb eq
      subst eq
      obtain ⟨hxE2, hxnotE1⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)
      rcases List.mem_append.mp ha with h01 | hO1
      · rcases List.mem_append.mp h01 with hB | hBoth
        · exact (Finset.mem_sdiff.mp hxE2).2 ((hBase_mem a).mp hB)
        · exact hxnotE1 (Finset.mem_inter.mp (Finset.mem_toList.mp hBoth)).1
      · exact hxnotE1 (Finset.mem_sdiff.mp (Finset.mem_toList.mp hO1)).1
    exact List.nodup_append.mpr ⟨hnd_012, hnd3, hd_012_3⟩
  have hAll_len : AllVerts.length = 6 + r₁ + (r₂ - j_nat) := by
    simp only [AllVerts, List.length_append, hBase_len, hlen_both, hlen_only1, hlen_only2]
    omega
  -- Instantiate canonical verification
  have hchk := hok m₁ m₂ ⟨j_nat, hj_lt5⟩
  unfold checkCanonPair at hchk
  have hcond1 : (decide (maskPop m₁ ≤ 4) && decide (maskPop m₂ ≤ 4)) = true := by
    simp [hk₁_le4, hk₂_le4]
  simp only [hcond1, ↓reduceIte] at hchk
  have hcond2 : (decide (j_nat ≤ 4 - maskPop m₁) && decide (j_nat ≤ 4 - maskPop m₂) &&
      decide ((4 - maskPop m₁) + (4 - maskPop m₂) - j_nat ≤ 8)) = true := by
    change (decide (j_nat ≤ r₁) && decide (j_nat ≤ r₂) && decide (r₁ + r₂ - j_nat ≤ 8)) = true
    simp [hj_le_r₁, hj_le_r₂, hsum_le8]
  simp only [hcond2, ↓reduceIte, List.any_eq_true] at hchk
  obtain ⟨be, hbe_mem, hvalid⟩ := hchk
  change checkValidPred be (canonPredA m₁ r₁) (canonPredB m₂ r₁ r₂ j_nat)
    (solveFin14Pred be (canonPredA m₁ r₁) (canonPredB m₂ r₁ r₂ j_nat)) = true at hvalid
  set A := canonPredA m₁ r₁
  set B := canonPredB m₂ r₁ r₂ j_nat
  set L14 := solveFin14Pred be A B
  unfold checkValidPred at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨hnd_bool, hdom⟩, hbe_adj⟩, hhitA⟩, hhitB⟩ := hvalid
  have hL14_nd : L14.Nodup := nodupBool_sound hnd_bool
  have hdom_lt : ∀ x ∈ L14, x.val < AllVerts.length := by
    intro x hx
    rw [hAll_len]
    rcases hdom x hx with (hlt6 | hAx) | hBx
    · omega
    · unfold A canonPredA at hAx
      split_ifs at hAx with hlt6
      · omega
      · simp only [decide_eq_true_eq] at hAx; omega
    · unfold B canonPredB at hBx
      split_ifs at hBx with hlt6
      · omega
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hBx; omega
  let dummy : Fin n := v 0
  let ψ : Fin 14 → Fin n := fun x =>
    if h : x.val < AllVerts.length then AllVerts[x.val]'h else dummy
  have hψ_lt6 : ∀ (x : Fin 14) (h6 : x.val < 6), ψ x = v ⟨x.val, h6⟩ := by
    intro x h6
    have hlt : x.val < AllVerts.length := by rw [hAll_len]; omega
    simp only [ψ, hlt, ↓reduceDIte]
    have h1 : AllVerts[x.val]'hlt = (BaseList ++ E_both ++ E_only1)[x.val]'(by
        simp only [List.length_append, hBase_len]; omega) :=
      List.getElem_append_left _
    have h2 : (BaseList ++ E_both ++ E_only1)[x.val]'(by
        simp only [List.length_append, hBase_len]; omega) =
        (BaseList ++ E_both)[x.val]'(by simp only [List.length_append, hBase_len]; omega) :=
      List.getElem_append_left _
    have h3 : (BaseList ++ E_both)[x.val]'(by simp only [List.length_append, hBase_len]; omega) =
        BaseList[x.val]'(by rw [hBase_len]; exact h6) :=
      List.getElem_append_left _
    rw [h1, h2, h3, hBase_get x.val h6]
  have hψ_A_mem : ∀ x : Fin 14, A x = true → ψ x ∈ M₁.val := by
    intro x hAx
    unfold A canonPredA at hAx
    split_ifs at hAx with h6
    · rw [hψ_lt6 x h6]
      exact (hm₁_bit ⟨x.val, h6⟩).mp hAx
    · simp only [decide_eq_true_eq] at hAx
      have hlt : x.val < AllVerts.length := by rw [hAll_len]; omega
      simp only [ψ, hlt, ↓reduceDIte]
      have hlt_012 : x.val < (BaseList ++ E_both ++ E_only1).length := by
        simp only [List.length_append, hBase_len, hlen_both, hlen_only1]; omega
      rw [List.getElem_append_left hlt_012]
      have hmem_012 : (BaseList ++ E_both ++ E_only1)[x.val]'hlt_012 ∈ E_both ++ E_only1 := by
        by_cases hlt_01 : x.val < (BaseList ++ E_both).length
        · rw [List.getElem_append_left hlt_01,
              List.getElem_append_right (by rw [hBase_len]; omega)]
          exact List.mem_append_left _ (List.getElem_mem _)
        · rw [List.getElem_append_right (by omega)]
          exact List.mem_append_right _ (List.getElem_mem _)
      rcases List.mem_append.mp hmem_012 with hm_both | hm_o1
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hm_both)).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hm_o1)).1).1
  have hψ_B_mem : ∀ x : Fin 14, B x = true → ψ x ∈ M₂.val := by
    intro x hBx
    unfold B canonPredB at hBx
    split_ifs at hBx with h6
    · rw [hψ_lt6 x h6]
      exact (hm₂_bit ⟨x.val, h6⟩).mp hBx
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hBx
      have hlt : x.val < AllVerts.length := by rw [hAll_len]; omega
      simp only [ψ, hlt, ↓reduceDIte]
      rcases hBx with hboth | ⟨hge_r1, hlt_end⟩
      · have hlt_012 : x.val < (BaseList ++ E_both ++ E_only1).length := by
          simp only [List.length_append, hBase_len, hlen_both, hlen_only1]; omega
        have hlt_01 : x.val < (BaseList ++ E_both).length := by
          simp only [List.length_append, hBase_len, hlen_both]; omega
        rw [List.getElem_append_left hlt_012, List.getElem_append_left hlt_01,
            List.getElem_append_right (by rw [hBase_len]; omega)]
        have hm_both : E_both[x.val - BaseList.length]'(by rw [hBase_len, hlen_both]; omega) ∈ E_both :=
          List.getElem_mem _
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hm_both)).2).1
      · have hge_012 : (BaseList ++ E_both ++ E_only1).length ≤ x.val := by
          simp only [List.length_append, hBase_len, hlen_both, hlen_only1]; omega
        rw [List.getElem_append_right hge_012]
        have hm_o2 : E_only2[x.val - (BaseList ++ E_both ++ E_only1).length]'(by
            simp only [List.length_append, hBase_len, hlen_both, hlen_only1, hlen_only2]; omega) ∈ E_only2 :=
          List.getElem_mem _
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hm_o2)).1).1
  let Ln : List (Fin n) := L14.map ψ
  have hLn_nd : Ln.Nodup := by
    refine List.Nodup.map_on ?_ hL14_nd
    intro x hx y hy heq
    have hxlt := hdom_lt x hx
    have hylt := hdom_lt y hy
    simp only [ψ, hxlt, hylt, ↓reduceDIte] at heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hAll_nd).mp heq)
  obtain ⟨σ, hσ⟩ := perm_of_nodup_list Ln hLn_nd
  refine ⟨σ, be, hbe_mem, ?_, ?_, ?_⟩
  · obtain ⟨u, v', huA, hvA, hadj⟩ := listHitsPredBool_sound hhitA
    exact not_stable_of_listHasAdj hσ (listHasAdj_map ψ hadj)
      (hψ_A_mem u huA) (hψ_A_mem v' hvA)
  · obtain ⟨u, v', huB, hvB, hadj⟩ := listHitsPredBool_sound hhitB
    exact not_stable_of_listHasAdj hσ (listHasAdj_map ψ hadj)
      (hψ_B_mem u huB) (hψ_B_mem v' hvB)
  · intro e he h1 h2 A_vert hAst ⟨h_in1, h_in2⟩
    have hadj14 : ListHasAdj L14 e.1 e.2 := listHasAdjBool_sound (hbe_adj e he)
    have hadj_n : ListHasAdj Ln (ψ e.1) (ψ e.2) := listHasAdj_map ψ hadj14
    rw [hψ_lt6 e.1 h1, hψ_lt6 e.2 h2] at hadj_n
    exact not_stable_of_listHasAdj hσ hadj_n h_in1 h_in2 hAst

/-! ## 3. Exported Short-Path Embedding Theorems -/

private theorem vec6_injective_of_nodup {n : ℕ} {v₀ v₁ v₂ v₃ v₄ v₅ : Fin n}
    (hnd : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup) :
    Function.Injective (fun i : Fin 6 =>
      match i.val with
      | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | _ => v₅) := by
  intro i j heq
  dsimp only at heq
  have hget : ∀ k : Fin 6, ([v₀, v₁, v₂, v₃, v₄, v₅][k.val]'(by simp)) =
      (match k.val with
       | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | _ => v₅) := by
    rintro ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> try rfl
    omega
  rw [← hget i, ← hget j] at heq
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

/-- **Template 1 (5-point path)**: for `6 ≤ n`, any 5 distinct points `v₀..v₄` and any two markers
`M₁, M₂ : Vertex n`, there is a circular ordering `σ` making `M₁, M₂` unstable and every pair
`(v₀,v₁), (v₁,v₂), (v₂,v₃), (v₃,v₄)` adjacent in `σ`. -/
theorem short_path_five {n : ℕ} (hn6 : 6 ≤ n) (v₀ v₁ v₂ v₃ v₄ : Fin n)
    (hnd : [v₀, v₁, v₂, v₃, v₄].Nodup) (M₁ M₂ : Vertex n) :
    ∃ σ : Equiv.Perm (Fin n), ¬ Stable σ M₁ ∧ ¬ Stable σ M₂ ∧
      ∀ A : Vertex n, Stable σ A →
        ¬ (v₀ ∈ A.val ∧ v₁ ∈ A.val) ∧ ¬ (v₁ ∈ A.val ∧ v₂ ∈ A.val) ∧
        ¬ (v₂ ∈ A.val ∧ v₃ ∈ A.val) ∧ ¬ (v₃ ∈ A.val ∧ v₄ ∈ A.val) := by
  classical
  let S5 := [v₀, v₁, v₂, v₃, v₄].toFinset
  have hS5 : S5.card < (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin]
    change 5 < n; omega
  obtain ⟨v₅, _, hv₅_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS5
  have hnd6 : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup := by
    have happ : [v₀, v₁, v₂, v₃, v₄, v₅] = [v₀, v₁, v₂, v₃, v₄] ++ [v₅] := rfl
    rw [happ]
    refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton v₅, fun a ha b hb eq => ?_⟩
    rw [eq, List.mem_singleton.mp hb] at ha
    exact hv₅_not (List.mem_toFinset.mpr ha)
  let vf : Fin 6 → Fin n := fun i =>
    match i.val with
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | _ => v₅
  obtain ⟨σ, be, hbe, hM1, hM2, hadj⟩ := lift_canon_six vf (vec6_injective_of_nodup hnd6)
    M₁ M₂ [edgesT1] canon_T1_ok
  rw [List.mem_singleton] at hbe
  subst hbe
  refine ⟨σ, hM1, hM2, fun A hAst => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hadj (0, 1) (by simp [edgesT1]) (by decide) (by decide) A hAst
  · exact hadj (1, 2) (by simp [edgesT1]) (by decide) (by decide) A hAst
  · exact hadj (2, 3) (by simp [edgesT1]) (by decide) (by decide) A hAst
  · exact hadj (3, 4) (by simp [edgesT1]) (by decide) (by decide) A hAst

/-- **Template 1b (4-point path)**: immediate corollary of `short_path_five` by padding a 5th point. -/
theorem short_path_four {n : ℕ} (hn6 : 6 ≤ n) (v₀ v₁ v₂ v₃ : Fin n)
    (hnd : [v₀, v₁, v₂, v₃].Nodup) (M₁ M₂ : Vertex n) :
    ∃ σ : Equiv.Perm (Fin n), ¬ Stable σ M₁ ∧ ¬ Stable σ M₂ ∧
      ∀ A : Vertex n, Stable σ A →
        ¬ (v₀ ∈ A.val ∧ v₁ ∈ A.val) ∧ ¬ (v₁ ∈ A.val ∧ v₂ ∈ A.val) ∧
        ¬ (v₂ ∈ A.val ∧ v₃ ∈ A.val) := by
  classical
  let S4 := [v₀, v₁, v₂, v₃].toFinset
  have hS4 : S4.card < (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin]
    change 4 < n; omega
  obtain ⟨v₄, _, hv₄_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS4
  have hnd5 : [v₀, v₁, v₂, v₃, v₄].Nodup := by
    have happ : [v₀, v₁, v₂, v₃, v₄] = [v₀, v₁, v₂, v₃] ++ [v₄] := rfl
    rw [happ]
    refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton v₄, fun a ha b hb eq => ?_⟩
    rw [eq, List.mem_singleton.mp hb] at ha
    exact hv₄_not (List.mem_toFinset.mpr ha)
  obtain ⟨σ, hM1, hM2, h5⟩ := short_path_five hn6 v₀ v₁ v₂ v₃ v₄ hnd5 M₁ M₂
  exact ⟨σ, hM1, hM2, fun A hAst => ⟨(h5 A hAst).1, (h5 A hAst).2.1, (h5 A hAst).2.2.1⟩⟩

/-- **Template 2 (Swappable-ends 6-point path)**: embeds either `[u, x₁, x₂, x₃, x₄, v]`
or `[v, x₁, x₂, x₃, x₄, u]` while making `M₁, M₂` unstable. -/
theorem short_path_six_swap {n : ℕ} (u x₁ x₂ x₃ x₄ v : Fin n)
    (hnd : [u, x₁, x₂, x₃, x₄, v].Nodup) (M₁ M₂ : Vertex n) :
    ∃ σ : Equiv.Perm (Fin n), ¬ Stable σ M₁ ∧ ¬ Stable σ M₂ ∧
      ((∀ A : Vertex n, Stable σ A →
          ¬ (u ∈ A.val ∧ x₁ ∈ A.val) ∧ ¬ (x₁ ∈ A.val ∧ x₂ ∈ A.val) ∧
          ¬ (x₂ ∈ A.val ∧ x₃ ∈ A.val) ∧ ¬ (x₃ ∈ A.val ∧ x₄ ∈ A.val) ∧
          ¬ (x₄ ∈ A.val ∧ v ∈ A.val)) ∨
       (∀ A : Vertex n, Stable σ A →
          ¬ (v ∈ A.val ∧ x₁ ∈ A.val) ∧ ¬ (x₁ ∈ A.val ∧ x₂ ∈ A.val) ∧
          ¬ (x₂ ∈ A.val ∧ x₃ ∈ A.val) ∧ ¬ (x₃ ∈ A.val ∧ x₄ ∈ A.val) ∧
          ¬ (x₄ ∈ A.val ∧ u ∈ A.val))) := by
  let vf : Fin 6 → Fin n := fun i =>
    match i.val with
    | 0 => u | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | _ => v
  obtain ⟨σ, be, hbe, hM1, hM2, hadj⟩ := lift_canon_six vf (vec6_injective_of_nodup hnd)
    M₁ M₂ [edgesT2a, edgesT2b] canon_T2_ok
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbe
  rcases hbe with rfl | rfl
  · refine ⟨σ, hM1, hM2, Or.inl fun A hAst => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact hadj (0, 1) (by simp [edgesT2a]) (by decide) (by decide) A hAst
    · exact hadj (1, 2) (by simp [edgesT2a]) (by decide) (by decide) A hAst
    · exact hadj (2, 3) (by simp [edgesT2a]) (by decide) (by decide) A hAst
    · exact hadj (3, 4) (by simp [edgesT2a]) (by decide) (by decide) A hAst
    · exact hadj (4, 5) (by simp [edgesT2a]) (by decide) (by decide) A hAst
  · refine ⟨σ, hM1, hM2, Or.inr fun A hAst => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact hadj (5, 1) (by simp [edgesT2b]) (by decide) (by decide) A hAst
    · exact hadj (1, 2) (by simp [edgesT2b]) (by decide) (by decide) A hAst
    · exact hadj (2, 3) (by simp [edgesT2b]) (by decide) (by decide) A hAst
    · exact hadj (3, 4) (by simp [edgesT2b]) (by decide) (by decide) A hAst
    · exact hadj (4, 0) (by simp [edgesT2b]) (by decide) (by decide) A hAst

/-- **Template 3 (Two disjoint 3-point paths)**: embeds `[a₀, a₁, a₂]` and `[b₀, b₁, b₂]`
while making `M₁, M₂` unstable. -/
theorem short_path_three_three {n : ℕ} (a₀ a₁ a₂ b₀ b₁ b₂ : Fin n)
    (hnd : [a₀, a₁, a₂, b₀, b₁, b₂].Nodup) (M₁ M₂ : Vertex n) :
    ∃ σ : Equiv.Perm (Fin n), ¬ Stable σ M₁ ∧ ¬ Stable σ M₂ ∧
      ∀ A : Vertex n, Stable σ A →
        ¬ (a₀ ∈ A.val ∧ a₁ ∈ A.val) ∧ ¬ (a₁ ∈ A.val ∧ a₂ ∈ A.val) ∧
        ¬ (b₀ ∈ A.val ∧ b₁ ∈ A.val) ∧ ¬ (b₁ ∈ A.val ∧ b₂ ∈ A.val) := by
  let vf : Fin 6 → Fin n := fun i =>
    match i.val with
    | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => b₀ | 4 => b₁ | _ => b₂
  obtain ⟨σ, be, hbe, hM1, hM2, hadj⟩ := lift_canon_six vf (vec6_injective_of_nodup hnd)
    M₁ M₂ [edgesT3] canon_T3_ok
  rw [List.mem_singleton] at hbe
  subst hbe
  refine ⟨σ, hM1, hM2, fun A hAst => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hadj (0, 1) (by simp [edgesT3]) (by decide) (by decide) A hAst
  · exact hadj (1, 2) (by simp [edgesT3]) (by decide) (by decide) A hAst
  · exact hadj (3, 4) (by simp [edgesT3]) (by decide) (by decide) A hAst
  · exact hadj (4, 5) (by simp [edgesT3]) (by decide) (by decide) A hAst

/-- **Template 3b (`3 + 2` disjoint paths)**: embeds `[a₀, a₁, a₂]` and `[b₀, b₁]` (`6 ≤ n`). -/
theorem short_path_three_two {n : ℕ} (hn6 : 6 ≤ n) (a₀ a₁ a₂ b₀ b₁ : Fin n)
    (hnd : [a₀, a₁, a₂, b₀, b₁].Nodup) (M₁ M₂ : Vertex n) :
    ∃ σ : Equiv.Perm (Fin n), ¬ Stable σ M₁ ∧ ¬ Stable σ M₂ ∧
      ∀ A : Vertex n, Stable σ A →
        ¬ (a₀ ∈ A.val ∧ a₁ ∈ A.val) ∧ ¬ (a₁ ∈ A.val ∧ a₂ ∈ A.val) ∧
        ¬ (b₀ ∈ A.val ∧ b₁ ∈ A.val) := by
  classical
  let S5 := [a₀, a₁, a₂, b₀, b₁].toFinset
  have hS5 : S5.card < (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin]
    change 5 < n; omega
  obtain ⟨b₂, _, hb₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS5
  have hnd6 : [a₀, a₁, a₂, b₀, b₁, b₂].Nodup := by
    have happ : [a₀, a₁, a₂, b₀, b₁, b₂] = [a₀, a₁, a₂, b₀, b₁] ++ [b₂] := rfl
    rw [happ]
    refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton b₂, fun a ha b hb eq => ?_⟩
    rw [eq, List.mem_singleton.mp hb] at ha
    exact hb₂_not (List.mem_toFinset.mpr ha)
  obtain ⟨σ, hM1, hM2, h33⟩ := short_path_three_three a₀ a₁ a₂ b₀ b₁ b₂ hnd6 M₁ M₂
  exact ⟨σ, hM1, hM2, fun A hAst => ⟨(h33 A hAst).1, (h33 A hAst).2.1, (h33 A hAst).2.2.1⟩⟩

/-! ## 4. Single-Weight `G_c` Circle Obstruction Interface & Centered Off-Center Transversals -/

/-- Pure combinatorics interface capturing the exact circular-test property of
`G = (colorClass P c).filter (p ∉ ·.val)` derived from `Private w P` and `shortfall ≤ 2`. -/
structure HasShortPathWitness {n : ℕ} (G : ColorFamily n) : Prop where
  exists_markers : ∃ M₁ M₂ : Vertex n,
    ∀ σ : Equiv.Perm (Fin n), ¬ Stable σ M₁ → ¬ Stable σ M₂ →
      ∃ A ∈ G, Stable σ A

/-- Extract `HasShortPathWitness` for `G_c = (colorClass P c).filter (p ∉ ·.val)` from `SingleGap` hypotheses. -/
theorem hasShortPathWitness_of_private {n t : ℕ} (hn4 : 4 ≤ n)
    (w : PointWeight n) (p : Fin n) (hwp : w p = 1)
    (P : PaletteAssignment n t)
    (hl : shortfall (weightedDemand 1 w) P ≤ 2)
    (hpriv : Private w P) (c : Fin t) :
    HasShortPathWitness ((colorClass P c).filter fun A => p ∉ A.val) := by
  classical
  have hD_le2 : (deficient (weightedDemand 1 w) P).card ≤ 2 :=
    (deficient_le_shortfall (weightedDemand 1 w) P).trans hl
  obtain ⟨S₀, _, hS₀4⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_univ, Fintype.card_fin]; exact hn4)
  let arb : Vertex n := ⟨S₀, hS₀4⟩
  have hexM : ∃ M₁ M₂ : Vertex n, ∀ σ : Equiv.Perm (Fin n),
      ¬ Stable σ M₁ → ¬ Stable σ M₂ → Avoids σ (deficient (weightedDemand 1 w) P) := by
    set D := deficient (weightedDemand 1 w) P
    rcases (show D.card = 0 ∨ D.card = 1 ∨ D.card = 2 by omega) with h0 | h1 | h2
    · refine ⟨arb, arb, fun σ _ _ A hA => ?_⟩
      rw [Finset.card_eq_zero.mp h0] at hA
      exact (Finset.notMem_empty A hA).elim
    · obtain ⟨M₁, hD1⟩ := Finset.card_eq_one.mp h1
      refine ⟨M₁, M₁, fun σ h1' _ A hA => ?_⟩
      rw [hD1] at hA
      rw [Finset.mem_singleton.mp hA]
      exact h1'
    · obtain ⟨M₁, M₂, _, hD2⟩ := Finset.card_eq_two.mp h2
      refine ⟨M₁, M₂, fun σ h1' h2' A hA => ?_⟩
      rw [hD2] at hA
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact h1'
      · rw [Finset.mem_singleton.mp hA']
        exact h2'
  obtain ⟨M₁, M₂, hM⟩ := hexM
  refine ⟨⟨M₁, M₂, fun σ h1 h2 => ?_⟩⟩
  obtain ⟨A, hAst, hPA, hw0⟩ := hpriv σ (hM σ h1 h2) c
  refine ⟨A, Finset.mem_filter.mpr ⟨?_, ?_⟩, hAst⟩
  · rw [mem_colorClass_iff, hPA]
    exact Finset.mem_singleton_self c
  · intro hpA
    have := hw0 p hpA
    omega

/-- **Off-center transversals in a centered family.**
If `G` has a common point `x` and satisfies `HasShortPathWitness G` (`6 ≤ n`), then any two
distinct 3-subsets `T₁, T₂` avoiding `x` that both hit every member of `G` are disjoint! -/
theorem off_center_transversals_disjoint {n : ℕ} (hn6 : 6 ≤ n)
    (G : ColorFamily n) (hwit : HasShortPathWitness G)
    (x : Fin n) (hcenter : ∀ A ∈ G, x ∈ A.val)
    {T₁ T₂ : Finset (Fin n)} (hT₁3 : T₁.card = 3) (hT₂3 : T₂.card = 3)
    (hx₁ : x ∉ T₁) (hx₂ : x ∉ T₂)
    (hhit₁ : ∀ A ∈ G, ¬ Disjoint T₁ A.val) (hhit₂ : ∀ A ∈ G, ¬ Disjoint T₂ A.val)
    (hne : T₁ ≠ T₂) :
    Disjoint T₁ T₂ := by
  classical
  by_contra hnot_disj
  obtain ⟨M₁, M₂, hM⟩ := hwit.exists_markers
  have hinter_lt3 : (T₁ ∩ T₂).card < 3 := by
    rw [← hT₁3]
    exact Finset.card_lt_card ⟨Finset.inter_subset_left, fun hs =>
      hne (Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_right) (by omega))⟩
  have hinter_pos : 1 ≤ (T₁ ∩ T₂).card := by
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnot_disj
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
  rcases (show (T₁ ∩ T₂).card = 2 ∨ (T₁ ∩ T₂).card = 1 by omega) with hi2 | hi1
  · -- Case |T₁ ∩ T₂| = 2: T₁ = {a, b, c}, T₂ = {a, b, d}, paths [a, x, b] and [c, d]
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hi2
    have ha12 : a ∈ T₁ ∩ T₂ := hab_eq ▸ (by simp)
    have hb12 : b ∈ T₁ ∩ T₂ := hab_eq ▸ (by simp)
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha12
    obtain ⟨hb1, hb2⟩ := Finset.mem_inter.mp hb12
    have hdiff1 : (T₁ \ (T₁ ∩ T₂)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hT₁3, hi2]
    have hdiff2 : (T₂ \ (T₁ ∩ T₂)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hT₂3, hi2]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hdiff1
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff2
    have hc_in : c ∈ T₁ \ (T₁ ∩ T₂) := hc_eq ▸ Finset.mem_singleton_self c
    have hd_in : d ∈ T₂ \ (T₁ ∩ T₂) := hd_eq ▸ Finset.mem_singleton_self d
    obtain ⟨hc1, hc_not12⟩ := Finset.mem_sdiff.mp hc_in
    obtain ⟨hd2, hd_not12⟩ := Finset.mem_sdiff.mp hd_in
    have hT₁_eq : T₁ = {a, b, c} := by
      have hp := (Finset.sdiff_union_inter T₁ T₂).symm
      have hs1 : T₁ \ T₂ = T₁ \ (T₁ ∩ T₂) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
      rw [hs1, hc_eq, hab_eq] at hp
      ext z
      simp only [hp, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun hzc => Or.inr (Or.inr hzc))
        (fun hzab => hzab.elim Or.inl (fun hzb => Or.inr (Or.inl hzb))),
        fun h => h.elim (fun hza => Or.inr (Or.inl hza))
        (fun h2 => h2.elim (fun hzb => Or.inr (Or.inr hzb)) (fun hzc => Or.inl hzc))⟩
    have hT₂_eq : T₂ = {a, b, d} := by
      have hp := (Finset.sdiff_union_inter T₂ T₁).symm
      have hs2 : T₂ \ T₁ = T₂ \ (T₁ ∩ T₂) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
        exact ⟨fun ⟨h2, h1⟩ => ⟨h2, fun h1' => (h1 h1').elim⟩,
               fun ⟨h2, h12⟩ => ⟨h2, fun h1 => h12 h1 h2⟩⟩
      rw [Finset.inter_comm, hs2, hd_eq, hab_eq] at hp
      ext z
      simp only [hp, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun hzd => Or.inr (Or.inr hzd))
        (fun hzab => hzab.elim Or.inl (fun hzb => Or.inr (Or.inl hzb))),
        fun h => h.elim (fun hza => Or.inr (Or.inl hza))
        (fun h2 => h2.elim (fun hzb => Or.inr (Or.inr hzb)) (fun hzd => Or.inl hzd))⟩
    have hnd5 : [a, x, b, c, d].Nodup := by
      have hax : a ≠ x := fun e => hx₁ (e ▸ ha1)
      have hbx : b ≠ x := fun e => hx₁ (e ▸ hb1)
      have hcx : c ≠ x := fun e => hx₁ (e ▸ hc1)
      have hdx : d ≠ x := fun e => hx₂ (e ▸ hd2)
      have hca : c ≠ a := fun e => hc_not12 (e ▸ ha12)
      have hcb : c ≠ b := fun e => hc_not12 (e ▸ hb12)
      have hda : d ≠ a := fun e => hd_not12 (e ▸ ha12)
      have hdb : d ≠ b := fun e => hd_not12 (e ▸ hb12)
      have hcd : c ≠ d := fun e => hc_not12 (Finset.mem_inter.mpr ⟨hc1, e ▸ hd2⟩)
      simp [List.nodup_cons, hax, hab, hca.symm, hda.symm, hbx.symm, hcx.symm, hdx.symm,
        hcb.symm, hdb.symm, hcd]
    obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_three_two hn6 a x b c d hnd5 M₁ M₂
    obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
    have hxA : x ∈ A.val := hcenter A hAG
    obtain ⟨h_ax, h_xb, h_cd⟩ := hpath A hAst
    have ha_not : a ∉ A.val := fun haA => h_ax ⟨haA, hxA⟩
    have hb_not : b ∉ A.val := fun hbA => h_xb ⟨hxA, hbA⟩
    obtain ⟨u₁, hu₁T, hu₁A⟩ := Finset.not_disjoint_iff.mp (hhit₁ A hAG)
    rw [hT₁_eq] at hu₁T
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁T
    have hcA : c ∈ A.val := by
      rcases hu₁T with rfl | rfl | rfl
      · exact (ha_not hu₁A).elim
      · exact (hb_not hu₁A).elim
      · exact hu₁A
    obtain ⟨u₂, hu₂T, hu₂A⟩ := Finset.not_disjoint_iff.mp (hhit₂ A hAG)
    rw [hT₂_eq] at hu₂T
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂T
    have hdA : d ∈ A.val := by
      rcases hu₂T with rfl | rfl | rfl
      · exact (ha_not hu₂A).elim
      · exact (hb_not hu₂A).elim
      · exact hu₂A
    exact h_cd ⟨hcA, hdA⟩
  · -- Case |T₁ ∩ T₂| = 1: T₁ = {a, b, c}, T₂ = {a, d, e}, paths [a, x, b] and [d, c, e]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hi1
    have ha12 : a ∈ T₁ ∩ T₂ := ha_eq ▸ Finset.mem_singleton_self a
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha12
    have hdiff1 : (T₁.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha1, hT₁3]
    have hdiff2 : (T₂.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha2, hT₂3]
    obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hdiff1
    obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hdiff2
    have hb_er : b ∈ T₁.erase a := hbc_eq ▸ (by simp)
    have hc_er : c ∈ T₁.erase a := hbc_eq ▸ (by simp)
    have hd_er : d ∈ T₂.erase a := hde_eq ▸ (by simp)
    have he_er : e ∈ T₂.erase a := hde_eq ▸ (by simp)
    obtain ⟨hba, hb1⟩ := Finset.mem_erase.mp hb_er
    obtain ⟨hca, hc1⟩ := Finset.mem_erase.mp hc_er
    obtain ⟨hda, hd2⟩ := Finset.mem_erase.mp hd_er
    obtain ⟨hea, he2⟩ := Finset.mem_erase.mp he_er
    have hT₁_eq : T₁ = {a, b, c} := by rw [← Finset.insert_erase ha1, hbc_eq]
    have hT₂_eq : T₂ = {a, d, e} := by rw [← Finset.insert_erase ha2, hde_eq]
    have hdisj_er : Disjoint (T₁.erase a) (T₂.erase a) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      have hz_in : z ∈ T₁ ∩ T₂ :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩
      rw [ha_eq] at hz_in
      exact (Finset.mem_erase.mp hz1).1 (Finset.mem_singleton.mp hz_in)
    have hnd6 : [a, x, b, d, c, e].Nodup := by
      have hax : a ≠ x := fun h => hx₁ (h ▸ ha1)
      have hbx : b ≠ x := fun h => hx₁ (h ▸ hb1)
      have hcx : c ≠ x := fun h => hx₁ (h ▸ hc1)
      have hdx : d ≠ x := fun h => hx₂ (h ▸ hd2)
      have hex : e ≠ x := fun h => hx₂ (h ▸ he2)
      have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hdisj_er hb_er (h ▸ hd_er)
      have hbe : b ≠ e := fun h => Finset.disjoint_left.mp hdisj_er hb_er (h ▸ he_er)
      have hcd : c ≠ d := fun h => Finset.disjoint_left.mp hdisj_er hc_er (h ▸ hd_er)
      have hce : c ≠ e := fun h => Finset.disjoint_left.mp hdisj_er hc_er (h ▸ he_er)
      simp [List.nodup_cons, hax, hba.symm, hda.symm, hca.symm, hea.symm,
        hbx.symm, hdx.symm, hcx.symm, hex.symm, hbd, hbc, hbe, hcd.symm, hde, hce]
    obtain ⟨σ, hM1, hM2, hpath⟩ := short_path_three_three a x b d c e hnd6 M₁ M₂
    obtain ⟨A, hAG, hAst⟩ := hM σ hM1 hM2
    have hxA : x ∈ A.val := hcenter A hAG
    obtain ⟨h_ax, h_xb, h_dc, h_ce⟩ := hpath A hAst
    have ha_not : a ∉ A.val := fun haA => h_ax ⟨haA, hxA⟩
    have hb_not : b ∉ A.val := fun hbA => h_xb ⟨hxA, hbA⟩
    obtain ⟨u₁, hu₁T, hu₁A⟩ := Finset.not_disjoint_iff.mp (hhit₁ A hAG)
    rw [hT₁_eq] at hu₁T
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁T
    have hcA : c ∈ A.val := by
      rcases hu₁T with rfl | rfl | rfl
      · exact (ha_not hu₁A).elim
      · exact (hb_not hu₁A).elim
      · exact hu₁A
    have hd_not : d ∉ A.val := fun hdA => h_dc ⟨hdA, hcA⟩
    have he_not : e ∉ A.val := fun heA => h_ce ⟨hcA, heA⟩
    obtain ⟨u₂, hu₂T, hu₂A⟩ := Finset.not_disjoint_iff.mp (hhit₂ A hAG)
    rw [hT₂_eq] at hu₂T
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂T
    rcases hu₂T with rfl | rfl | rfl
    · exact ha_not hu₂A
    · exact hd_not hu₂A
    · exact he_not hu₂A

/-- Consequently, when `G` is nonempty and has common point `x`, any family `ℬ` of `x`-avoiding
3-transversals of `G` has size `≤ 3` (since its pairwise disjoint members must each meet
`A₀.val.erase x` for a fixed `A₀ ∈ G`). -/
theorem off_center_transversals_card_le_three {n : ℕ} (hn6 : 6 ≤ n)
    (G : ColorFamily n) (hG_ne : G.Nonempty) (hwit : HasShortPathWitness G)
    (x : Fin n) (hcenter : ∀ A ∈ G, x ∈ A.val)
    (ℬ : Finset (Finset (Fin n)))
    (hℬ : ∀ T ∈ ℬ, T.card = 3 ∧ x ∉ T ∧ ∀ A ∈ G, ¬ Disjoint T A.val) :
    ℬ.card ≤ 3 ∧ ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ, T₁ ≠ T₂ → Disjoint T₁ T₂ := by
  classical
  have hpair_disj : ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ, T₁ ≠ T₂ → Disjoint T₁ T₂ :=
    fun T₁ h1 T₂ h2 hne =>
      off_center_transversals_disjoint hn6 G hwit x hcenter
        (hℬ T₁ h1).1 (hℬ T₂ h2).1 (hℬ T₁ h1).2.1 (hℬ T₂ h2).2.1
        (hℬ T₁ h1).2.2 (hℬ T₂ h2).2.2 hne
  refine ⟨?_, hpair_disj⟩
  obtain ⟨A₀, hA₀⟩ := hG_ne
  let R := A₀.val.erase x
  have hR_card : R.card = 3 := by
    rw [Finset.card_erase_of_mem (hcenter A₀ hA₀), A₀.property]
  have hhitR : ∀ T ∈ ℬ, (T ∩ R).Nonempty := by
    intro T hT
    obtain ⟨u, huT, huA⟩ := Finset.not_disjoint_iff.mp ((hℬ T hT).2.2 A₀ hA₀)
    have hux : u ≠ x := fun e => (hℬ T hT).2.1 (e ▸ huT)
    exact ⟨u, Finset.mem_inter.mpr ⟨huT, Finset.mem_erase.mpr ⟨hux, huA⟩⟩⟩
  let pick : {T // T ∈ ℬ} → Fin n := fun T => (T.1 ∩ R).min' (hhitR T.1 T.2)
  have hpick_R : ∀ T : {T // T ∈ ℬ}, pick T ∈ R :=
    fun T => (Finset.mem_inter.mp ((T.1 ∩ R).min'_mem (hhitR T.1 T.2))).2
  have hpick_T : ∀ T : {T // T ∈ ℬ}, pick T ∈ T.1 :=
    fun T => (Finset.mem_inter.mp ((T.1 ∩ R).min'_mem (hhitR T.1 T.2))).1
  have hpick_inj : Set.InjOn pick ↑(Finset.univ : Finset {T // T ∈ ℬ}) := by
    intro T₁ _ T₂ _ heq
    by_contra hne
    have hne_val : T₁.1 ≠ T₂.1 := fun e => hne (Subtype.ext e)
    have hd := hpair_disj T₁.1 T₁.2 T₂.1 T₂.2 hne_val
    exact Finset.disjoint_left.mp hd (hpick_T T₁) (heq ▸ hpick_T T₂)
  have hle : (Finset.univ : Finset {T // T ∈ ℬ}).card ≤ R.card :=
    Finset.card_le_card_of_injOn pick (fun T _ => hpick_R T) hpick_inj
  rw [Finset.card_univ, Fintype.card_coe, hR_card] at hle
  exact hle

end K4.Single

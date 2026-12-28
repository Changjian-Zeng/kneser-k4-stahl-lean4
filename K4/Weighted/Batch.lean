import K4.Local.Terminal
import K4.Weighted.FinalTable

namespace K4.Sieve

variable {n u m : ℕ} (w : PointWeight n) (z : Fin u → Fin n)

def load (H : Finset (Fin u)) (i : Fin n) := (H.filter fun c => z c = i).card

def paid (H : Finset (Fin u)) := ∑ i, min (w i) (load z H i)
def rest (H : Finset (Fin u)) (i : Fin n) := w i - load z H i
def over (H : Finset (Fin u)) := H.card - paid w z H

theorem total_load (H : Finset (Fin u)) : ∑ i, load z H i = H.card := by
  simpa [load] using Finset.sum_card_fiberwise_eq_card_filter H Finset.univ z

theorem paid_le (H : Finset (Fin u)) : paid w z H ≤ H.card := by
  apply le_trans _ (total_load z H).le
  exact Finset.sum_le_sum fun _ _ => min_le_right _ _

theorem total_rest (H : Finset (Fin u)) :
    (∑ i, rest w z H i) + paid w z H = ∑ i, w i := by
  unfold paid rest
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.sub_add_min_cancel _ _

theorem total_over (H : Finset (Fin u)) :
    ∑ i, (load z H i - w i) = over w z H := by
  have h : (∑ i, (load z H i - w i)) + paid w z H = H.card := by
    unfold paid
    rw [← Finset.sum_add_distrib, ← total_load z H]
    exact Finset.sum_congr rfl fun i _ => by rw [min_comm, Nat.sub_add_min_cancel]
  unfold over
  omega

theorem paid_mono {I H : Finset (Fin u)} (h : I ⊆ H) : paid w z I ≤ paid w z H := by
  refine Finset.sum_le_sum fun i _ => min_le_min le_rfl (Finset.card_le_card ?_)
  exact Finset.filter_subset_filter _ h

/-- Adding one color increases the number of units left after paying weights
by at most one. Stop exactly when only eight points would remain. -/
theorem stop_at (k : ℕ) (H : Finset (Fin u)) (hk : k ≤ over w z H) :
    ∃ I ⊆ H, over w z I = k := by
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨∅,Finset.Subset.refl _,by simp [over] at hk ⊢; omega⟩
  | @insert c H hc ih =>
    by_cases h : k ≤ over w z H
    · obtain ⟨I,hI,he⟩ := ih h
      exact ⟨I,hI.trans (Finset.subset_insert _ _),he⟩
    · refine ⟨_,Finset.Subset.refl _,?_⟩
      have hm := paid_mono w z (Finset.subset_insert c H)
      unfold over at h hk ⊢
      rw [Finset.card_insert_of_notMem hc] at hk ⊢
      omega

/-- Choose exactly m surviving points. Keep all residual positive weights,
exclude every overloaded point and pad using zero-weight points. -/
theorem choose_points (H : Finset (Fin u)) (hD : (∑ i, w i) ≤ m)
    (hm : m + over w z H ≤ n) :
    ∃ (e : Fin m ↪ Fin n) (v : PointWeight m),
      (∑ i, v i) + paid w z H = ∑ i, w i ∧
      ∀ i, v i + load z H (e i) ≤ w (e i) := by
  classical
  let S := Finset.univ.filter fun i => 0 < rest w z H i
  let B := Finset.univ.filter fun i => w i < load z H i
  have hs : S.card ≤ m := by
    have hl : S.card ≤ ∑ i, rest w z H i := by
      unfold S
      rw [Finset.card_filter]
      exact Finset.sum_le_sum fun i _ => by split <;> omega
    have hr := total_rest w z H
    omega
  have hb : m ≤ Bᶜ.card := by
    have hl : B.card ≤ over w z H := by
      unfold B
      rw [Finset.card_filter, ← total_over]
      exact Finset.sum_le_sum fun i _ => by split <;> omega
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  have hsb : S ⊆ Bᶜ := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    unfold rest at hi'
    exact Finset.mem_compl.mpr fun h => by have := (Finset.mem_filter.mp h).2; omega
  obtain ⟨U,hu,hb',hc⟩ := Finset.exists_subsuperset_card_eq hsb hs hb
  let E := (Finset.equivFinOfCardEq hc).symm
  let e : Fin m ↪ Fin n := ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  have he : Finset.univ.map e = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact (E j).property
    · simp [hc]
  refine ⟨e,fun i => rest w z H (e i),?_,?_⟩
  · have hr : U.sum (rest w z H) = ∑ i, rest w z H i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact Nat.eq_zero_of_not_pos fun hp => hi (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
    rw [← he,Finset.sum_map] at hr
    rw [hr, total_rest]
  · intro i
    have hm' : e i ∈ Bᶜ := hb' (E i).property
    have hle : load z H (e i) ≤ w (e i) :=
      le_of_not_gt fun h => (Finset.mem_compl.mp hm') (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact (Nat.sub_add_cancel hle).le

theorem batch (P : PaletteAssignment n u) (hp : Separated P)
    (H : Finset (Fin u)) (near : ∀ c ∈ H, exceptions P z c ≤ 1)
    (hD : (∑ i, w i) ≤ m) (hm : m + over w z H ≤ n) :
    ∃ (e : Fin m ↪ Fin n) (g : Fin (u - H.card) ↪ Fin u) (v : PointWeight m),
      removed g = H ∧ (∑ i, v i) + paid w z H = ∑ i, w i ∧
      Separated (restrictPalette P e g) ∧
      shortfall (weightedDemand 1 v) (restrictPalette P e g) ≤
        shortfall (weightedDemand 1 w) P + H.card := by
  obtain ⟨e,v,hv,he⟩ := choose_points w z H hD hm
  obtain ⟨g,hg⟩ := keep_complement H rfl
  refine ⟨e,g,v,hg,hv,hp.restrict e g,?_⟩
  have hf : Fits w v e g z := by intro i; rw [hg]; exact he i
  have hs := restrict_shortfall 1 P hf
  rw [hg] at hs
  apply hs.trans
  exact Nat.add_le_add_left (by simpa using Finset.sum_le_sum near) _

end K4.Sieve

import K4.Weighted.Restriction
import K4.Local.TenBounds

namespace K4

variable {n u m t : ℕ}

/-- Renumber all colors outside H, without assuming any order on H. -/
theorem keep_complement (H : Finset (Fin u)) (ht : u - H.card = t) :
    ∃ g : Fin t ↪ Fin u, removed g = H := by
  have he : Hᶜ.card = t := by rw [Finset.card_compl,Fintype.card_fin,ht]
  let E := (Finset.equivFinOfCardEq he).symm
  let g : Fin t ↪ Fin u := ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  have hr : Finset.univ.map g = Hᶜ := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hc
      exact (E j).property
    · rw [Finset.card_map, Finset.card_univ,Fintype.card_fin,he]
  refine ⟨g,?_⟩
  ext c
  simp [removed,hr]

/-- If all weights can be paid by withdrawn colors, at most |H| - D points
are overloaded. Retain any m of the remaining points, even for repeated centers. -/
theorem keep_points (w : PointWeight n) (H : Finset (Fin u)) (z : Fin u → Fin n)
    (paid : ∀ i, w i ≤ (H.filter fun c => z c = i).card)
    (room : m + (H.card - ∑ i, w i) ≤ n) :
    ∃ e : Fin m ↪ Fin n, ∀ i, (H.filter fun c => z c = e i).card ≤ w (e i) := by
  unfold PointWeight at w
  let a := fun i => (H.filter fun c => z c = i).card
  let bad := Finset.univ.filter fun i => w i < a i
  have total : (∑ i, a i) = H.card := by
    simpa [a] using Finset.sum_card_fiberwise_eq_card_filter H Finset.univ z
  have size : bad.card ≤ H.card - ∑ i, w i := by
    unfold bad
    rw [Finset.card_filter, ← total, ← Finset.sum_tsub_distrib _ (fun i _ => paid i)]
    refine Finset.sum_le_sum fun i _ => ?_
    change (if w i < a i then 1 else 0) ≤ a i - w i
    split <;> omega
  have hk : Fintype.card (Fin m) ≤ Fintype.card (↥(badᶜ)) := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  refine ⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,?_⟩
  intro i
  have hm := (e i).property
  simp [bad] at hm
  exact hm

/-- Ten points and three colors are produced inside the proof. Neither a
residual palette nor any information about the other color classes is assumed. -/
theorem terminal_ten (w : PointWeight n) (P : PaletteAssignment n u) (hp : Separated P)
    (H : Finset (Fin u)) (z : Fin u → Fin n)
    (paid : ∀ i, w i ≤ (H.filter fun c => z c = i).card)
    (room : 10 + (H.card - ∑ i, w i) ≤ n) (colors : u - H.card = 3) :
    11 ≤ shortfall (weightedDemand 1 w) P + ∑ c ∈ H, exceptions P z c := by
  obtain ⟨e,he⟩ := keep_points w H z paid room
  obtain ⟨g,hg⟩ := keep_complement H colors
  have hf : Fits w (fun _ => 0) e g z := by
    intro i
    rw [hg,Nat.zero_add]
    exact he i
  have hr := restrict_shortfall 1 P hf
  rw [hg] at hr
  have heq : weightedDemand (n := 10) 1 (fun _ => 0) = fun _ => 1 := by
    funext A
    simp [weightedDemand]
  rw [heq] at hr
  exact (Ten.three_shortfall _ (hp.restrict e g)).trans hr

/-- The three D=4 survivors of the final arithmetic sieve (n=14,15,16),
and all smaller parameters satisfying the same hypotheses. -/
theorem terminal_four (w : PointWeight n) (P : PaletteAssignment n u) (hp : Separated P)
    (H : Finset (Fin u)) (z : Fin u → Fin n)
    (hw : ∑ i, w i = 4) (hn : 10 ≤ n) (hn' : n ≤ 16)
    (hu : u = n - 7 + 4) (hh : H.card = n - 6)
    (paid : ∀ i, w i ≤ (H.filter fun c => z c = i).card)
    (near : ∀ c ∈ H, exceptions P z c ≤ 1) :
    1 ≤ shortfall (weightedDemand 1 w) P := by
  have ht := terminal_ten w P hp H z paid (by omega) (by omega)
  have hc : (∑ c ∈ H, exceptions P z c) ≤ H.card := by
    simpa using Finset.sum_le_sum near
  omega

end K4

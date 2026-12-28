import K4.Weighted.Incidence

namespace K4

variable {n t : ℕ}

/-- Separation is required even when some vertices receive too few colors. -/
def Separated (P : PaletteAssignment n t) : Prop :=
  ∀ ⦃A B⦄, KneserAdj A B → Disjoint (P A) (P B)

def shortfall (d : Vertex n → ℕ) (P : PaletteAssignment n t) : ℕ :=
  ∑ A, (d A - (P A).card)

def uncovered (P : PaletteAssignment n t) : ColorFamily n :=
  Finset.univ.filter fun A => P A = ∅

theorem shortfall_one (P : PaletteAssignment n t) :
    shortfall (fun _ => 1) P = (uncovered P).card := by
  unfold shortfall uncovered
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : P A = ∅
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact Nat.sub_eq_zero_of_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))

def palettesOf (F : Fin t → ColorFamily n) : PaletteAssignment n t :=
  fun A => Finset.univ.filter fun c => A ∈ F c

theorem palettesOf_separated (F : Fin t → ColorFamily n) (h : ∀ c, IsIntersecting (F c)) :
    Separated (palettesOf F) := by
  intro A B hAB
  apply Finset.disjoint_left.mpr
  intro c hA hB
  have he := h c (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2 hAB
  subst B
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
  exact Finset.disjoint_left.mp hAB hi hi

theorem uncovered_palettesOf (F : Fin t → ColorFamily n) :
    uncovered (palettesOf F) = (Finset.univ.biUnion F)ᶜ := by
  ext A
  simp [uncovered, palettesOf, Finset.filter_eq_empty_iff]

theorem shortfall_capacity (s : ℕ) (w : PointWeight n) (P : PaletteAssignment n t)
    (h : Separated P) (hn : 4 ≤ n / 2) :
    n.choose 4 * s + (n - 1).choose 3 * (∑ i, w i) ≤
      t * (n - 1).choose 3 + shortfall (weightedDemand s w) P := by
  rw [← weightedDemand_sum_closed s w]
  have hcap := weighted_total_capacity_bound (fun A => (P A).card) P ⟨fun _ => rfl,h⟩ hn
  apply le_trans _ (Nat.add_le_add_right hcap _)
  unfold shortfall
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun A _ => by omega

theorem eight (w : PointWeight 8) (P : PaletteAssignment 8 t)
    (ht : t = 1 + ∑ i, w i) (h : Separated P) :
    35 ≤ shortfall (weightedDemand 1 w) P := by
  have H := shortfall_capacity 1 w P h (by decide)
  rw [show Nat.choose 8 4 = 70 by decide, show Nat.choose (8-1) 3 = 35 by decide] at H
  omega

theorem nine (w : PointWeight 9) (P : PaletteAssignment 9 t)
    (ht : t = 2 + ∑ i, w i) (h : Separated P) :
    14 ≤ shortfall (weightedDemand 1 w) P := by
  have H := shortfall_capacity 1 w P h (by decide)
  rw [show Nat.choose 9 4 = 126 by decide, show Nat.choose (9-1) 3 = 56 by decide] at H
  omega

end K4

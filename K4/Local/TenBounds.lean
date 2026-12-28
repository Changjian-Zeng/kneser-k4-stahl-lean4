import K4.Local.Ten
import K4.Local.HeavyBoards
import K4.Weighted.Shortfall

namespace K4

/-- Count a deficient vertex once, regardless of the size of its deficit. -/
def deficient {n t : ℕ} (d : Vertex n → ℕ) (P : PaletteAssignment n t) : ColorFamily n :=
  Finset.univ.filter fun A => (P A).card < d A

theorem deficient_le_shortfall {n t : ℕ} (d : Vertex n → ℕ) (P : PaletteAssignment n t) :
    (deficient d P).card ≤ shortfall d P := by
  unfold deficient shortfall
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun A _ => ?_
  split <;> omega

namespace Ten

theorem three_shortfall (P : PaletteAssignment 10 3) (h : Separated P) :
    11 ≤ shortfall (fun _ => 1) P := by
  let c := fun A => if ha : (P A).Nonempty then (P A).min' ha else 0
  have mem (A) (hz : 1 - (P A).card = 0) : c A ∈ P A := by
    have hn : (P A).Nonempty := Finset.card_pos.mp (by omega)
    simp only [c, hn, ↓reduceDIte]
    exact Finset.min'_mem _ _
  apply charge _ c
  intro A B hA hB hAB e
  exact Finset.disjoint_left.mp (h hAB) (mem A hA) (e.symm ▸ mem B hB : c A ∈ P B)

theorem three_uncovered (P : PaletteAssignment 10 3) (h : Separated P) :
    11 ≤ (uncovered P).card := by
  rw [← shortfall_one]
  exact three_shortfall P h

/-- Section 3 of the manuscript. No Schrijver or Hilton–Milner hypothesis. -/
theorem union_le_199 (F : Fin 3 → ColorFamily 10) (h : ∀ i, IsIntersecting (F i)) :
    (Finset.univ.biUnion F).card ≤ 199 := by
  have H := three_uncovered _ (palettesOf_separated F h)
  rw [uncovered_palettesOf, Finset.card_compl, vertex_card_eq_choose_four,
    show Nat.choose 10 4 = 210 by decide] at H
  omega

/-- On the zero set of f, every vertex needs a color, and those through x need two.
The inner rounding remains valid separately at each position of the heavy point. -/
theorem heavy_charge (f : Vertex 10 → ℕ) (x : Fin 10)
    (P : PaletteAssignment 10 4) (h : Separated P)
    (ok : ∀ A, f A = 0 → 1 + (if x ∈ A.val then 1 else 0) ≤ (P A).card) :
    11 ≤ ∑ A, f A := by
  have main := average_template (fun ij : Fin 5 × Fin 16 => slot ij.1 ij.2) f 4 (by
    intro σ
    rw [Fintype.sum_prod_type]
    apply paired (fun A => f (relabel σ A))
    intro b
    by_contra hmiss
    apply noFour b (σ.symm x) (fun A => P (relabel σ A))
      (fun _ _ ha => h ((relabel_adj σ).mpr ha))
    intro j p
    have hz : f (relabel σ (pos b j p)) = 0 :=
      Nat.eq_zero_of_not_pos (fun hpos => hmiss ⟨j,p,hpos⟩)
    have hm : x ∈ (relabel σ (pos b j p)).val ↔ σ.symm x ∈ (pos b j p).val := by
      simp [relabel]
    simpa only [hm] using ok _ hz)
  rw [show Nat.choose 10 4 = 210 by decide, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at main
  omega

theorem four_deficient (w : PointWeight 10) (hw : 1 ≤ ∑ i, w i)
    (P : PaletteAssignment 10 4) (h : Separated P) :
    11 ≤ (deficient (weightedDemand 1 w) P).card := by
  obtain ⟨x,hx⟩ : ∃ i, 1 ≤ w i := by
    by_contra hn
    have hz : ∀ i, w i = 0 := fun i => Nat.eq_zero_of_not_pos fun hi => hn ⟨i,hi⟩
    simp [hz] at hw
  unfold deficient
  rw [Finset.card_filter]
  apply heavy_charge _ x P h
  intro A hz
  have hc : weightedDemand 1 w A ≤ (P A).card := by
    by_contra! hlt
    simp [hlt] at hz
  apply le_trans _ hc
  unfold weightedDemand
  apply Nat.add_le_add_left
  split
  · next hm => exact hx.trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hm)
  · exact Nat.zero_le _

theorem four_shortfall (w : PointWeight 10) (hw : 1 ≤ ∑ i, w i)
    (P : PaletteAssignment 10 4) (h : Separated P) :
    11 ≤ shortfall (weightedDemand 1 w) P :=
  (four_deficient w hw P h).trans (deficient_le_shortfall _ _)

end Ten
end K4

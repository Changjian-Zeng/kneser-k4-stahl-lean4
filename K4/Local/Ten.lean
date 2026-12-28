import K4.Local.TenBoards
import K4.Combinatorics.Averaging

namespace K4.Ten

private theorem flip_inv : ∀ a b : Fin 16, (a ^^^ b) ^^^ b = a := by decide +kernel

private def flip (d : Fin 16) : Equiv.Perm (Fin 16) :=
  ⟨fun b => b ^^^ d, fun b => b ^^^ d, fun b => flip_inv b d, fun b => flip_inv b d⟩

/-- Each of the 16 obstructions costs at least one unit. Summing over them
charges each slot exactly five times, forcing at least four units. -/
theorem paired (f : Vertex 10 → ℕ) (hit : ∀ b : Fin 16, ∃ j p : Fin 5, 1 ≤ f (pos b j p)) :
    4 ≤ ∑ j : Fin 5, ∑ b : Fin 16, f (slot j b) := by
  have h : ∀ b : Fin 16, 1 ≤ ∑ j : Fin 5, ∑ p : Fin 5, f (pos b j p) := by
    intro b
    obtain ⟨j,p,hjp⟩ := hit b
    apply hjp.trans
    exact le_trans (Finset.single_le_sum (f := fun p => f (pos b j p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
      (Finset.single_le_sum (f := fun j => ∑ p : Fin 5, f (pos b j p))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hr : 16 ≤ 5 * (∑ j : Fin 5, ∑ b : Fin 16, f (slot j b)) := by
    calc
      16 = ∑ _b : Fin 16, (1:ℕ) := by simp
      _ ≤ ∑ b : Fin 16, ∑ j : Fin 5, ∑ p : Fin 5, f (pos b j p) :=
        Finset.sum_le_sum fun b _ => h b
      _ = ∑ j : Fin 5, ∑ b : Fin 16, ∑ p : Fin 5, f (pos b j p) := Finset.sum_comm
      _ = ∑ j : Fin 5, ∑ _p : Fin 5, ∑ b : Fin 16, f (slot j b) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ =>
          Equiv.sum_comp (flip (offset j p)) (fun b => f (slot j b))
      _ = _ := by simp [Finset.mul_sum]
  omega

/-- Every nonnegative integral charge whose zero set is 3-colourable has mass ≥ 11. -/
theorem charge (f : Vertex 10 → ℕ) (c : Vertex 10 → Fin 3)
    (good : ∀ A B, f A = 0 → f B = 0 → KneserAdj A B → c A ≠ c B) :
    11 ≤ ∑ A, f A := by
  have main := average_template (fun ij : Fin 5 × Fin 16 => slot ij.1 ij.2) f 4 (by
    intro σ
    rw [Fintype.sum_prod_type]
    apply paired (fun A => f (relabel σ A))
    intro b
    by_contra h
    have hz : ∀ j p, f (relabel σ (pos b j p)) = 0 :=
      fun j p => Nat.eq_zero_of_not_pos (fun hpos => h ⟨j,p,hpos⟩)
    exact noThree b (fun A => c (relabel σ A)) (fun j p k q ha =>
      good _ _ (hz j p) (hz k q) ((relabel_adj σ).mpr ha)))
  rw [show Nat.choose 10 4 = 210 by decide, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at main
  omega

end K4.Ten

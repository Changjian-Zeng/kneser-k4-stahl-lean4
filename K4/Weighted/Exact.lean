import K4.Weighted.Lowering

namespace K4.Stahl

variable {n t : ℕ}

theorem lower_many (hn : 8 ≤ n) (D : Vertex n → ℕ) (k : ℕ)
    (P : PaletteAssignment n t) (hp : IsWeightedColoring (fun A => D A + k) P) :
    2*k ≤ t ∧ ∃ Q : PaletteAssignment n (t-2*k), IsWeightedColoring D Q := by
  induction k generalizing t with
  | zero => exact ⟨by omega,P,hp⟩
  | succ k ih =>
    obtain ⟨h,Q,hq⟩ := lower_one hn (fun A => D A + k) P hp
    obtain ⟨hk,ex⟩ := ih Q hq
    rw [show t-2*(k+1) = t-2-2*k by omega]
    exact ⟨by omega,ex⟩

theorem base_upper (hn : 8 ≤ n) (r : ℕ) (hr : r ≤ 4) :
    ∃ P : PaletteAssignment n (n-8+2*r), IsWeightedColoring (fun _ => r) P := by
  have hp : IsWeightedColoring (fun _ : Vertex n => r + (4-r)) (fun A => A.val) :=
    ⟨fun A => A.property.trans (show 4 = r + (4-r) by omega),fun _ _ h => h⟩
  have he := (lower_many hn (fun _ => r) (4-r) _ hp).2
  rw [show n - 2*(4-r) = n-8+2*r by omega] at he
  exact he

/-- All additional point weights are paid by distinct stars. -/
theorem append_stars (D : Vertex n → ℕ) (P : PaletteAssignment n t)
    (hp : IsWeightedColoring D P) (w : PointWeight n) :
    ∃ Q : PaletteAssignment n (t + ∑ i, w i),
      IsWeightedColoring (fun A => D A + A.val.sum w) Q := by
  unfold PointWeight at w
  let T := fun i : Fin n => (Finset.univ : Finset (Fin (w i)))
  let e := Fintype.equivFinOfCardEq (α := Fin t ⊕ (Σ i : Fin n, Fin (w i)))
    (n := t + ∑ i, w i) (by simp [Fintype.card_sum,Fintype.card_sigma])
  refine ⟨fun A => ((P A).disjSum (A.val.sigma T)).map e.toEmbedding,?_,?_⟩
  · intro A
    rw [Finset.card_map,Finset.card_disjSum,hp.1,Finset.card_sigma]
    simp [T]
  · intro A B hab
    apply (Finset.disjoint_map _).mpr
    apply Finset.disjoint_left.mpr
    rintro (i | i) hi hj
    · exact Finset.disjoint_left.mp (hp.2 hab)
        (Finset.inl_mem_disjSum.mp hi) (Finset.inl_mem_disjSum.mp hj)
    · exact Finset.disjoint_left.mp hab (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hi)).1
        (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hj)).1

def raised (w : PointWeight n) (q : ℕ) : PointWeight n := fun i => w i + q

theorem raised_sum (w : PointWeight n) (q : ℕ) :
    (∑ i, raised w q i) = (∑ i, w i) + n*q := by
  unfold PointWeight at w
  change (∑ i, (w i + q)) = _
  simp [Finset.sum_add_distrib]

theorem raised_demand (w : PointWeight n) (q r : ℕ) :
    weightedDemand (4*q+r) w = weightedDemand r (raised w q) := by
  funext A
  unfold PointWeight at w
  change 4*q+r + (∑ i ∈ A.val, w i) = r + ∑ i ∈ A.val, (w i + q)
  simp [Finset.sum_add_distrib,A.property]
  omega

def target (w : PointWeight n) (q r : ℕ) := (∑ i, w i) + n*q + (n-8) + 2*r

/-- No combinatorial bound, SAT result or residual hypothesis is needed. -/
theorem upper (hn : 8 ≤ n) (w : PointWeight n) (q r : ℕ) (hr : r ≤ 4) :
    ∃ P : PaletteAssignment n (target w q r),
      IsWeightedColoring (weightedDemand (4*q+r) w) P := by
  obtain ⟨P,hp⟩ := base_upper hn r hr
  have h := append_stars (fun _ => r) P hp (raised w q)
  rw [raised_sum] at h
  rw [raised_demand,show target w q r = n-8+2*r+((∑ i, w i)+n*q) by unfold target; omega]
  exact h

open Sieve

theorem bad_one (hn : 8 ≤ n) (w : PointWeight n) (P : PaletteAssignment n t)
    (hp : IsWeightedColoring (weightedDemand 1 w) P)
    (ht : t ≤ colors n (∑ i, w i)) : ∃ u, Failure u := by
  let e := Fin.castLEEmb ht
  refine ⟨_,n,∑ i, w i,w,fun A => (P A).map e,hn,rfl,rfl,?_,?_⟩
  · exact fun _ _ h => (Finset.disjoint_map e).mpr (hp.2 h)
  · simp [shortfall,hp.1]

/-- A counterexample for any positive multiplicity forces one of the
explicit finite obstructions. -/
theorem obstruction (cap : BoundedCap) (hn : 8 ≤ n)
    (w : PointWeight n) (q r : ℕ) (hr : 1 ≤ r) (P : PaletteAssignment n t)
    (hp : IsWeightedColoring (weightedDemand (4*q+r) w) P) (ht : t < target w q r) :
    LowGap ∨ DoubleGap := by
  rw [raised_demand] at hp
  have he : weightedDemand r (raised w q) =
      fun A => weightedDemand 1 (raised w q) A + (r-1) := by
    funext A
    unfold weightedDemand
    omega
  rw [he] at hp
  obtain ⟨_,Q,hq⟩ := lower_many hn _ _ _ hp
  have hb := bad_one hn _ Q hq (by
    rw [raised_sum]
    unfold target at ht
    unfold colors
    omega)
  exact (finite_failure cap hb).imp_right (actual_residual cap)

def Exact (D : Vertex n → ℕ) (b : ℕ) : Prop :=
  (∃ P : PaletteAssignment n b, IsWeightedColoring D P) ∧
  ∀ t (P : PaletteAssignment n t), IsWeightedColoring D P → b ≤ t

theorem exact_of_checks (cap : BoundedCap) (lo : ¬ LowGap) (hi : ¬ DoubleGap)
    (hn : 8 ≤ n) (w : PointWeight n) (q r : ℕ) (hr : 1 ≤ r) (h4 : r ≤ 4) :
    Exact (weightedDemand (4*q+r) w) (target w q r) := by
  refine ⟨upper hn w q r h4,?_⟩
  intro t P hp
  exact le_of_not_gt fun h => (obstruction cap hn w q r hr P hp h).elim lo hi

theorem constant_of_checks (cap : BoundedCap) (lo : ¬ LowGap) (hi : ¬ DoubleGap)
    (hn : 8 ≤ n) (q r : ℕ) (hr : 1 ≤ r) (h4 : r ≤ 4) :
    Exact (n := n) (fun _ => 4*q+r) (n*q + (n-8) + 2*r) := by
  have e : weightedDemand (n := n) (4*q+r) (fun _ => 0) = fun _ => 4*q+r := by
    funext A
    simp [weightedDemand]
  rw [← e]
  simpa [target] using exact_of_checks cap lo hi hn (fun _ => 0) q r hr h4

end K4.Stahl

import K4.Weighted.Circles

namespace K4.Stahl
open Sieve
variable {n t : ℕ}

/-- For each good order and each color there is a stable vertex with
exactly that one color and no positive point weight. -/
def Private (w : PointWeight n) (P : PaletteAssignment n t) : Prop :=
  ∀ σ, Avoids σ (deficient (weightedDemand 1 w) P) → ∀ c : Fin t,
    ∃ A, Stable σ A ∧ P A = {c} ∧ ∀ i ∈ A.val, w i = 0

theorem private_of_schrijver (sch : Schrijver) (hn : 11 ≤ n) (hn' : n ≤ 36)
    (w : PointWeight n) (P : PaletteAssignment n t) (hp : Separated P)
    (ht : t = n - 6) : Private w P := by
  intro σ avoid c
  obtain ⟨g,hg⟩ := keep_complement (t := n-7) ({c} : Finset (Fin t)) (by
    rw [Finset.card_singleton]; omega)
  let Q : PaletteAssignment n (n-7) := fun A => Finset.univ.filter fun j => g j ∈ P A
  have hq : Separated Q := by
    intro A B h
    exact Finset.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp (hp h)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  obtain ⟨A,ha,he⟩ := sch hn hn' σ Q hq
  have sub : P A ⊆ {c} := by
    intro i hi
    rw [← hg]
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    have hm : j ∈ Q A := Finset.mem_filter.mpr ⟨hj,hi⟩
    rw [he] at hm
    exact Finset.notMem_empty j hm
  have cost : 1 + A.val.sum w ≤ (P A).card := by
    by_contra! h
    exact avoid A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) ha
  have card := Finset.card_le_card sub
  rw [Finset.card_singleton] at card
  refine ⟨A,ha,Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_singleton]; omega),?_⟩
  unfold PointWeight at w
  exact Finset.sum_eq_zero_iff.mp (show A.val.sum w = 0 by omega)

def SingleGap : Prop :=
  ∃ (n : ℕ) (w : PointWeight n) (P : PaletteAssignment n (n-6)),
    11 ≤ n ∧ n ≤ 32 ∧ (∑ i, w i) = 1 ∧ Separated P ∧
    (∀ c x, 1 ≤ outside P c x) ∧ shortfall (weightedDemand 1 w) P ≤ 2 ∧
    (∃ σ, Avoids σ (deficient (weightedDemand 1 w) P)) ∧ Private w P

theorem single_of_low (sch : Schrijver) (low : LowGap) : SingleGap := by
  obtain ⟨n,d,u,w,P,hn,range,hw,hu,hp,ctr,hl⟩ := low
  obtain ⟨σ,avoid⟩ := avoid_two (by omega : 4 ≤ n) _
    ((deficient_le_shortfall (weightedDemand 1 w) P).trans hl)
  unfold colors at hu
  rcases range with ⟨h0,h36⟩ | ⟨h1,h32⟩
  · have he : u = n-7 := by omega
    subst he
    obtain ⟨A,ha,he⟩ := sch hn h36 σ P hp
    have hm : A ∈ deficient (weightedDemand 1 w) P := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [he,Finset.card_empty]
      unfold weightedDemand
      omega
    exact (avoid A hm ha).elim
  · have he : u = n-6 := by omega
    subst he
    exact ⟨n,w,P,hn,h32,hw.trans h1,hp,ctr,hl,⟨σ,avoid⟩,
      private_of_schrijver sch hn (by omega) w P hp rfl⟩

/-- A single place from which to inspect the two external inputs. -/
structure ExternalFacts : Prop where
  general : BoundedCap
  stable : Schrijver

theorem exact_of_two (ext : ExternalFacts) (one : ¬ SingleGap) (two : ¬ DoubleGap)
    (hn : 8 ≤ n) (w : PointWeight n) (q r : ℕ) (hr : 1 ≤ r) (h4 : r ≤ 4) :
    Exact (weightedDemand (4*q+r) w) (target w q r) :=
  exact_of_checks ext.general (fun h => one (single_of_low ext.stable h)) two hn w q r hr h4

end K4.Stahl

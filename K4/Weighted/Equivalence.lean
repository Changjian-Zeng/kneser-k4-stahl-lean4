import K4.Weighted.Benchmark

namespace K4.Stahl
open Sieve

def Full : Prop :=
  ∀ {n : ℕ}, 8 ≤ n → ∀ (w : PointWeight n) (q r : ℕ), 1 ≤ r → r ≤ 4 →
    Exact (weightedDemand (4*q+r) w) (target w q r)

def Through (b : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ b → 8 ≤ n → ∀ (w : PointWeight n) (q r : ℕ), 1 ≤ r → r ≤ 4 →
    Exact (weightedDemand (4*q+r) w) (target w q r)

theorem prove_through {b : ℕ} (hmBound : HMto b) (ord : Ordinary b) (tests : Checks b) : Through b := by
  intro n hnb hn w q r hr h4
  refine ⟨upper hn w q r h4,?_⟩
  intro t P hp
  by_contra! ht
  rw [raised_demand] at hp
  have he : weightedDemand r (raised w q) =
      fun A => weightedDemand 1 (raised w q) A + (r-1) := by
    funext A
    unfold weightedDemand
    omega
  rw [he] at hp
  obtain ⟨_,Q,hq⟩ := lower_many hn _ _ _ hp
  let v := raised w q
  have hk : t - 2*(r-1) ≤ colors n (∑ i, v i) := by
    unfold v
    rw [raised_sum]
    unfold target at ht
    unfold colors
    omega
  let e := Fin.castLEEmb hk
  apply no_lossless hmBound ord tests
  refine ⟨_,n,v,fun A => (Q A).map e,hnb,hn,rfl,?_,?_⟩
  · exact fun _ _ h => (Finset.disjoint_map e).mpr (hq.2 h)
  · simp [shortfall,hq.1,v]

theorem full_of_tests (hmBound : FiniteHM) (sch : Schrijver) (tests : Tests) : Full := by
  intro n hn
  have ord : Ordinary n := by
    intro k _ hk hk' P hp
    obtain ⟨A,_,h⟩ := sch (by omega) hk' (Equiv.refl _) P hp
    exact ⟨A,h⟩
  exact prove_through (b := n) (fun _ => hmBound) ord (fun m _ => tests m) le_rfl hn

theorem through_eleven (h : HMto 11)
    (test : ∀ P : PaletteAssignment 11 37, ¬ IsSTupleColoring (s := 13) P) : Through 11 := by
  apply prove_through h
  · intro k hk hk'
    omega
  · intro n hn hl _
    have he : n = 11 := by omega
    subst he
    exact test

theorem through_ten (h : HMto 10) : Through 10 :=
  prove_through h (by intro k hk hl; omega) (by intro k hk hl; omega)

theorem through_nine : Through 9 :=
  prove_through (by intro k hk hl; omega) (by intro k hk hl; omega) (by intro k hk hl; omega)

theorem eleven_45 (h : HMto 11)
    (test : ∀ P : PaletteAssignment 11 37, ¬ IsSTupleColoring (s := 13) P) :
    Exact (n := 11) (fun _ => 45) 126 := by
  have r := through_eleven h test (n := 11) le_rfl (by decide) (fun _ => 0) 11 1
    (by decide) (by decide)
  have e : weightedDemand (n := 11) (4*11+1) (fun _ => 0) = fun _ => 45 := by
    funext A
    simp [weightedDemand]
  rw [e] at r
  simpa [target] using r

theorem constant_of_full (f : Full) {n : ℕ} (hn : 8 ≤ n)
    (q r : ℕ) (hr : 1 ≤ r) (h4 : r ≤ 4) :
    Exact (n := n) (fun _ => 4*q+r) (n*q + (n-8) + 2*r) := by
  have h := f hn (fun _ => 0) q r hr h4
  have e : weightedDemand (n := n) (4*q+r) (fun _ => 0) = fun _ => 4*q+r := by
    funext A
    simp [weightedDemand]
  rw [e] at h
  simpa [target] using h

theorem tests_of_full (f : Full) : Tests := by
  intro n hn _ P hp
  have h := (constant_of_full f (by omega : 8 ≤ n) (index n) 1 (by decide) (by decide)).2 _ P hp
  omega

theorem finite_equivalence (hmBound : FiniteHM) (sch : Schrijver) : Full ↔ Tests :=
  ⟨tests_of_full,full_of_tests hmBound sch⟩

theorem structural_route (ext : ExternalFacts) (one : ¬ SingleGap) (two : ¬ DoubleGap) :
    Full := fun hn w q r hr hr' => exact_of_two ext one two hn w q r hr hr'

theorem positive_multiplicity (f : Full) {n : ℕ} (hn : 8 ≤ n)
    (w : PointWeight n) (s : ℕ) (hs : 0 < s) :
    Exact (weightedDemand s w) (target w ((s-1)/4) ((s-1)%4+1)) := by
  have h := f hn w ((s-1)/4) ((s-1)%4+1) (by omega) (by omega)
  rw [show 4*((s-1)/4)+((s-1)%4+1) = s by omega] at h
  exact h

end K4.Stahl

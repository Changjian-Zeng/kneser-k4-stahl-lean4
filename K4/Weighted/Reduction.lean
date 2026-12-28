import K4.Weighted.Batch

namespace K4.Sieve

variable {n u : ℕ}

theorem tally (w : PointWeight n) (P : PaletteAssignment n u) :
    demand n (∑ i, w i) ≤ (∑ c, (colorClass P c).card) + shortfall (weightedDemand 1 w) P := by
  have ht : demand n (∑ i, w i) = ∑ A, weightedDemand 1 w A := by
    rw [weightedDemand_sum_closed]
    simp [demand,star,Nat.mul_comm]
  rw [ht,total_colorClass_card_eq_total_palette_card]
  unfold shortfall
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by omega

theorem class_bound (P : PaletteAssignment n u) (H : Finset (Fin u)) (k : ℕ)
    (h : ∀ c ∈ H, (colorClass P c).card ≤ k) :
    ∑ c ∈ H, (colorClass P c).card ≤ H.card * k := by
  simpa using Finset.sum_le_sum h

theorem first_of_classes {d : ℕ} (w : PointWeight n) (P : PaletteAssignment n u)
    (H : Finset (Fin u)) (hw : ∑ i, w i = d) (hu : u = colors n d)
    (hH : ∀ c ∈ H, (colorClass P c).card ≤ hm n)
    (hG : ∀ c ∈ Hᶜ, (colorClass P c).card ≤ general n)
    (hl : shortfall (weightedDemand 1 w) P ≤ delta d) : first n d H.card := by
  have h := tally w P
  rw [hw, ← Finset.sum_add_sum_compl H] at h
  have hg := class_bound P _ _ hG
  rw [Finset.card_compl, Fintype.card_fin] at hg
  have hh := class_bound P _ _ hH
  unfold first
  rw [← hu]
  omega

/-- The B bound is required for the non-HM classes after restriction.
This is an explicit hypothesis, including the possibility of new centers. -/
def RestrictedBound (P : PaletteAssignment n u) (H : Finset (Fin u)) : Prop :=
  ∀ {m : ℕ}, 9 ≤ m → ∀ (e : Fin m ↪ Fin n) (g : Fin (u-H.card) ↪ Fin u),
    removed g = H → ∀ c, (colorClass (restrictPalette P e g) c).card ≤ general m

theorem cannot_reach_eight {d : ℕ} (w : PointWeight n) (P : PaletteAssignment n u)
    (hp : Separated P) (H : Finset (Fin u)) (z : Fin u → Fin n)
    (hn : 9 ≤ n) (hw : ∑ i, w i = d) (hu : u = colors n d)
    (near : ∀ c ∈ H, exceptions P z c ≤ 1)
    (hl : shortfall (weightedDemand 1 w) P ≤ delta d)
    (hcut : d ≤ 5) (hsize : n ≤ 28) : over w z H < n - 8 := by
  by_contra! h
  obtain ⟨I,hI,hk⟩ := stop_at w z _ H h
  obtain ⟨e,g,v,_,hv,hsep,hs⟩ := batch (m := 8) w z P hp I (fun c hc => near c (hI hc))
    (by omega) (by omega)
  have hpaid := paid_le w z I
  unfold over at hk
  unfold colors at hu
  have h8 := eight v (restrictPalette P e g) (by omega) hsep
  unfold delta at hl
  split at hl <;> omega

/-- A surviving small instance is an actual restriction of the original palette. -/
def TwoResidual (P : PaletteAssignment n u) (H : Finset (Fin u)) : Prop :=
  ∃ (m : ℕ) (e : Fin m ↪ Fin n) (g : Fin (u-H.card) ↪ Fin u) (v : PointWeight m),
    12 ≤ m ∧ m ≤ 15 ∧ u-H.card = m-5 ∧ removed g = H ∧
    (∑ i, v i) = 2 ∧ Separated (restrictPalette P e g) ∧
    shortfall (weightedDemand 1 v) (restrictPalette P e g) ≤ 29-m

set_option maxHeartbeats 1000000 in
/-- Section 7 after the centered cases have been discharged. The input
bounds and the zero-payment condition for d ≤ 3 remain explicit. -/
theorem reduce {d : ℕ} (w : PointWeight n) (P : PaletteAssignment n u)
    (hp : Separated P) (H : Finset (Fin u)) (z : Fin u → Fin n)
    (hn : 9 ≤ n) (hd : 2 ≤ d) (hw : ∑ i, w i = d) (hu : u = colors n d)
    (near : ∀ c ∈ H, exceptions P z c ≤ 1)
    (hH : ∀ c ∈ H, (colorClass P c).card ≤ hm n)
    (hG : ∀ c ∈ Hᶜ, (colorClass P c).card ≤ general n)
    (hR : RestrictedBound P H)
    (small : d ≤ 3 → paid w z H = 0)
    (hl : shortfall (weightedDemand 1 w) P ≤ delta d) :
    d = 2 ∧ TwoResidual P H := by
  have h1 := first_of_classes w P H hw hu hH hG hl
  have hh : H.card ≤ colors n d := by
    rw [← hu]
    simpa using Finset.card_le_univ H
  have hc := cutoff hn hd (first_coarse hn hh h1)
  have h8 := cannot_reach_eight w P hp H z hn hw hu near hl (by omega) (by omega)
  have hr := paid_le w z H
  have hhn : H.card ≤ n := by unfold colors at hh; omega
  let m := n - H.card + paid w z H
  have hm : 9 ≤ m := by unfold over at h8; unfold m; omega
  obtain ⟨e,g,v,hg,hv,hsep,hs⟩ := batch (m := m) w z P hp H near (by omega)
    (by unfold over m; omega)
  have h2 : second n d H.card (paid w z H) := by
    have hb := class_bound (restrictPalette P e g) Finset.univ (general m)
      (fun c _ => hR hm e g hg c)
    rw [Finset.card_univ,Fintype.card_fin] at hb
    have ht := tally v (restrictPalette P e g)
    rw [show (∑ i, v i) = d - paid w z H by omega] at ht
    unfold second
    rw [← hu, Nat.add_assoc]
    exact ht.trans (Nat.add_le_add hb (by omega))
  have surv := final_table hn hd hh (by omega) hr small hm h1 h2
  rcases surv with ⟨hd2,hp0,hlo,hhi,hbudget⟩ | ⟨hd4,hp4,hlo,hhi,hcard,_⟩
  · refine ⟨hd2,m,e,g,v,hlo,hhi,?_,hg,by omega,hsep,?_⟩
    · unfold colors at hu
      unfold m
      omega
    · unfold m
      omega
  · have paidAll : ∀ i, w i ≤ load z H i := by
      have hr0 := total_rest w z H
      intro i
      have hlow := Finset.single_le_sum (f := rest w z H)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold rest at hlow hr0
      omega
    have h4 := terminal_four w P hp H z (by omega) (by omega) hhi
      (by unfold colors at hu; omega) hcard paidAll near
    simp [delta,hd4] at hl
    omega

end K4.Sieve

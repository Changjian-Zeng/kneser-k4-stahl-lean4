import K4.Weighted.Peel

namespace K4.Sieve

def allowance (d : ℕ) := if d ≤ 1 then 2 else delta d

def Failure (u : ℕ) : Prop :=
  ∃ (n d : ℕ) (w : PointWeight n) (P : PaletteAssignment n u),
    8 ≤ n ∧ (∑ i, w i) = d ∧ u = colors n d ∧ Separated P ∧
    shortfall (weightedDemand 1 w) P ≤ allowance d

variable {n u d : ℕ}

theorem minimal_peel (w : PointWeight n) (P : PaletteAssignment n u)
    (hn : 9 ≤ n) (hw : (∑ i, w i) = d) (hu : u = colors n d)
    (hp : Separated P) (hl : shortfall (weightedDemand 1 w) P ≤ allowance d)
    (mini : ∀ t < u, ¬ Failure t) (c : Fin u) (x : Fin n) :
    1 ≤ outside P c x ∧ (2 ≤ d → d ≤ 3 → outside P c x ≤ 1 → w x = 0) := by
  by_contra! h
  obtain ⟨m,v,Q,sep,cost,branch⟩ := peel w P hp c x
  unfold colors at hu
  apply mini (u-1) (by omega)
  refine ⟨m,∑ i, v i,v,Q,by omega,rfl,?_,sep,?_⟩
  · unfold colors
    omega
  · unfold allowance delta at hl ⊢
    split at hl <;> split <;> try omega
    all_goals split_ifs at * <;> omega

theorem zero_paid (w : PointWeight n) (z : Fin u → Fin n) (H : Finset (Fin u))
    (h : ∀ c ∈ H, w (z c) = 0) : paid w z H = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  have he : H.filter (fun c => z c = i) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro c hc ha
    exact hi (ha ▸ h c hc)
  simp [load,he]

set_option maxHeartbeats 600000 in
theorem low_cutoff (hd : d ≤ 1) (hc : demand n d ≤ colors n d * hm n + 2) :
    (d = 0 ∧ n ≤ 36) ∨ (d = 1 ∧ n ≤ 32) := by
  have he : star n + 1 = hm n + (n-5).choose 3 := by
    have hl : (n-5).choose 3 ≤ star n := Nat.choose_le_choose _ (by omega)
    unfold hm
    omega
  have h : p4 n + 4*d*p3 (n-1) + 4*colors n d*p3 (n-5) ≤
      4*colors n d*(p3 (n-1)+6) + 48 := by
    rw [p4_eq,p3_eq,p3_eq]
    change 24 * n.choose 4 + 4*d*(6*star n) + 4*colors n d*(6*(n-5).choose 3) ≤
      4*colors n d*(6*star n + 6) + 48
    calc
      _ = 24 * demand n d + 24 * colors n d * (n-5).choose 3 := by unfold demand; ring
      _ ≤ 24 * (colors n d * hm n + 2) + 24 * colors n d * (n-5).choose 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
      _ = 24 * colors n d * (hm n + (n-5).choose 3) + 48 := by ring
      _ = _ := by rw [← he]; ring
  by_contra hh
  have split : (d = 0 ∧ 37 ≤ n) ∨ (d = 1 ∧ 33 ≤ n) := by omega
  clear hh hc he
  rcases split with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  all_goals
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hx
    unfold p4 p3 colors at h
    simp [Nat.add_comm _ x, Nat.add_sub_assoc] at h
    ring_nf at h
    omega

theorem ten_low (w : PointWeight 10) (P : PaletteAssignment 10 u)
    (hd : d ≤ 1) (hw : (∑ i, w i) = d) (hu : u = colors 10 d)
    (hp : Separated P) : 11 ≤ shortfall (weightedDemand 1 w) P := by
  unfold colors at hu
  by_cases h : d = 0
  · have hu3 : u = 3 := by omega
    subst hu3
    refine (Ten.three_shortfall P hp).trans ?_
    unfold shortfall weightedDemand
    exact Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right (Nat.le_add_right _ _) _
  · have hu4 : u = 4 := by omega
    subst hu4
    exact Ten.four_shortfall w (by omega) P hp

end K4.Sieve

import K4.Weighted.Single

namespace K4.Stahl
open Sieve
variable {n t : ℕ}

/-- A lossless coloring can discard surplus colors independently. -/
theorem trim_surplus (D : Vertex n → ℕ) (P : PaletteAssignment n t)
    (hp : Separated P) (hl : shortfall D P = 0) :
    ∃ Q : PaletteAssignment n t, IsWeightedColoring D Q := by
  have enough (A : Vertex n) : D A ≤ (P A).card :=
    Nat.sub_eq_zero_iff_le.mp (Finset.sum_eq_zero_iff.mp hl A (Finset.mem_univ _))
  obtain ⟨Q,hq⟩ := Classical.axiomOfChoice (fun A => Finset.exists_subset_card_eq (enough A))
  exact ⟨Q,fun A => (hq A).2,fun A B h => (hp h).mono (hq A).1 (hq B).1⟩

/-- Uniformize a point-weight demand without changing the ground set. -/
theorem complete_stars (q : ℕ) (w : PointWeight n) (hw : ∀ i, w i ≤ q)
    (P : PaletteAssignment n t) (hp : IsWeightedColoring (weightedDemand 1 w) P) :
    ∃ Q : PaletteAssignment n (t + (n*q - ∑ i, w i)), IsSTupleColoring (s := 4*q+1) Q := by
  unfold PointWeight at w
  let v : Fin n → ℕ := fun i => q - w i
  have fill (S : Finset (Fin n)) : S.sum w + S.sum v = S.card * q := by
    change (∑ i ∈ S, w i) + (∑ i ∈ S, v i) = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_const_nat fun i _ => Nat.add_sub_of_le (hw i)
  have total := fill Finset.univ
  rw [Finset.card_fin] at total
  have hv : (∑ i, v i) = n*q - ∑ i, w i := by
    change (∑ i, w i) + (∑ i, v i) = n*q at total
    omega
  rw [← hv]
  obtain ⟨Q,hq⟩ := append_stars _ _ hp v
  refine ⟨Q,?_,hq.2⟩
  intro A
  have hf := fill A.val
  rw [A.property] at hf
  rw [hq.1]
  change 1 + A.val.sum w + A.val.sum v = 4*q+1
  rw [Nat.add_assoc,hf,Nat.add_comm]

/-- The alternative route only calls the ordinary Hilton–Milner inequality. -/
def FiniteHM : Prop :=
  ∀ {k : ℕ}, 10 ≤ k → k ≤ 182 → ∀ F : ColorFamily k, IsIntersecting F →
    (∀ x, 1 ≤ (F.filter fun A => x ∉ A.val).card) → F.card ≤ hm k

theorem hm_of_cap (cap : BoundedCap) : FiniteHM := by
  intro k hk hk' F hi hn
  by_cases hg : Shape.General F
  · exact (cap (by omega) hk' F hi hg).trans (general_le k (by omega))
  · unfold Shape.General at hg
    push Not at hg
    obtain ⟨x,hx⟩ := hg
    exact one_exception F hi x (by have := hn x; omega)

/-- Maximum total point weight allowed by the elementary capacity test. -/
def index (n : ℕ) : ℕ :=
  if n ≤ 11 then 3 else if n = 12 then 4 else if n ≤ 15 then 5
  else if n ≤ 20 then 4 else if n ≤ 24 then 3 else if n ≤ 28 then 2 else 1

def Tests : Prop := ∀ n, 11 ≤ n → n ≤ 32 →
    ∀ (P : PaletteAssignment n (n * index n + (n-7))),
      ¬ IsSTupleColoring (s := 4*index n+1) P

def HMto (b : ℕ) : Prop :=
  ∀ {k : ℕ}, k ≤ b → 10 ≤ k → k ≤ 182 → ∀ F : ColorFamily k, IsIntersecting F →
    (∀ x, 1 ≤ (F.filter fun A => x ∉ A.val).card) → F.card ≤ hm k

def Ordinary (b : ℕ) : Prop :=
  ∀ {k : ℕ}, k ≤ b → 33 ≤ k → k ≤ 36 → ∀ P : PaletteAssignment k (k-7),
    Separated P → ∃ A, P A = ∅

def Checks (b : ℕ) : Prop := ∀ n, n ≤ b → 11 ≤ n → n ≤ 32 →
    ∀ (P : PaletteAssignment n (n * index n + (n-7))),
      ¬ IsSTupleColoring (s := 4*index n+1) P

def Lossless (b t : ℕ) : Prop :=
  ∃ (n : ℕ) (w : PointWeight n) (P : PaletteAssignment n t),
    n ≤ b ∧ 8 ≤ n ∧ t = colors n (∑ i, w i) ∧ Separated P ∧ shortfall (weightedDemand 1 w) P = 0

theorem exact_range {d : ℕ} (hn : 10 ≤ n) (hd : 2 ≤ d)
    (h : demand n d ≤ colors n d * hm n) :
    11 ≤ n ∧ n ≤ 32 ∧ d ≤ index n := by
  have hcut := cutoff (by omega : 9 ≤ n) hd (h.trans (Nat.le_add_right _ _))
  have hx : n = 10 → False := by
    rintro rfl
    change 210 + d * 84 ≤ (3+d)*75 at h
    omega
  have hy : n = 11 → d ≤ 3 := by
    rintro rfl
    change 330 + d * 120 ≤ (4+d)*101 at h
    omega
  have hz : n = 12 → d ≤ 4 := by
    rintro rfl
    change 495 + d * 165 ≤ (5+d)*131 at h
    omega
  have hx' : n ≠ 10 := hx
  have hy' : n ≠ 11 ∨ d ≤ 3 := or_iff_not_imp_left.mpr (fun h => hy (not_not.mp h))
  have hz' : n ≠ 12 ∨ d ≤ 4 := or_iff_not_imp_left.mpr (fun h => hz (not_not.mp h))
  unfold index
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem no_lossless {b : ℕ} (hmBound : HMto b) (ord : Ordinary b) (tests : Checks b) :
    ¬ ∃ t, Lossless b t := by
  classical
  intro bad
  let u := Nat.find bad
  have mini : ∀ t < u, ¬ Lossless b t := fun _ h => Nat.find_min bad h
  have hf : Lossless b u := Nat.find_spec bad
  obtain ⟨n,w,P,hnb,hn,hu,hp,hl⟩ := hf
  let d := ∑ i, w i
  have hc : u = n - 7 + d := hu
  have hn10 : 10 ≤ n := by
    by_contra h
    rcases (show n = 8 ∨ n = 9 by omega) with rfl | rfl
    · have := eight w P (by unfold colors at hu; omega) hp
      omega
    · have := nine w P (by unfold colors at hu; omega) hp
      omega
  have centerless (c : Fin u) (x : Fin n) : 1 ≤ outside P c x := by
    by_contra! h
    obtain ⟨m,v,Q,sep,cost,branch⟩ := peel w P hp c x
    apply mini (u-1) (by omega)
    refine ⟨m,v,Q,by omega,by omega,?_,sep,by omega⟩
    unfold colors at *
    omega
  have ht := tally w P
  rw [hl,Nat.add_zero] at ht
  have total {k : ℕ} (hb : ∀ c, (colorClass P c).card ≤ k) :
      demand n d ≤ colors n d * k := by
    have he := class_bound P Finset.univ k (fun c _ => hb c)
    rw [Finset.card_univ,Fintype.card_fin] at he
    rw [show colors n d = u from hu.symm]
    exact ht.trans he
  have h182 := coarse_limit ((total (fun c => coarse_no_center _
    (colorClass_isIntersecting _ hp c) (centerless c))).trans (Nat.le_add_right _ 2))
  have hhm := total (fun c => hmBound hnb hn10 h182 _ (colorClass_isIntersecting _ hp c) (centerless c))
  have range : 11 ≤ n ∧ n ≤ 32 ∧ d ≤ index n := by
    by_cases hd : d ≤ 1
    · have hn11 : 11 ≤ n := by
        by_contra h
        have he : n = 10 := by omega
        subst he
        have := ten_low w P hd rfl hu hp
        omega
      rcases low_cutoff hd (hhm.trans (Nat.le_add_right _ 2)) with ⟨h0,h36⟩ | ⟨_,h32⟩
      · by_cases h32 : n ≤ 32
        · exact ⟨hn11,h32,by unfold index; split_ifs <;> omega⟩
        have he : u = n-7 := by omega
        clear_value u
        subst he
        obtain ⟨A,hA⟩ := ord hnb (by omega) h36 P hp
        have hv := Finset.sum_eq_zero_iff.mp hl A (Finset.mem_univ _)
        simp [hA,weightedDemand] at hv
      · exact ⟨hn11,h32,by unfold index; split_ifs <;> omega⟩
    · exact exact_range hn10 (by omega) hhm
  obtain ⟨Q,hq⟩ := trim_surplus _ _ hp hl
  have hw (i : Fin n) : w i ≤ d :=
    Finset.single_le_sum (f := fun j => w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have he : d ≤ n * index n := range.2.2.trans (Nat.le_mul_of_pos_left _ (by omega))
  have ex := complete_stars (index n) w (fun i => (hw i).trans range.2.2) Q hq
  have ec : u + (n * index n - ∑ i, w i) = n * index n + (n-7) := by
    change u + (n * index n - d) = _
    omega
  rw [ec] at ex
  obtain ⟨R,hr⟩ := ex
  exact tests n hnb range.1 range.2.1 R hr

end K4.Stahl

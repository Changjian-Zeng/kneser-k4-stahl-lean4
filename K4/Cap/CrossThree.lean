import K4.Weighted.Sieve

namespace K4.Cap

/-!
# Elementary Three-Uniform & Two-Uniform Counting Bounds for `GlobalBound`

Purely elementary finite-set and binomial inequalities on `m ≥ 14` (resp. `k ≥ 16`) points
used in the shifting induction for `K4.Shape.GlobalBound`:
1. Exact binomial identities and polynomial inequalities (`m ≥ 14`, `k ≥ 16`);
2. Cross-intersecting 3-family bounds:
   - `cross_three_one_overlap_bound` (`2 ≤ |𝒮|, 2 ≤ |𝒯|, |𝒮 ∩ 𝒯| ≤ 1 ⟹ |𝒮| + |𝒯| ≤ 2 * C(m-1, 2)`),
   - `cross_three_disjoint_bound` (`1 ≤ |𝒮|, 1 ≤ |𝒯|, Disjoint 𝒮 𝒯 ⟹ |𝒮| + |𝒯| ≤ C(m, 3) - C(m-3, 3)`);
3. Left-shifted intersecting 3-family bound (`shifted_three_link_bound`) for the link of the
   last vertex in a fully left-shifted general 4-family.
-/

/-! ## Section 1: Binomial Identities and Polynomial Bounds -/

theorem p2_eq (n : ℕ) : n * (n - 1) = 2 * n.choose 2 := by
  conv_rhs =>
    rw [show 2 * n.choose 2 = Nat.factorial 2 * n.choose 2 from rfl,
      ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial]
  ring

private theorem p3_add (a x : ℕ) (ha : 2 ≤ a) :
    6 * (a + x).choose 3 = (a + x) * ((a - 1) + x) * ((a - 2) + x) := by
  rw [← K4.Sieve.p3_eq]
  unfold K4.Sieve.p3
  rw [show a + x - 1 = a - 1 + x by omega, show a + x - 2 = a - 2 + x by omega]

private theorem p2_add (a x : ℕ) (ha : 1 ≤ a) :
    2 * (a + x).choose 2 = (a + x) * ((a - 1) + x) := by
  rw [← p2_eq]
  rw [show a + x - 1 = a - 1 + x by omega]

theorem b1_binom_ident {k : ℕ} (hk : 16 ≤ k) :
    1 + ((k - 2).choose 3 - (k - 5).choose 3) + ((k - 2).choose 2 - (k - 6).choose 2) =
      K4.Sieve.general k - 1 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hle3a : (11 + x).choose 3 ≤ (14 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  have hle2 : (10 + x).choose 2 ≤ (14 + x).choose 2 := Nat.choose_le_choose _ (by omega)
  have hle3b : (12 + x).choose 3 ≤ (15 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  unfold K4.Sieve.general K4.Sieve.star
  rw [show 16 + x - 2 = 14 + x by omega, show 16 + x - 5 = 11 + x by omega,
    show 16 + x - 6 = 10 + x by omega, show 16 + x - 1 = 15 + x by omega,
    show 16 + x - 4 = 12 + x by omega]
  have h6 :
      6 * (1 + (14 + x).choose 3 + (14 + x).choose 2 + (12 + x).choose 3 + 1) =
        6 * ((15 + x).choose 3 + (12 + x) + (11 + x).choose 3 + (10 + x).choose 2) := by
    have f1 : 6 * (14 + x).choose 3 = (14 + x) * (13 + x) * (12 + x) := p3_add 14 x (by decide)
    have f2 : 6 * (11 + x).choose 3 = (11 + x) * (10 + x) * (9 + x) := p3_add 11 x (by decide)
    have f3 : 6 * (15 + x).choose 3 = (15 + x) * (14 + x) * (13 + x) := p3_add 15 x (by decide)
    have f4 : 6 * (12 + x).choose 3 = (12 + x) * (11 + x) * (10 + x) := p3_add 12 x (by decide)
    have f5 : 2 * (14 + x).choose 2 = (14 + x) * (13 + x) := p2_add 14 x (by decide)
    have f6 : 2 * (10 + x).choose 2 = (10 + x) * (9 + x) := p2_add 10 x (by decide)
    calc
      6 * (1 + (14 + x).choose 3 + (14 + x).choose 2 + (12 + x).choose 3 + 1)
          = 12 + 6 * (14 + x).choose 3 + 3 * (2 * (14 + x).choose 2) +
              6 * (12 + x).choose 3 := by ring
      _ = 12 + (14 + x) * (13 + x) * (12 + x) + 3 * ((14 + x) * (13 + x)) +
            (12 + x) * (11 + x) * (10 + x) := by rw [f1, f5, f4]
      _ = (15 + x) * (14 + x) * (13 + x) + 6 * (12 + x) +
            (11 + x) * (10 + x) * (9 + x) + 3 * ((10 + x) * (9 + x)) := by ring
      _ = 6 * (15 + x).choose 3 + 6 * (12 + x) +
            6 * (11 + x).choose 3 + 3 * (2 * (10 + x).choose 2) := by rw [f3, f2, f6]
      _ = 6 * ((15 + x).choose 3 + (12 + x) + (11 + x).choose 3 + (10 + x).choose 2) := by ring
  omega

theorem b1_two_le_ident {m : ℕ} (hm : 14 ≤ m) :
    2 * (m - 1).choose 2 ≤ m.choose 3 - (m - 3).choose 3 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hle : (11 + x).choose 3 ≤ (14 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  rw [show 14 + x - 1 = 13 + x by omega, show 14 + x - 3 = 11 + x by omega]
  have f1 : 6 * (14 + x).choose 3 = (14 + x) * (13 + x) * (12 + x) := p3_add 14 x (by decide)
  have f2 : 6 * (11 + x).choose 3 = (11 + x) * (10 + x) * (9 + x) := p3_add 11 x (by decide)
  have f3 : 2 * (13 + x).choose 2 = (13 + x) * (12 + x) := p2_add 13 x (by decide)
  have h6 : 6 * (2 * (13 + x).choose 2 + (11 + x).choose 3) ≤ 6 * (14 + x).choose 3 := by
    calc
      6 * (2 * (13 + x).choose 2 + (11 + x).choose 3)
          = 6 * (2 * (13 + x).choose 2) + 6 * (11 + x).choose 3 := by ring
      _ = 6 * ((13 + x) * (12 + x)) + (11 + x) * (10 + x) * (9 + x) := by rw [f3, f2]
      _ ≤ 6 * ((13 + x) * (12 + x)) + (11 + x) * (10 + x) * (9 + x) +
            (258 + 57 * x + 3 * x ^ 2) := Nat.le_add_right _ _
      _ = (14 + x) * (13 + x) * (12 + x) := by ring
      _ = 6 * (14 + x).choose 3 := f1.symm
  omega

theorem b2_binom_ident {k : ℕ} (hk : 16 ≤ k) :
    (k - 2).choose 2 + 2 * (k - 3).choose 2 = K4.Sieve.general k := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hle : (12 + x).choose 3 ≤ (15 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  unfold K4.Sieve.general K4.Sieve.star
  rw [show 16 + x - 2 = 14 + x by omega, show 16 + x - 3 = 13 + x by omega,
    show 16 + x - 1 = 15 + x by omega, show 16 + x - 4 = 12 + x by omega]
  have f1 : 6 * (15 + x).choose 3 = (15 + x) * (14 + x) * (13 + x) := p3_add 15 x (by decide)
  have f2 : 6 * (12 + x).choose 3 = (12 + x) * (11 + x) * (10 + x) := p3_add 12 x (by decide)
  have f3 : 2 * (14 + x).choose 2 = (14 + x) * (13 + x) := p2_add 14 x (by decide)
  have f4 : 2 * (13 + x).choose 2 = (13 + x) * (12 + x) := p2_add 13 x (by decide)
  have h6 :
      6 * ((14 + x).choose 2 + 2 * (13 + x).choose 2 + (12 + x).choose 3) =
        6 * ((15 + x).choose 3 + (12 + x)) := by
    calc
      6 * ((14 + x).choose 2 + 2 * (13 + x).choose 2 + (12 + x).choose 3)
          = 3 * (2 * (14 + x).choose 2) + 6 * (2 * (13 + x).choose 2) +
              6 * (12 + x).choose 3 := by ring
      _ = 3 * ((14 + x) * (13 + x)) + 6 * ((13 + x) * (12 + x)) +
            (12 + x) * (11 + x) * (10 + x) := by rw [f3, f4, f2]
      _ = (15 + x) * (14 + x) * (13 + x) + 6 * (12 + x) := by ring
      _ = 6 * (15 + x).choose 3 + 6 * (12 + x) := by rw [f1]
      _ = 6 * ((15 + x).choose 3 + (12 + x)) := by ring
  omega

theorem case_c_binom_ident {k : ℕ} (hk : 16 ≤ k) :
    K4.Sieve.general (k - 1) + ((k - 2).choose 2 - (k - 5).choose 2 + 1) =
      K4.Sieve.general k := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hle1 : (11 + x).choose 3 ≤ (14 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  have hle2 : (11 + x).choose 2 ≤ (14 + x).choose 2 := Nat.choose_le_choose _ (by omega)
  have hle3 : (12 + x).choose 3 ≤ (15 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  unfold K4.Sieve.general K4.Sieve.star
  rw [show 16 + x - 1 - 1 = 14 + x by omega, show 16 + x - 1 - 4 = 11 + x by omega,
    show 16 + x - 2 = 14 + x by omega, show 16 + x - 5 = 11 + x by omega,
    show 16 + x - 1 = 15 + x by omega, show 16 + x - 4 = 12 + x by omega]
  have f1 : 6 * (14 + x).choose 3 = (14 + x) * (13 + x) * (12 + x) := p3_add 14 x (by decide)
  have f2 : 6 * (11 + x).choose 3 = (11 + x) * (10 + x) * (9 + x) := p3_add 11 x (by decide)
  have f3 : 6 * (15 + x).choose 3 = (15 + x) * (14 + x) * (13 + x) := p3_add 15 x (by decide)
  have f4 : 6 * (12 + x).choose 3 = (12 + x) * (11 + x) * (10 + x) := p3_add 12 x (by decide)
  have f5 : 2 * (14 + x).choose 2 = (14 + x) * (13 + x) := p2_add 14 x (by decide)
  have f6 : 2 * (11 + x).choose 2 = (11 + x) * (10 + x) := p2_add 11 x (by decide)
  have h6 :
      6 * ((14 + x).choose 3 + (11 + x) + (14 + x).choose 2 + 1 + (12 + x).choose 3) =
        6 * ((15 + x).choose 3 + (12 + x) + (11 + x).choose 3 + (11 + x).choose 2) := by
    calc
      6 * ((14 + x).choose 3 + (11 + x) + (14 + x).choose 2 + 1 + (12 + x).choose 3)
          = 6 * (14 + x).choose 3 + 6 * (11 + x) + 3 * (2 * (14 + x).choose 2) + 6 +
              6 * (12 + x).choose 3 := by ring
      _ = (14 + x) * (13 + x) * (12 + x) + 6 * (11 + x) + 3 * ((14 + x) * (13 + x)) + 6 +
            (12 + x) * (11 + x) * (10 + x) := by rw [f1, f5, f4]
      _ = (15 + x) * (14 + x) * (13 + x) + 6 * (12 + x) +
            (11 + x) * (10 + x) * (9 + x) + 3 * ((11 + x) * (10 + x)) := by ring
      _ = 6 * (15 + x).choose 3 + 6 * (12 + x) +
            6 * (11 + x).choose 3 + 3 * (2 * (11 + x).choose 2) := by rw [f3, f2, f6]
      _ = 6 * ((15 + x).choose 3 + (12 + x) + (11 + x).choose 3 + (11 + x).choose 2) := by ring
  omega

private theorem common_core_ident {m : ℕ} (hm : 14 ≤ m) :
    (m.choose 3 - (m - 2).choose 3 + 1) + (m - 4) ≤ 2 * (m - 1).choose 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hle : (12 + x).choose 3 ≤ (14 + x).choose 3 := Nat.choose_le_choose _ (by omega)
  rw [show 14 + x - 2 = 12 + x by omega, show 14 + x - 4 = 10 + x by omega,
    show 14 + x - 1 = 13 + x by omega]
  have f1 : 6 * (14 + x).choose 3 = (14 + x) * (13 + x) * (12 + x) := p3_add 14 x (by decide)
  have f2 : 6 * (12 + x).choose 3 = (12 + x) * (11 + x) * (10 + x) := p3_add 12 x (by decide)
  have f3 : 2 * (13 + x).choose 2 = (13 + x) * (12 + x) := p2_add 13 x (by decide)
  have h6 :
      6 * ((14 + x).choose 3 + 1 + (10 + x)) ≤
        6 * (2 * (13 + x).choose 2 + (12 + x).choose 3) := by
    calc
      6 * ((14 + x).choose 3 + 1 + (10 + x))
          = 6 * (14 + x).choose 3 + 6 * (11 + x) := by ring
      _ = (14 + x) * (13 + x) * (12 + x) + 6 * (11 + x) := by rw [f1]
      _ ≤ (14 + x) * (13 + x) * (12 + x) + 6 * (11 + x) + 6 := Nat.le_add_right _ _
      _ = 6 * ((13 + x) * (12 + x)) + (12 + x) * (11 + x) * (10 + x) := by ring
      _ = 6 * (2 * (13 + x).choose 2) + 6 * (12 + x).choose 3 := by rw [f3, f2]
      _ = 6 * (2 * (13 + x).choose 2 + (12 + x).choose 3) := by ring
  omega

private theorem choose2_lower_linear {m : ℕ} (hm : 14 ≤ m) :
    7 * m - 21 ≤ (m - 1).choose 2 ∧
    6 * (m - 2) + 3 ≤ (m - 1).choose 2 ∧
    27 ≤ (m - 1).choose 2 ∧
    4 * (m - 3) ≤ (m - 4).choose 2 ∧
    9 * (m - 2) + 2 ≤ 2 * (m - 1).choose 2 ∧
    (m - 1).choose 2 + 4 * (m - 3) + 2 ≤ 2 * (m - 1).choose 2 ∧
    (m - 1).choose 2 + 1 + 4 * (m - 3) ≤ 2 * (m - 1).choose 2 ∧
    (m - 1).choose 2 + 3 * (m - 3) + 3 ≤ 2 * (m - 1).choose 2 ∧
    (m - 1).choose 2 + 1 ≤ 2 * (m - 1).choose 2 ∧
    6 * (m - 2) ≤ 2 * (m - 1).choose 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e1 : 2 * (13 + x).choose 2 = (13 + x) * (12 + x) := p2_add 13 x (by decide)
  have e2 : 2 * (10 + x).choose 2 = (10 + x) * (9 + x) := p2_add 10 x (by decide)
  have h_c13 : 78 + 12 * x ≤ (13 + x).choose 2 := by
    have h2 : 2 * (78 + 12 * x) ≤ 2 * (13 + x).choose 2 := by
      calc
        2 * (78 + 12 * x) ≤ 2 * (78 + 12 * x) + (x + x ^ 2) := Nat.le_add_right _ _
        _ = (13 + x) * (12 + x) := by ring
        _ = 2 * (13 + x).choose 2 := e1.symm
    omega
  have h_c10 : 45 + 9 * x ≤ (10 + x).choose 2 := by
    have h2 : 2 * (45 + 9 * x) ≤ 2 * (10 + x).choose 2 := by
      calc
        2 * (45 + 9 * x) ≤ 2 * (45 + 9 * x) + (x + x ^ 2) := Nat.le_add_right _ _
        _ = (10 + x) * (9 + x) := by ring
        _ = 2 * (10 + x).choose 2 := e2.symm
    omega
  rw [show 14 + x - 1 = 13 + x by omega, show 14 + x - 2 = 12 + x by omega,
    show 14 + x - 3 = 11 + x by omega, show 14 + x - 4 = 10 + x by omega]
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-! ## Section 2: Basic Pair-Covering and Hitting Primitives on `Fin k` -/

theorem three_containing_pair_card {k : ℕ} (W P : Finset (Fin k))
    (hPW : P ⊆ W) (hP : P.card = 2) :
    ((W.powersetCard 3).filter fun S => P ⊆ S).card ≤ W.card - 2 := by
  have hle : ((W.powersetCard 3).filter fun S => P ⊆ S).card ≤
      ((W \ P).powersetCard 1).card := by
    apply Finset.card_le_card_of_injOn (fun S => S \ P)
    · intro S hS
      obtain ⟨hS3, hPS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSW, hSc⟩ := Finset.mem_powersetCard.mp hS3
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSW (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset hPS, hSc, hP]
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have h1 : P ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : P ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hPW, hP, Nat.choose_one_right] at hle
  exact hle

theorem pair_cover_three_bound {k : ℕ} (W : Finset (Fin k))
    (ℱ : Finset (Finset (Fin k))) (Pairs : Finset (Finset (Fin k)))
    (hℱ : ℱ ⊆ W.powersetCard 3) (hPairs : Pairs ⊆ W.powersetCard 2)
    (hcov : ∀ S ∈ ℱ, ∃ P ∈ Pairs, P ⊆ S) :
    ℱ.card ≤ Pairs.card * (W.card - 2) := by
  let G : Finset (Fin k) → Finset (Finset (Fin k)) :=
    fun P => (W.powersetCard 3).filter fun S => P ⊆ S
  have hsub : ℱ ⊆ Pairs.biUnion G := by
    intro S hS
    obtain ⟨P, hP, hPS⟩ := hcov S hS
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hℱ hS, hPS⟩⟩
  have hloc : ∀ P ∈ Pairs, (G P).card ≤ W.card - 2 := by
    intro P hP
    obtain ⟨hPW, hPc⟩ := Finset.mem_powersetCard.mp (hPairs hP)
    exact three_containing_pair_card W P hPW hPc
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul Pairs G _ hloc)

theorem hit_two_disjoint_three_bound {k : ℕ} (W A B : Finset (Fin k))
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hAB : Disjoint A B)
    (ℱ : Finset (Finset (Fin k))) (hℱ : ℱ ⊆ W.powersetCard 3)
    (hhit : ∀ S ∈ ℱ, ¬ Disjoint S A ∧ ¬ Disjoint S B) :
    ℱ.card ≤ (A.card * B.card) * (W.card - 2) := by
  let Pairs : Finset (Finset (Fin k)) := (A ×ˢ B).image fun p => ({p.1, p.2} : Finset (Fin k))
  have hPairs_sub : Pairs ⊆ W.powersetCard 2 := by
    intro P hP
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hne : a ≠ b := fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb)
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · rw [hxa]; exact hAW ha
    · rw [Finset.mem_singleton.mp hx']; exact hBW hb
  have hcov : ∀ S ∈ ℱ, ∃ P ∈ Pairs, P ⊆ S := by
    intro S hS
    obtain ⟨hSA, hSB⟩ := hhit S hS
    obtain ⟨a, haS, haA⟩ := Finset.not_disjoint_iff.mp hSA
    obtain ⟨b, hbS, hbB⟩ := Finset.not_disjoint_iff.mp hSB
    refine ⟨{a, b}, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haA, hbB⟩, rfl⟩, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · rw [hxa]; exact haS
    · rw [Finset.mem_singleton.mp hx']; exact hbS
  have hcardPairs : Pairs.card ≤ A.card * B.card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  exact (pair_cover_three_bound W ℱ Pairs hℱ hPairs_sub hcov).trans
    (Nat.mul_le_mul_right _ hcardPairs)

theorem hit_set_two_bound {k : ℕ} (V M : Finset (Fin k)) (hMV : M ⊆ V)
    (ℰ : Finset (Finset (Fin k))) (hℰ : ℰ ⊆ V.powersetCard 2)
    (hhit : ∀ E ∈ ℰ, ¬ Disjoint E M) :
    ℰ.card ≤ V.card.choose 2 - (V.card - M.card).choose 2 := by
  have hsub : ℰ ⊆ V.powersetCard 2 \ (V \ M).powersetCard 2 := by
    intro E hE
    refine Finset.mem_sdiff.mpr ⟨hℰ hE, fun hbad => hhit E hE ?_⟩
    have hsubVM : E ⊆ V \ M := (Finset.mem_powersetCard.mp hbad).1
    exact Finset.disjoint_left.mpr fun x hxE hxM => (Finset.mem_sdiff.mp (hsubVM hxE)).2 hxM
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono Finset.sdiff_subset),
    Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hMV] at hle
  exact hle

theorem hit_set_three_mem_iff {k : ℕ} (U M S : Finset (Fin k)) :
    S ∈ U.powersetCard 3 \ (U \ M).powersetCard 3 ↔
      S ∈ U.powersetCard 3 ∧ ¬ Disjoint S M := by
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hS, hnot⟩
    refine ⟨hS, fun hd => hnot ?_⟩
    obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS
    refine Finset.mem_powersetCard.mpr ⟨?_, hSc⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hSU hx, Finset.disjoint_left.mp hd hx⟩
  · rintro ⟨hS, hnd⟩
    refine ⟨hS, fun hbad => hnd ?_⟩
    have hsub : S ⊆ U \ M := (Finset.mem_powersetCard.mp hbad).1
    exact Finset.disjoint_left.mpr fun x hxS hxM => (Finset.mem_sdiff.mp (hsub hxS)).2 hxM

theorem hit_set_three_card {k : ℕ} (U M : Finset (Fin k)) (hMU : M ⊆ U) :
    (U.powersetCard 3 \ (U \ M).powersetCard 3).card =
      U.card.choose 3 - (U.card - M.card).choose 3 := by
  rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono Finset.sdiff_subset),
    Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hMU]

theorem star_three_card {k : ℕ} (U : Finset (Fin k)) {u : Fin k} (hu : u ∈ U) :
    ((U.powersetCard 3).filter fun S => u ∈ S).card = (U.card - 1).choose 2 := by
  have hbij : ((U.powersetCard 3).filter fun S => u ∈ S).card =
      ((U.erase u).powersetCard 2).card := by
    refine Finset.card_bij (fun S _ => S.erase u) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS3, huS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS3
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase u hSU, ?_⟩
      rw [Finset.card_erase_of_mem huS, hSc]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : u ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : u ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro E hE
      obtain ⟨hEU, hEc⟩ := Finset.mem_powersetCard.mp hE
      have huE : u ∉ E := fun h => (Finset.mem_erase.mp (hEU h)).1 rfl
      refine ⟨insert u E, ?_, Finset.erase_insert huE⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self u E⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · exact Finset.mem_of_mem_erase (hEU hx')
      · rw [Finset.card_insert_of_notMem huE, hEc]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hu]

theorem hit_star_three_bound {k : ℕ} (U M : Finset (Fin k)) {u : Fin k}
    (hu : u ∈ U) (hMU : M ⊆ U.erase u)
    (ℱ : Finset (Finset (Fin k))) (hℱ : ℱ ⊆ U.powersetCard 3)
    (huℱ : ∀ S ∈ ℱ, u ∈ S) (hhit : ∀ S ∈ ℱ, ¬ Disjoint S M) :
    ℱ.card ≤ (U.card - 1).choose 2 - (U.card - 1 - M.card).choose 2 := by
  let V := U.erase u
  let ℰ := ℱ.image fun S => S.erase u
  have hcard : ℱ.card = ℰ.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    rw [← Finset.insert_erase (huℱ S₁ hS₁), ← Finset.insert_erase (huℱ S₂ hS₂), heq]
  have hℰ_sub : ℰ ⊆ V.powersetCard 2 := by
    intro E hE
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp (hℱ hS)
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase u hSU, ?_⟩
    rw [Finset.card_erase_of_mem (huℱ S hS), hSc]
  have hℰ_hit : ∀ E ∈ ℰ, ¬ Disjoint E M := by
    intro E hE hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hE
    apply hhit S hS
    refine Finset.disjoint_left.mpr fun x hxS hxM => ?_
    have hne : x ≠ u := fun h => (Finset.mem_erase.mp (hMU hxM)).1 h
    exact Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hne, hxS⟩) hxM
  rw [hcard]
  have hb := hit_set_two_bound V M hMU ℰ hℰ_sub hℰ_hit
  rwa [show V.card = U.card - 1 from Finset.card_erase_of_mem hu] at hb

theorem star_pair_overlap_bound {k : ℕ} (U : Finset (Fin k)) {u : Fin k} (hu : u ∈ U)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (hov : (𝒮 ∩ 𝒯).card ≤ 1) :
    (𝒮.filter fun S => u ∈ S).card + (𝒯.filter fun T => u ∈ T).card ≤
      (U.card - 1).choose 2 + 1 := by
  let Su := 𝒮.filter fun S => u ∈ S
  let Tu := 𝒯.filter fun T => u ∈ T
  let Hu := (U.powersetCard 3).filter fun A => u ∈ A
  have hSu : Su ⊆ Hu := fun S hS =>
    Finset.mem_filter.mpr ⟨h𝒮 (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
  have hTu : Tu ⊆ Hu := fun T hT =>
    Finset.mem_filter.mpr ⟨h𝒯 (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
  have hu_le : (Su ∪ Tu).card ≤ Hu.card := Finset.card_le_card (Finset.union_subset hSu hTu)
  have hi_le : (Su ∩ Tu).card ≤ 1 := by
    refine (Finset.card_le_card ?_).trans hov
    intro A hA
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hA
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
  have heq := Finset.card_union_add_card_inter Su Tu
  have hHu : Hu.card = (U.card - 1).choose 2 := star_three_card U hu
  change Su.card + Tu.card ≤ (U.card - 1).choose 2 + 1
  omega

private theorem hit_triangle_pairs_bound {k : ℕ} (W : Finset (Fin k))
    {x y z : Fin k} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ℱ : Finset (Finset (Fin k))) (hℱ : ℱ ⊆ W.powersetCard 3)
    (hhit : ∀ S ∈ ℱ, ¬ Disjoint S ({x, y} : Finset (Fin k)) ∧
      ¬ Disjoint S ({x, z} : Finset (Fin k)) ∧ ¬ Disjoint S ({y, z} : Finset (Fin k))) :
    ℱ.card ≤ 3 * (W.card - 2) := by
  let Pairs : Finset (Finset (Fin k)) := {{x, y}, {x, z}, {y, z}}
  have hPairs_sub : Pairs ⊆ W.powersetCard 2 := by
    intro P hP
    simp only [Pairs, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
      intro w hw; rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact hx
      · rw [Finset.mem_singleton.mp hw']; exact hy
    · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxz⟩
      intro w hw; rcases Finset.mem_insert.mp hw with hwx | hw'
      · rw [hwx]; exact hx
      · rw [Finset.mem_singleton.mp hw']; exact hz
    · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hyz⟩
      intro w hw; rcases Finset.mem_insert.mp hw with hwy | hw'
      · rw [hwy]; exact hy
      · rw [Finset.mem_singleton.mp hw']; exact hz
  have hcov : ∀ S ∈ ℱ, ∃ P ∈ Pairs, P ⊆ S := by
    intro S hS
    obtain ⟨h1, h2, h3⟩ := hhit S hS
    by_cases hxS : x ∈ S
    · obtain ⟨w, hwS, hw⟩ := Finset.not_disjoint_iff.mp h3
      rcases Finset.mem_insert.mp hw with hwy | hw'
      · rw [hwy] at hwS
        refine ⟨{x, y}, by simp [Pairs], fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with htx | ht'
        · rw [htx]; exact hxS
        · rw [Finset.mem_singleton.mp ht']; exact hwS
      · rw [Finset.mem_singleton.mp hw'] at hwS
        refine ⟨{x, z}, by simp [Pairs], fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with htx | ht'
        · rw [htx]; exact hxS
        · rw [Finset.mem_singleton.mp ht']; exact hwS
    · have hyS : y ∈ S := by
        obtain ⟨w, hwS, hw⟩ := Finset.not_disjoint_iff.mp h1
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx] at hwS; exact (hxS hwS).elim
        · rwa [Finset.mem_singleton.mp hw'] at hwS
      have hzS : z ∈ S := by
        obtain ⟨w, hwS, hw⟩ := Finset.not_disjoint_iff.mp h2
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx] at hwS; exact (hxS hwS).elim
        · rwa [Finset.mem_singleton.mp hw'] at hwS
      refine ⟨{y, z}, by simp [Pairs], fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with hty | ht'
      · rw [hty]; exact hyS
      · rw [Finset.mem_singleton.mp ht']; exact hzS
  have hPairs_card : Pairs.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) _)
  exact (pair_cover_three_bound W ℱ Pairs hℱ hPairs_sub hcov).trans
    (Nat.mul_le_mul_right _ hPairs_card)

/-! ## Section 3: Pairwise-Two Structure for 3-Families -/

/-- If a 3-family `𝒢` has every two distinct members meeting in 2 points, and two fixed
distinct members `B₁ ≠ B₂` have a counterexample `B₃ ∈ 𝒢` not containing `E₀ = B₁ ∩ B₂`,
then `B₁ ∪ B₂` has size 4, every `B ∈ 𝒢` lies in `B₁ ∪ B₂` (`𝒢.card ≤ 4`), and we can extract
explicit vertices `u, v, a, b` with `B₁ = {u, v, a}`, `B₂ = {u, v, b}`, `B₃ = {u, a, b}`. -/
theorem three_pairwise_two_four {k : ℕ} (𝒢 : Finset (Finset (Fin k)))
    (hcard3 : ∀ B ∈ 𝒢, B.card = 3)
    (hpair2 : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ≠ B → (A ∩ B).card = 2)
    {B₁ B₂ B₃ : Finset (Fin k)} (hB₁ : B₁ ∈ 𝒢) (hB₂ : B₂ ∈ 𝒢) (hB₃ : B₃ ∈ 𝒢)
    (hne₁₂ : B₁ ≠ B₂) (hnotE : ¬ (B₁ ∩ B₂ ⊆ B₃)) :
    (∀ B ∈ 𝒢, B ⊆ B₁ ∪ B₂) ∧ 𝒢.card ≤ 4 ∧
      ∃ u v a b : Fin k,
        u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ a ≠ b ∧
        B₁ = {u, v, a} ∧ B₂ = {u, v, b} ∧ B₃ = {u, a, b} := by
  let E₀ := B₁ ∩ B₂
  have hE₀_card : E₀.card = 2 := hpair2 B₁ hB₁ B₂ hB₂ hne₁₂
  obtain ⟨u', v', huv', hE₀_eq⟩ := Finset.card_eq_two.mp hE₀_card
  have hc1 : (B₁ \ E₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hcard3 B₁ hB₁, hE₀_card]
  have hc2 : (B₂ \ E₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hcard3 B₂ hB₂, hE₀_card]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hc2
  have ha_mem : a ∈ B₁ \ E₀ := ha_eq ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ B₂ \ E₀ := hb_eq ▸ Finset.mem_singleton_self b
  have haB₁ : a ∈ B₁ := (Finset.mem_sdiff.mp ha_mem).1
  have haE₀ : a ∉ E₀ := (Finset.mem_sdiff.mp ha_mem).2
  have hbB₂ : b ∈ B₂ := (Finset.mem_sdiff.mp hb_mem).1
  have hbE₀ : b ∉ E₀ := (Finset.mem_sdiff.mp hb_mem).2
  have haB₂ : a ∉ B₂ := fun h => haE₀ (Finset.mem_inter.mpr ⟨haB₁, h⟩)
  have hbB₁ : b ∉ B₁ := fun h => hbE₀ (Finset.mem_inter.mpr ⟨h, hbB₂⟩)
  have hab : a ≠ b := fun h => haB₂ (h ▸ hbB₂)
  have hB₁_decomp : B₁ = E₀ ∪ {a} := by
    rw [← ha_eq, Finset.union_sdiff_of_subset Finset.inter_subset_left]
  have hB₂_decomp : B₂ = E₀ ∪ {b} := by
    rw [← hb_eq, Finset.union_sdiff_of_subset Finset.inter_subset_right]
  have hW_card : (B₁ ∪ B₂).card = 4 := by
    have e := Finset.card_union_add_card_inter B₁ B₂
    rw [hcard3 B₁ hB₁, hcard3 B₂ hB₂, hE₀_card] at e
    omega
  -- Helper: any B ∈ 𝒢 with ¬ (E₀ ⊆ B) contains a, b, and one element of E₀
  have hnot_core : ∀ B ∈ 𝒢, ¬ (E₀ ⊆ B) → a ∈ B ∧ b ∈ B ∧ (B ∩ E₀).card = 1 ∧ B ⊆ B₁ ∪ B₂ := by
    intro B hB hnE
    have hne1 : B ≠ B₁ := fun h => hnE (h ▸ Finset.inter_subset_left)
    have hne2 : B ≠ B₂ := fun h => hnE (h ▸ Finset.inter_subset_right)
    have hi1 : (B ∩ B₁).card = 2 := hpair2 B hB B₁ hB₁ hne1
    have hi2 : (B ∩ B₂).card = 2 := hpair2 B hB B₂ hB₂ hne2
    have haB : a ∈ B := by
      by_contra hna
      have hsub : B ∩ B₁ ⊆ E₀ := by
        intro x hx
        obtain ⟨hxB, hx1⟩ := Finset.mem_inter.mp hx
        rw [hB₁_decomp] at hx1
        rcases Finset.mem_union.mp hx1 with hxE | hxa
        · exact hxE
        · exact (hna (Finset.mem_singleton.mp hxa ▸ hxB)).elim
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hE₀_card, hi1])
      exact hnE (heq ▸ Finset.inter_subset_left)
    have hbB : b ∈ B := by
      by_contra hnb
      have hsub : B ∩ B₂ ⊆ E₀ := by
        intro x hx
        obtain ⟨hxB, hx2⟩ := Finset.mem_inter.mp hx
        rw [hB₂_decomp] at hx2
        rcases Finset.mem_union.mp hx2 with hxE | hxb
        · exact hxE
        · exact (hnb (Finset.mem_singleton.mp hxb ▸ hxB)).elim
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hE₀_card, hi2])
      exact hnE (heq ▸ Finset.inter_subset_left)
    have hBE_lt : (B ∩ E₀).card < 2 := by
      by_contra hge
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_right : B ∩ E₀ ⊆ E₀) (by rw [hE₀_card]; omega)
      exact hnE (heq ▸ Finset.inter_subset_left)
    have hBE_ge : 1 ≤ (B ∩ E₀).card := by
      have hsub : B ∩ B₁ ⊆ (B ∩ E₀) ∪ {a} := by
        intro x hx
        obtain ⟨hxB, hx1⟩ := Finset.mem_inter.mp hx
        rw [hB₁_decomp] at hx1
        rcases Finset.mem_union.mp hx1 with hxE | hxa
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxB, hxE⟩)
        · exact Finset.mem_union_right _ hxa
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hi1, Finset.card_singleton] at hc
      omega
    have hBE_eq : (B ∩ E₀).card = 1 := by omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hBE_eq
    have hw_mem : w ∈ B ∩ E₀ := hw_eq ▸ Finset.mem_singleton_self w
    have hwB : w ∈ B := (Finset.mem_inter.mp hw_mem).1
    have hwE : w ∈ E₀ := (Finset.mem_inter.mp hw_mem).2
    have hwa : w ≠ a := fun h => haE₀ (h ▸ hwE)
    have hwb : w ≠ b := fun h => hbE₀ (h ▸ hwE)
    have hsubB : ({w, a, b} : Finset (Fin k)) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_wab : ({w, a, b} : Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hwa, hwb]), Finset.card_pair hab]
    have hBeq : B = {w, a, b} :=
      (Finset.eq_of_subset_of_card_le hsubB (by rw [hcard3 B hB, hcard_wab])).symm
    have hBW : B ⊆ B₁ ∪ B₂ := by
      rw [hBeq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.inter_subset_left hwE)
      · exact Finset.mem_union_left _ haB₁
      · exact Finset.mem_union_right _ hbB₂
    exact ⟨haB, hbB, hBE_eq, hBW⟩
  obtain ⟨haB₃, hbB₃, hB₃E_card, hB₃W⟩ := hnot_core B₃ hB₃ hnotE
  have hall_sub : ∀ B ∈ 𝒢, B ⊆ B₁ ∪ B₂ := by
    intro B hB
    by_cases hEB : E₀ ⊆ B
    · have hne3 : B ≠ B₃ := fun h => hnotE (h ▸ hEB)
      have hi3 : (B ∩ B₃).card = 2 := hpair2 B hB B₃ hB₃ hne3
      have hcB : (B \ E₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset hEB, hcard3 B hB, hE₀_card]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcB
      have hx_mem : x ∈ B \ E₀ := hx_eq ▸ Finset.mem_singleton_self x
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hx_mem).1
      have hB_eq : B = E₀ ∪ {x} := by
        rw [← hx_eq, Finset.union_sdiff_of_subset hEB]
      have hxB₃ : x ∈ B₃ := by
        by_contra hnx
        have hsub : B ∩ B₃ ⊆ B₃ ∩ E₀ := by
          intro y hy
          obtain ⟨hyB, hy3⟩ := Finset.mem_inter.mp hy
          rw [hB_eq] at hyB
          rcases Finset.mem_union.mp hyB with hyE | hyx
          · exact Finset.mem_inter.mpr ⟨hy3, hyE⟩
          · exact (hnx (Finset.mem_singleton.mp hyx ▸ hy3)).elim
        have hc := Finset.card_le_card hsub
        rw [hi3, hB₃E_card] at hc
        omega
      rw [hB_eq]
      intro y hy
      rcases Finset.mem_union.mp hy with hyE | hyx
      · exact Finset.mem_union_left _ (Finset.inter_subset_left hyE)
      · rw [Finset.mem_singleton.mp hyx]; exact hB₃W hxB₃
    · exact (hnot_core B hB hEB).2.2.2
  have h𝒢_le : 𝒢.card ≤ 4 := by
    have hsub : 𝒢 ⊆ (B₁ ∪ B₂).powersetCard 3 := fun B hB =>
      Finset.mem_powersetCard.mpr ⟨hall_sub B hB, hcard3 B hB⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, hW_card] at hc
    exact hc.trans (by decide)
  -- Extract explicit (u, v) from E₀ = {u', v'} according to which one lies in B₃ ∩ E₀
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hB₃E_card
  have hu_mem : u ∈ B₃ ∩ E₀ := hu_eq ▸ Finset.mem_singleton_self u
  have huB₃ : u ∈ B₃ := (Finset.mem_inter.mp hu_mem).1
  have huE₀ : u ∈ E₀ := (Finset.mem_inter.mp hu_mem).2
  have hcE : (E₀.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem huE₀, hE₀_card]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcE
  have hv_mem : v ∈ E₀.erase u := hv_eq ▸ Finset.mem_singleton_self v
  have huv : u ≠ v := (Finset.mem_erase.mp hv_mem).1.symm
  have hvE₀ : v ∈ E₀ := (Finset.mem_erase.mp hv_mem).2
  have hE₀_uv : E₀ = {u, v} := by
    rw [← Finset.insert_erase huE₀, hv_eq]
  have hua : u ≠ a := fun h => haE₀ (h ▸ huE₀)
  have hub : u ≠ b := fun h => hbE₀ (h ▸ huE₀)
  have hva : v ≠ a := fun h => haE₀ (h ▸ hvE₀)
  have hvb : v ≠ b := fun h => hbE₀ (h ▸ hvE₀)
  have hB₁_uv : B₁ = {u, v, a} := by
    ext x; simp [hB₁_decomp, hE₀_uv, or_comm, or_left_comm]
  have hB₂_uv : B₂ = {u, v, b} := by
    ext x; simp [hB₂_decomp, hE₀_uv, or_comm, or_left_comm]
  have hsub3 : ({u, a, b} : Finset (Fin k)) ⊆ B₃ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard_uab : ({u, a, b} : Finset (Fin k)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hua, hub]), Finset.card_pair hab]
  have hB₃_uv : B₃ = {u, a, b} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3 B₃ hB₃, hcard_uab])).symm
  exact ⟨hall_sub, h𝒢_le, u, v, a, b, huv, hua, hub, hva, hvb, hab, hB₁_uv, hB₂_uv, hB₃_uv⟩

/-! ## Section 4: Common 2-Core Lemma and No-Center Cross Bound -/

/-- If every member of `𝒯` (`|𝒯| ≥ 2`) contains a common 2-set `E ⊆ U` (`|U| ≥ 14`),
`𝒮` cross-intersects `𝒯`, and `|𝒮 ∩ 𝒯| ≤ 1`, then `|𝒮| + |𝒯| ≤ 2 * C(|U| - 1, 2)`. -/
theorem common_two_core_cross_bound {k : ℕ} (U E : Finset (Fin k))
    (hm : 14 ≤ U.card) (hEU : E ⊆ U) (hE : E.card = 2)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (h𝒯2 : 2 ≤ 𝒯.card) (hov : (𝒮 ∩ 𝒯).card ≤ 1)
    (hcore : ∀ T ∈ 𝒯, E ⊆ T)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    𝒮.card + 𝒯.card ≤ 2 * (U.card - 1).choose 2 := by
  let HE := U.powersetCard 3 \ (U \ E).powersetCard 3
  have hHE_card : HE.card = U.card.choose 3 - (U.card - 2).choose 3 := by
    simpa [HE, hE] using hit_set_three_card U E hEU
  obtain ⟨u, huE⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have h𝒯_HE : 𝒯 ⊆ HE := by
    intro T hT
    refine (hit_set_three_mem_iff U E T).mpr ⟨h𝒯 hT, ?_⟩
    exact Finset.not_disjoint_iff.mpr ⟨u, hcore T hT huE, huE⟩
  -- 1. Members of 𝒮 hitting E together with 𝒯 \ 𝒮 lie disjointly inside HE
  let S_in := 𝒮.filter fun S => S ∈ HE
  let S_out := 𝒮.filter fun S => S ∉ HE
  have hS_part : 𝒮.card = S_in.card + S_out.card :=
    (Finset.card_filter_add_card_filter_not (fun S => S ∈ HE)).symm
  have hdisj_in : Disjoint S_in (𝒯 \ 𝒮) := by
    refine Finset.disjoint_left.mpr fun X hX1 hX2 => ?_
    exact (Finset.mem_sdiff.mp hX2).2 (Finset.mem_filter.mp hX1).1
  have hunion_sub : S_in ∪ (𝒯 \ 𝒮) ⊆ HE :=
    Finset.union_subset (fun X hX => (Finset.mem_filter.mp hX).2)
      (Finset.sdiff_subset.trans h𝒯_HE)
  have hin_le : S_in.card + (𝒯 \ 𝒮).card ≤ HE.card := by
    rw [← Finset.card_union_of_disjoint hdisj_in]
    exact Finset.card_le_card hunion_sub
  have h𝒯_split : 𝒯.card = (𝒯 \ 𝒮).card + (𝒮 ∩ 𝒯).card := by
    have h := (Finset.card_sdiff_add_card_inter 𝒯 𝒮).symm
    rwa [Finset.inter_comm] at h
  have hin_total : S_in.card + 𝒯.card ≤ U.card.choose 3 - (U.card - 2).choose 3 + 1 := by
    omega
  -- 2. Members of 𝒮 missing E must contain both unique leaves a ∈ T₁ \ E and b ∈ T₂ \ E
  obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ := Finset.one_lt_card.mp (show 1 < 𝒯.card by omega)
  have hc1 : (T₁ \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hcore T₁ hT₁), (Finset.mem_powersetCard.mp (h𝒯 hT₁)).2, hE]
  have hc2 : (T₂ \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hcore T₂ hT₂), (Finset.mem_powersetCard.mp (h𝒯 hT₂)).2, hE]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hc2
  have ha_mem : a ∈ T₁ \ E := ha_eq ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ T₂ \ E := hb_eq ▸ Finset.mem_singleton_self b
  have haUE : a ∈ U \ E := Finset.sdiff_subset_sdiff (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1
    (Finset.Subset.refl _) ha_mem
  have hbUE : b ∈ U \ E := Finset.sdiff_subset_sdiff (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1
    (Finset.Subset.refl _) hb_mem
  have hab : a ≠ b := by
    intro heq
    apply hne
    rw [← Finset.union_sdiff_of_subset (hcore T₁ hT₁),
      ← Finset.union_sdiff_of_subset (hcore T₂ hT₂), ha_eq, hb_eq, heq]
  have hL_sub : ({a, b} : Finset (Fin k)) ⊆ U \ E := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact haUE
    · rw [Finset.mem_singleton.mp hx']; exact hbUE
  have hSout_sub : S_out ⊆ ((U \ E).powersetCard 3).filter fun S => ({a, b} : Finset (Fin k)) ⊆ S := by
    intro S hS
    obtain ⟨hS𝒮, hnotHE⟩ := Finset.mem_filter.mp hS
    have hS3 : S ∈ U.powersetCard 3 := h𝒮 hS𝒮
    have hdE : Disjoint S E := by
      by_contra hnd
      exact hnotHE ((hit_set_three_mem_iff U E S).mpr ⟨hS3, hnd⟩)
    obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS3
    have hSUE : S ⊆ U \ E := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hSU hx, Finset.disjoint_left.mp hdE hx⟩
    have haS : a ∈ S := by
      obtain ⟨x, hxS, hxT₁⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₁ hT₁)
      have hxneE : x ∉ E := Finset.disjoint_left.mp hdE hxS
      have hxm : x ∈ T₁ \ E := Finset.mem_sdiff.mpr ⟨hxT₁, hxneE⟩
      rw [ha_eq, Finset.mem_singleton] at hxm
      exact hxm ▸ hxS
    have hbS : b ∈ S := by
      obtain ⟨x, hxS, hxT₂⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₂ hT₂)
      have hxneE : x ∉ E := Finset.disjoint_left.mp hdE hxS
      have hxm : x ∈ T₂ \ E := Finset.mem_sdiff.mpr ⟨hxT₂, hxneE⟩
      rw [hb_eq, Finset.mem_singleton] at hxm
      exact hxm ▸ hxS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSUE, hSc⟩, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · rw [hxa]; exact haS
    · rw [Finset.mem_singleton.mp hx']; exact hbS
  have hout_le : S_out.card ≤ U.card - 4 := by
    have hc := (Finset.card_le_card hSout_sub).trans
      (three_containing_pair_card (U \ E) {a, b} hL_sub (Finset.card_pair hab))
    rw [Finset.card_sdiff_of_subset hEU, hE] at hc
    omega
  have hid := common_core_ident hm
  omega

/-- Single-side centerless blocking bound: if `|U| ≥ 14`, `𝒯 ⊆ U.powersetCard 3` has `|𝒯| ≥ 3`
and NO common point (`∀ u ∈ U, ∃ T ∈ 𝒯, u ∉ T`), then any `𝒮 ⊆ U.powersetCard 3`
cross-intersecting `𝒯` has `𝒮.card ≤ (U.card - 1).choose 2`. -/
theorem no_center_cross_bound {k : ℕ} (U : Finset (Fin k)) (hm : 14 ≤ U.card)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (h𝒯3 : 3 ≤ 𝒯.card)
    (hnocenter : ∀ u ∈ U, ∃ T ∈ 𝒯, u ∉ T)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    𝒮.card ≤ (U.card - 1).choose 2 := by
  obtain ⟨hl1, hl2, hl3, hl4, _, _, _, _, _, _⟩ := choose2_lower_linear hm
  -- Branch 1: there exist T₁, T₂ ∈ 𝒯 meeting in exactly 1 point
  by_cases hmeet1 : ∃ T₁ ∈ 𝒯, ∃ T₂ ∈ 𝒯, (T₁ ∩ T₂).card = 1
  · obtain ⟨T₁, hT₁, T₂, hT₂, hcap1⟩ := hmeet1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcap1
    have hu_mem : u ∈ T₁ ∩ T₂ := hu_eq ▸ Finset.mem_singleton_self u
    have huT₁ : u ∈ T₁ := (Finset.mem_inter.mp hu_mem).1
    have huT₂ : u ∈ T₂ := (Finset.mem_inter.mp hu_mem).2
    have huU : u ∈ U := (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1 huT₁
    obtain ⟨T₃, hT₃, huT₃⟩ := hnocenter u huU
    let Su := 𝒮.filter fun S => u ∈ S
    let Sn := 𝒮.filter fun S => u ∉ S
    have hS_split : 𝒮.card = Su.card + Sn.card :=
      (Finset.card_filter_add_card_filter_not (fun S => u ∈ S)).symm
    -- Bound Su via hitting T₃ ⊆ U.erase u
    have hT₃_sub : T₃ ⊆ U.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => huT₃ (h ▸ hx), (Finset.mem_powersetCard.mp (h𝒯 hT₃)).1 hx⟩
    have hT₃_card : T₃.card = 3 := (Finset.mem_powersetCard.mp (h𝒯 hT₃)).2
    have hSu_le : Su.card ≤ (U.card - 1).choose 2 - (U.card - 4).choose 2 := by
      have hb := hit_star_three_bound U T₃ huU hT₃_sub Su
        (Finset.filter_subset _ 𝒮 |>.trans h𝒮)
        (fun S hS => (Finset.mem_filter.mp hS).2)
        (fun S hS => hcross S (Finset.mem_filter.mp hS).1 T₃ hT₃)
      rwa [hT₃_card, show U.card - 1 - 3 = U.card - 4 by omega] at hb
    -- Bound Sn via hitting disjoint 2-sets T₁.erase u and T₂.erase u inside W = U.erase u
    let W := U.erase u
    have hW_card : W.card = U.card - 1 := Finset.card_erase_of_mem huU
    have hA_sub : T₁.erase u ⊆ W :=
      Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1
    have hB_sub : T₂.erase u ⊆ W :=
      Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1
    have hAB_disj : Disjoint (T₁.erase u) (T₂.erase u) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have hne : x ≠ u := (Finset.mem_erase.mp hx1).1
      have hxi : x ∈ T₁ ∩ T₂ :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
      rw [hu_eq, Finset.mem_singleton] at hxi
      exact hne hxi
    have hSn_W : Sn ⊆ W.powersetCard 3 := by
      intro S hS
      obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp (h𝒮 hS𝒮)
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hSc⟩
      exact Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hx), hSU hx⟩
    have hSn_hit : ∀ S ∈ Sn, ¬ Disjoint S (T₁.erase u) ∧ ¬ Disjoint S (T₂.erase u) := by
      intro S hS
      obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
      constructor
      · obtain ⟨x, hxS, hx1⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₁ hT₁)
        exact Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx1⟩⟩
      · obtain ⟨x, hxS, hx2⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₂ hT₂)
        exact Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx2⟩⟩
    have hA_card : (T₁.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem huT₁, (Finset.mem_powersetCard.mp (h𝒯 hT₁)).2]
    have hB_card : (T₂.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem huT₂, (Finset.mem_powersetCard.mp (h𝒯 hT₂)).2]
    have hSn_le : Sn.card ≤ 4 * (U.card - 3) := by
      have hb := hit_two_disjoint_three_bound W (T₁.erase u) (T₂.erase u)
        hA_sub hB_sub hAB_disj Sn hSn_W hSn_hit
      rw [hA_card, hB_card, hW_card, show (2 * 2) = 4 by decide,
        show U.card - 1 - 2 = U.card - 3 by omega] at hb
      exact hb
    have hle_c : (U.card - 4).choose 2 ≤ (U.card - 1).choose 2 :=
      Nat.choose_le_choose _ (by omega)
    omega
  -- Branch 2: no pair meets in 1 point, check if there is a disjoint pair in 𝒯
  · by_cases hdisj : ∃ T₁ ∈ 𝒯, ∃ T₂ ∈ 𝒯, Disjoint T₁ T₂
    · obtain ⟨T₁, hT₁, T₂, hT₂, hd12⟩ := hdisj
      have hne12 : T₁ ≠ T₂ := by
        intro heq; subst heq
        obtain ⟨x, hx⟩ := Finset.card_pos.mp
          (show 0 < T₁.card by rw [(Finset.mem_powersetCard.mp (h𝒯 hT₁)).2]; decide)
        exact Finset.disjoint_left.mp hd12 hx hx
      have hrem_pos : 0 < (𝒯 \ {T₁, T₂}).card := by
        have hsub : ({T₁, T₂} : Finset (Finset (Fin k))) ⊆ 𝒯 := by
          intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
          · exact hT₁
          · rw [Finset.mem_singleton.mp hX']; exact hT₂
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne12]
        omega
      obtain ⟨T₃, hT₃_mem⟩ := Finset.card_pos.mp hrem_pos
      have hT₃ : T₃ ∈ 𝒯 := (Finset.mem_sdiff.mp hT₃_mem).1
      have hne31 : T₃ ≠ T₁ := fun h => (Finset.mem_sdiff.mp hT₃_mem).2 (by simp [h])
      have hne32 : T₃ ≠ T₂ := fun h => (Finset.mem_sdiff.mp hT₃_mem).2 (by simp [h])
      have h31_not1 : (T₃ ∩ T₁).card ≠ 1 := fun h => hmeet1 ⟨T₃, hT₃, T₁, hT₁, h⟩
      have h32_not1 : (T₃ ∩ T₂).card ≠ 1 := fun h => hmeet1 ⟨T₃, hT₃, T₂, hT₂, h⟩
      have h31_lt3 : (T₃ ∩ T₁).card < 3 := by
        by_contra hge
        have heq := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_left : T₃ ∩ T₁ ⊆ T₃)
          (by rw [(Finset.mem_powersetCard.mp (h𝒯 hT₃)).2]; omega)
        have heq' := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right : T₃ ∩ T₁ ⊆ T₁)
          (by rw [(Finset.mem_powersetCard.mp (h𝒯 hT₁)).2, heq,
                (Finset.mem_powersetCard.mp (h𝒯 hT₃)).2])
        exact hne31 (heq.symm.trans heq')
      have h32_lt3 : (T₃ ∩ T₂).card < 3 := by
        by_contra hge
        have heq := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_left : T₃ ∩ T₂ ⊆ T₃)
          (by rw [(Finset.mem_powersetCard.mp (h𝒯 hT₃)).2]; omega)
        have heq' := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right : T₃ ∩ T₂ ⊆ T₂)
          (by rw [(Finset.mem_powersetCard.mp (h𝒯 hT₂)).2, heq,
                (Finset.mem_powersetCard.mp (h𝒯 hT₃)).2])
        exact hne32 (heq.symm.trans heq')
      have hsum_le3 : (T₃ ∩ T₁).card + (T₃ ∩ T₂).card ≤ 3 := by
        have hd_int : Disjoint (T₃ ∩ T₁) (T₃ ∩ T₂) :=
          hd12.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd_int]
        have hsub : (T₃ ∩ T₁) ∪ (T₃ ∩ T₂) ⊆ T₃ :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        exact (Finset.card_le_card hsub).trans
          (by rw [(Finset.mem_powersetCard.mp (h𝒯 hT₃)).2])
      -- Helper for the (2, 0) / (0, 2) subcase: A and C meet in 2 pts, B is disjoint from A and C
      have h_two_zero : ∀ (A B C : Finset (Fin k)),
          A ∈ 𝒯 → B ∈ 𝒯 → C ∈ 𝒯 →
          (C ∩ A).card = 2 → Disjoint A B → Disjoint C B →
          𝒮.card ≤ 6 * (U.card - 2) + 3 := by
        intro A B C hA hB hC hCA2 hdAB hdCB
        let E := C ∩ A
        have hEU : E ⊆ U := Finset.inter_subset_left.trans (Finset.mem_powersetCard.mp (h𝒯 hC)).1
        have hBU : B ⊆ U := (Finset.mem_powersetCard.mp (h𝒯 hB)).1
        have hdEB : Disjoint E B := hdCB.mono_left Finset.inter_subset_left
        let Sin := 𝒮.filter fun S => ¬ Disjoint S E
        let Sout := 𝒮.filter fun S => Disjoint S E
        have hpart : Sout.card + Sin.card = 𝒮.card :=
          Finset.card_filter_add_card_filter_not (fun S => Disjoint S E)
        have hSin_le : Sin.card ≤ 6 * (U.card - 2) := by
          have hb := hit_two_disjoint_three_bound U E B hEU hBU hdEB Sin
            (Finset.filter_subset _ 𝒮 |>.trans h𝒮)
            (fun S hS => ⟨(Finset.mem_filter.mp hS).2, hcross S (Finset.mem_filter.mp hS).1 B hB⟩)
          rw [hCA2, (Finset.mem_powersetCard.mp (h𝒯 hB)).2, show 2 * 3 = 6 by decide] at hb
          exact hb
        have hcA : (A \ E).card = 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
            (Finset.mem_powersetCard.mp (h𝒯 hA)).2, hCA2]
        have hcC : (C \ E).card = 1 := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
            (Finset.mem_powersetCard.mp (h𝒯 hC)).2, hCA2]
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcA
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcC
        have ha_mem : a ∈ A \ E := ha_eq ▸ Finset.mem_singleton_self a
        have hc_mem : c ∈ C \ E := hc_eq ▸ Finset.mem_singleton_self c
        have hac : a ≠ c := fun h =>
          (Finset.mem_sdiff.mp ha_mem).2
            (Finset.mem_inter.mpr ⟨h ▸ (Finset.mem_sdiff.mp hc_mem).1,
              (Finset.mem_sdiff.mp ha_mem).1⟩)
        have hSout_sub : Sout ⊆ B.image (fun x => ({a, c, x} : Finset (Fin k))) := by
          intro S hS
          obtain ⟨hS𝒮, hdSE⟩ := Finset.mem_filter.mp hS
          have haS : a ∈ S := by
            obtain ⟨y, hyS, hyA⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 A hA)
            have hym : y ∈ A \ E := Finset.mem_sdiff.mpr ⟨hyA, Finset.disjoint_left.mp hdSE hyS⟩
            rw [ha_eq, Finset.mem_singleton] at hym
            exact hym ▸ hyS
          have hcS : c ∈ S := by
            obtain ⟨y, hyS, hyC⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 C hC)
            have hym : y ∈ C \ E := Finset.mem_sdiff.mpr ⟨hyC, Finset.disjoint_left.mp hdSE hyS⟩
            rw [hc_eq, Finset.mem_singleton] at hym
            exact hym ▸ hyS
          obtain ⟨x, hxS, hxB⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 B hB)
          have hxa : x ≠ a := fun h =>
            Finset.disjoint_left.mp hdAB (h ▸ (Finset.mem_sdiff.mp ha_mem).1) hxB
          have hxc : x ≠ c := fun h =>
            Finset.disjoint_left.mp hdCB (h ▸ (Finset.mem_sdiff.mp hc_mem).1) hxB
          have hsub3 : ({a, c, x} : Finset (Fin k)) ⊆ S := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hcard_acx : ({a, c, x} : Finset (Fin k)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hac, hxa.symm]),
              Finset.card_pair hxc.symm]
          have hSeq : S = {a, c, x} := (Finset.eq_of_subset_of_card_le hsub3
            (by rw [(Finset.mem_powersetCard.mp (h𝒮 hS𝒮)).2, hcard_acx])).symm
          exact Finset.mem_image.mpr ⟨x, hxB, hSeq.symm⟩
        have hSout_le : Sout.card ≤ 3 :=
          (Finset.card_le_card hSout_sub).trans
            (Finset.card_image_le.trans (by rw [(Finset.mem_powersetCard.mp (h𝒯 hB)).2]))
        omega
      rcases (show ((T₃ ∩ T₁).card = 0 ∧ (T₃ ∩ T₂).card = 0) ∨
          ((T₃ ∩ T₁).card = 2 ∧ (T₃ ∩ T₂).card = 0) ∨
          ((T₃ ∩ T₁).card = 0 ∧ (T₃ ∩ T₂).card = 2) by omega) with
        ⟨h00a, h00b⟩ | ⟨h20a, h20b⟩ | ⟨h02a, h02b⟩
      · -- Subcase 2a: T₁, T₂, T₃ pairwise disjoint => |𝒮| ≤ 27
        have hd31 : Disjoint T₃ T₁ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp h00a)
        have hd32 : Disjoint T₃ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp h00b)
        have hsub27 : 𝒮 ⊆ ((T₁ ×ˢ T₂) ×ˢ T₃).image
            (fun p => ({p.1.1, p.1.2, p.2} : Finset (Fin k))) := by
          intro S hS
          obtain ⟨x, hxS, hx1⟩ := Finset.not_disjoint_iff.mp (hcross S hS T₁ hT₁)
          obtain ⟨y, hyS, hy2⟩ := Finset.not_disjoint_iff.mp (hcross S hS T₂ hT₂)
          obtain ⟨z, hzS, hz3⟩ := Finset.not_disjoint_iff.mp (hcross S hS T₃ hT₃)
          have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd12 hx1 (h ▸ hy2)
          have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hd31.symm hx1 (h ▸ hz3)
          have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hd32.symm hy2 (h ▸ hz3)
          have hsub3 : ({x, y, z} : Finset (Fin k)) ⊆ S := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have hcard_xyz : ({x, y, z} : Finset (Fin k)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
          have hSeq : S = {x, y, z} := (Finset.eq_of_subset_of_card_le hsub3
            (by rw [(Finset.mem_powersetCard.mp (h𝒮 hS)).2, hcard_xyz])).symm
          exact Finset.mem_image.mpr
            ⟨((x, y), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy2⟩, hz3⟩, hSeq.symm⟩
        have hS27 : 𝒮.card ≤ 27 := by
          have hc := (Finset.card_le_card hsub27).trans Finset.card_image_le
          rw [Finset.card_product, Finset.card_product,
            (Finset.mem_powersetCard.mp (h𝒯 hT₁)).2,
            (Finset.mem_powersetCard.mp (h𝒯 hT₂)).2,
            (Finset.mem_powersetCard.mp (h𝒯 hT₃)).2] at hc
          exact hc
        omega
      · -- Subcase 2b (|T₃ ∩ T₁| = 2, T₃ ∩ T₂ = ∅)
        have hd32 : Disjoint T₃ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp h20b)
        exact (h_two_zero T₁ T₂ T₃ hT₁ hT₂ hT₃ h20a hd12 hd32).trans hl2
      · -- Subcase 2c (T₃ ∩ T₁ = ∅, |T₃ ∩ T₂| = 2)
        have hd31 : Disjoint T₃ T₁ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp h02a)
        exact (h_two_zero T₂ T₁ T₃ hT₂ hT₁ hT₃ h02b hd12.symm hd31).trans hl2
    -- Branch 3: every two distinct members of 𝒯 meet in 2 points
    · have hpair2 : ∀ A ∈ 𝒯, ∀ B ∈ 𝒯, A ≠ B → (A ∩ B).card = 2 := by
        intro A hA B hB hne
        have hnd : ¬ Disjoint A B := fun hd => hdisj ⟨A, hA, B, hB, hd⟩
        have hpos : 0 < (A ∩ B).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
        have hne1 : (A ∩ B).card ≠ 1 := fun h => hmeet1 ⟨A, hA, B, hB, h⟩
        have hlt3 : (A ∩ B).card < 3 := by
          by_contra hge
          have heq := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_left : A ∩ B ⊆ A)
            (by rw [(Finset.mem_powersetCard.mp (h𝒯 hA)).2]; omega)
          have heq' := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_right : A ∩ B ⊆ B)
            (by rw [(Finset.mem_powersetCard.mp (h𝒯 hB)).2, heq,
                  (Finset.mem_powersetCard.mp (h𝒯 hA)).2])
          exact hne (heq.symm.trans heq')
        omega
      obtain ⟨T₁, hT₁, T₂, hT₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < 𝒯.card by omega)
      have hcap2 : (T₁ ∩ T₂).card = 2 := hpair2 T₁ hT₁ T₂ hT₂ hne12
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (show 0 < (T₁ ∩ T₂).card by omega)
      have hw₀U : w₀ ∈ U :=
        (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1 (Finset.inter_subset_left hw₀)
      obtain ⟨T₃, hT₃, hnw₀⟩ := hnocenter w₀ hw₀U
      have hnotE : ¬ (T₁ ∩ T₂ ⊆ T₃) := fun h => hnw₀ (h hw₀)
      obtain ⟨_, _, u, v, a, b, huv, hua, hub, hva, hvb, hab, hT₁_eq, hT₂_eq, hT₃_eq⟩ :=
        three_pairwise_two_four 𝒯 (fun T hT => (Finset.mem_powersetCard.mp (h𝒯 hT)).2)
          hpair2 hT₁ hT₂ hT₃ hne12 hnotE
      have huU : u ∈ U := (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1 (by simp [hT₁_eq])
      have hvU : v ∈ U := (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1 (by simp [hT₁_eq])
      have haU : a ∈ U := (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1 (by simp [hT₁_eq])
      have hbU : b ∈ U := (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1 (by simp [hT₂_eq])
      obtain ⟨T₄, hT₄, huT₄⟩ := hnocenter u huU
      let Su := 𝒮.filter fun S => u ∈ S
      let Sn := 𝒮.filter fun S => u ∉ S
      have hS_split : 𝒮.card = Su.card + Sn.card :=
        (Finset.card_filter_add_card_filter_not (fun S => u ∈ S)).symm
      have hT₄_sub : T₄ ⊆ U.erase u := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => huT₄ (h ▸ hx), (Finset.mem_powersetCard.mp (h𝒯 hT₄)).1 hx⟩
      have hSu_le : Su.card ≤ (U.card - 1).choose 2 - (U.card - 4).choose 2 := by
        have hb := hit_star_three_bound U T₄ huU hT₄_sub Su
          (Finset.filter_subset _ 𝒮 |>.trans h𝒮)
          (fun S hS => (Finset.mem_filter.mp hS).2)
          (fun S hS => hcross S (Finset.mem_filter.mp hS).1 T₄ hT₄)
        rwa [(Finset.mem_powersetCard.mp (h𝒯 hT₄)).2,
          show U.card - 1 - 3 = U.card - 4 by omega] at hb
      let W := U.erase u
      have hvW : v ∈ W := Finset.mem_erase.mpr ⟨huv.symm, hvU⟩
      have haW : a ∈ W := Finset.mem_erase.mpr ⟨hua.symm, haU⟩
      have hbW : b ∈ W := Finset.mem_erase.mpr ⟨hub.symm, hbU⟩
      have hSn_W : Sn ⊆ W.powersetCard 3 := by
        intro S hS
        obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp (h𝒮 hS𝒮)
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hSc⟩
        exact Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hx), hSU hx⟩
      have hSn_tri : ∀ S ∈ Sn,
          ¬ Disjoint S ({v, a} : Finset (Fin k)) ∧
          ¬ Disjoint S ({v, b} : Finset (Fin k)) ∧
          ¬ Disjoint S ({a, b} : Finset (Fin k)) := by
        intro S hS
        obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨x, hxS, hx1⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₁ hT₁)
          rw [hT₁_eq] at hx1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl | rfl
          · exact (hnu hxS).elim
          · exact Finset.not_disjoint_iff.mpr ⟨x, hxS, by simp⟩
          · exact Finset.not_disjoint_iff.mpr ⟨x, hxS, by simp⟩
        · obtain ⟨x, hxS, hx2⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₂ hT₂)
          rw [hT₂_eq] at hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl | rfl
          · exact (hnu hxS).elim
          · exact Finset.not_disjoint_iff.mpr ⟨x, hxS, by simp⟩
          · exact Finset.not_disjoint_iff.mpr ⟨x, hxS, by simp⟩
        · obtain ⟨x, hxS, hx3⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₃ hT₃)
          rw [hT₃_eq] at hx3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
          rcases hx3 with rfl | rfl | rfl
          · exact (hnu hxS).elim
          · exact Finset.not_disjoint_iff.mpr ⟨x, hxS, by simp⟩
          · exact Finset.not_disjoint_iff.mpr ⟨x, hxS, by simp⟩
      have hSn_le : Sn.card ≤ 3 * (U.card - 3) := by
        have hb := hit_triangle_pairs_bound W hvW haW hbW hva hvb hab Sn hSn_W hSn_tri
        rwa [Finset.card_erase_of_mem huU, show U.card - 1 - 2 = U.card - 3 by omega] at hb
      have hle_c : (U.card - 4).choose 2 ≤ (U.card - 1).choose 2 :=
        Nat.choose_le_choose _ (by omega)
      omega

/-! ## Section 5: Main Cross-Intersecting 3-Family Bounds (Subcases B2 and B1) -/

/-- Helper for one side having size `2` in `cross_three_one_overlap_bound`. -/
private theorem cross_three_card_two_side {k : ℕ} (U : Finset (Fin k)) (hm : 14 ≤ U.card)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (h𝒯_eq2 : 𝒯.card = 2) (hov : (𝒮 ∩ 𝒯).card ≤ 1)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    𝒮.card + 𝒯.card ≤ 2 * (U.card - 1).choose 2 := by
  obtain ⟨_, _, _, _, hl5, hl6, _, _, _, _⟩ := choose2_lower_linear hm
  obtain ⟨T₁, T₂, hne, h𝒯_pair⟩ := Finset.card_eq_two.mp h𝒯_eq2
  have hT₁ : T₁ ∈ 𝒯 := by simp [h𝒯_pair]
  have hT₂ : T₂ ∈ 𝒯 := by simp [h𝒯_pair]
  have hT₁_c : T₁.card = 3 := (Finset.mem_powersetCard.mp (h𝒯 hT₁)).2
  have hT₂_c : T₂.card = 3 := (Finset.mem_powersetCard.mp (h𝒯 hT₂)).2
  have hcap_lt3 : (T₁ ∩ T₂).card < 3 := by
    by_contra hge
    have heq := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_left : T₁ ∩ T₂ ⊆ T₁) (by omega)
    have heq' := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right : T₁ ∩ T₂ ⊆ T₂)
      (by rw [hT₂_c, heq, hT₁_c])
    exact hne (heq.symm.trans heq')
  rcases (show (T₁ ∩ T₂).card = 0 ∨ (T₁ ∩ T₂).card = 1 ∨ (T₁ ∩ T₂).card = 2 by omega) with
    hc0 | hc1 | hc2
  · have hd : Disjoint T₁ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc0)
    have hb := hit_two_disjoint_three_bound U T₁ T₂
      (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1
      (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1
      hd 𝒮 h𝒮 (fun S hS => ⟨hcross S hS T₁ hT₁, hcross S hS T₂ hT₂⟩)
    rw [hT₁_c, hT₂_c, show 3 * 3 = 9 by decide] at hb
    omega
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
    have hu_mem : u ∈ T₁ ∩ T₂ := hu_eq ▸ Finset.mem_singleton_self u
    have huT₁ : u ∈ T₁ := (Finset.mem_inter.mp hu_mem).1
    have huT₂ : u ∈ T₂ := (Finset.mem_inter.mp hu_mem).2
    have huU : u ∈ U := (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1 huT₁
    let Su := 𝒮.filter fun S => u ∈ S
    let Sn := 𝒮.filter fun S => u ∉ S
    have hS_split : 𝒮.card = Su.card + Sn.card :=
      (Finset.card_filter_add_card_filter_not (fun S => u ∈ S)).symm
    have hSu_le : Su.card ≤ (U.card - 1).choose 2 := by
      have hsub : Su ⊆ (U.powersetCard 3).filter fun S => u ∈ S := fun S hS =>
        Finset.mem_filter.mpr ⟨h𝒮 (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
      exact (Finset.card_le_card hsub).trans (star_three_card U huU).le
    let W := U.erase u
    have hAB_disj : Disjoint (T₁.erase u) (T₂.erase u) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have hne_u : x ≠ u := (Finset.mem_erase.mp hx1).1
      have hxi : x ∈ T₁ ∩ T₂ :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
      rw [hu_eq, Finset.mem_singleton] at hxi
      exact hne_u hxi
    have hSn_W : Sn ⊆ W.powersetCard 3 := by
      intro S hS
      obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp (h𝒮 hS𝒮)
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hSc⟩
      exact Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hx), hSU hx⟩
    have hSn_hit : ∀ S ∈ Sn, ¬ Disjoint S (T₁.erase u) ∧ ¬ Disjoint S (T₂.erase u) := by
      intro S hS
      obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
      constructor
      · obtain ⟨x, hxS, hx1⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₁ hT₁)
        exact Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx1⟩⟩
      · obtain ⟨x, hxS, hx2⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₂ hT₂)
        exact Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx2⟩⟩
    have hSn_le : Sn.card ≤ 4 * (U.card - 3) := by
      have hb := hit_two_disjoint_three_bound W (T₁.erase u) (T₂.erase u)
        (Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1)
        (Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1)
        hAB_disj Sn hSn_W hSn_hit
      rw [Finset.card_erase_of_mem huT₁, hT₁_c, Finset.card_erase_of_mem huT₂, hT₂_c,
        Finset.card_erase_of_mem huU, show 2 * 2 = 4 by decide,
        show U.card - 1 - 2 = U.card - 3 by omega] at hb
      exact hb
    omega
  · refine common_two_core_cross_bound U (T₁ ∩ T₂) hm
      (Finset.inter_subset_left.trans (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1) hc2
      𝒮 𝒯 h𝒮 h𝒯 (by omega) hov ?_ hcross
    intro T hT
    rw [h𝒯_pair] at hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact Finset.inter_subset_left
    · rw [Finset.mem_singleton.mp hT']; exact Finset.inter_subset_right

/-- Helper for one side having a common center `u ∈ U` while `|𝒯| ≥ 3`. -/
private theorem cross_three_centered_side {k : ℕ} (U : Finset (Fin k)) (hm : 14 ≤ U.card)
    {u : Fin k} (huU : u ∈ U)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (h𝒯3 : 3 ≤ 𝒯.card) (hov : (𝒮 ∩ 𝒯).card ≤ 1)
    (hcenter : ∀ T ∈ 𝒯, u ∈ T)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    𝒮.card + 𝒯.card ≤ 2 * (U.card - 1).choose 2 := by
  obtain ⟨_, _, _, _, _, _, hl7, hl8, _, _⟩ := choose2_lower_linear hm
  let W := U.erase u
  -- Case A: 𝒯 has a second common vertex v ∈ W (common 2-core {u, v})
  by_cases hsecond : ∃ v ∈ W, ∀ T ∈ 𝒯, v ∈ T
  · obtain ⟨v, hvW, hv_all⟩ := hsecond
    have huv : u ≠ v := (Finset.mem_erase.mp hvW).1.symm
    have hvU : v ∈ U := (Finset.mem_erase.mp hvW).2
    have hEU : ({u, v} : Finset (Fin k)) ⊆ U := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huU
      · rw [Finset.mem_singleton.mp hx']; exact hvU
    refine common_two_core_cross_bound U {u, v} hm hEU (Finset.card_pair huv)
      𝒮 𝒯 h𝒮 h𝒯 (by omega) hov (fun T hT x hx => ?_) hcross
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hcenter T hT
    · rw [Finset.mem_singleton.mp hx']; exact hv_all T hT
  -- Case B: there exist T₁, T₂ ∈ 𝒯 whose 2-remainders in W are disjoint (i.e. T₁ ∩ T₂ = {u})
  · push Not at hsecond
    by_cases hdisj2 : ∃ T₁ ∈ 𝒯, ∃ T₂ ∈ 𝒯, Disjoint (T₁.erase u) (T₂.erase u)
    · obtain ⟨T₁, hT₁, T₂, hT₂, hd12⟩ := hdisj2
      let Su := 𝒮.filter fun S => u ∈ S
      let Sn := 𝒮.filter fun S => u ∉ S
      have hS_split : 𝒮.card = Su.card + Sn.card :=
        (Finset.card_filter_add_card_filter_not (fun S => u ∈ S)).symm
      have h𝒯_eq_Tu : (𝒯.filter fun T => u ∈ T) = 𝒯 :=
        Finset.filter_eq_self.mpr hcenter
      have hSuT : Su.card + 𝒯.card ≤ (U.card - 1).choose 2 + 1 := by
        have hb := star_pair_overlap_bound U huU 𝒮 𝒯 h𝒮 h𝒯 hov
        rwa [h𝒯_eq_Tu] at hb
      have hSn_W : Sn ⊆ W.powersetCard 3 := by
        intro S hS
        obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp (h𝒮 hS𝒮)
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hSc⟩
        exact Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hx), hSU hx⟩
      have hSn_hit : ∀ S ∈ Sn, ¬ Disjoint S (T₁.erase u) ∧ ¬ Disjoint S (T₂.erase u) := by
        intro S hS
        obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
        constructor
        · obtain ⟨x, hxS, hx1⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₁ hT₁)
          exact Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx1⟩⟩
        · obtain ⟨x, hxS, hx2⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₂ hT₂)
          exact Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx2⟩⟩
      have hSn_le : Sn.card ≤ 4 * (U.card - 3) := by
        have hb := hit_two_disjoint_three_bound W (T₁.erase u) (T₂.erase u)
          (Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1)
          (Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1)
          hd12 Sn hSn_W hSn_hit
        rw [Finset.card_erase_of_mem (hcenter T₁ hT₁), (Finset.mem_powersetCard.mp (h𝒯 hT₁)).2,
          Finset.card_erase_of_mem (hcenter T₂ hT₂), (Finset.mem_powersetCard.mp (h𝒯 hT₂)).2,
          Finset.card_erase_of_mem huU, show 2 * 2 = 4 by decide,
          show U.card - 1 - 2 = U.card - 3 by omega] at hb
        exact hb
      omega
    -- Case C: no second common vertex, and all 2-remainders T.erase u pairwise intersect => triangle!
    · push Not at hdisj2
      obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp (show 0 < 𝒯.card by omega)
      have hc1 : (T₁.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem (hcenter T₁ hT₁), (Finset.mem_powersetCard.mp (h𝒯 hT₁)).2]
      obtain ⟨a, b, hab, hT₁e⟩ := Finset.card_eq_two.mp hc1
      have haW : a ∈ W := Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1
        (by simp [hT₁e])
      have hbW : b ∈ W := Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₁)).1
        (by simp [hT₁e])
      obtain ⟨T₂, hT₂, hna₂⟩ := hsecond a haW
      have hna₂e : a ∉ T₂.erase u := fun h => hna₂ (Finset.mem_of_mem_erase h)
      have hb₂e : b ∈ T₂.erase u := by
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hdisj2 T₁ hT₁ T₂ hT₂)
        rw [hT₁e] at hx1
        rcases Finset.mem_insert.mp hx1 with hxa | hx1'
        · rw [hxa] at hx2; exact (hna₂e hx2).elim
        · rwa [Finset.mem_singleton.mp hx1'] at hx2
      have hc2 : ((T₂.erase u).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb₂e, Finset.card_erase_of_mem (hcenter T₂ hT₂),
          (Finset.mem_powersetCard.mp (h𝒯 hT₂)).2]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc2
      have hc_mem : c ∈ (T₂.erase u).erase b := hc_eq ▸ Finset.mem_singleton_self c
      have hbc : b ≠ c := (Finset.mem_erase.mp hc_mem).1.symm
      have hc2e : c ∈ T₂.erase u := (Finset.mem_erase.mp hc_mem).2
      have hac : a ≠ c := fun h => hna₂e (h ▸ hc2e)
      have hcW : c ∈ W :=
        Finset.erase_subset_erase u (Finset.mem_powersetCard.mp (h𝒯 hT₂)).1 hc2e
      have hT₂e : T₂.erase u = {b, c} := by
        rw [← Finset.insert_erase hb₂e, hc_eq]
      obtain ⟨T₃, hT₃, hnb₃⟩ := hsecond b hbW
      have hnb₃e : b ∉ T₃.erase u := fun h => hnb₃ (Finset.mem_of_mem_erase h)
      have ha₃e : a ∈ T₃.erase u := by
        obtain ⟨x, hx1, hx3⟩ := Finset.not_disjoint_iff.mp (hdisj2 T₁ hT₁ T₃ hT₃)
        rw [hT₁e] at hx1
        rcases Finset.mem_insert.mp hx1 with hxa | hx1'
        · rwa [hxa] at hx3
        · rw [Finset.mem_singleton.mp hx1'] at hx3; exact (hnb₃e hx3).elim
      have hc₃e : c ∈ T₃.erase u := by
        obtain ⟨x, hx2, hx3⟩ := Finset.not_disjoint_iff.mp (hdisj2 T₂ hT₂ T₃ hT₃)
        rw [hT₂e] at hx2
        rcases Finset.mem_insert.mp hx2 with hxb | hx2'
        · rw [hxb] at hx3; exact (hnb₃e hx3).elim
        · rwa [Finset.mem_singleton.mp hx2'] at hx3
      have hT₃e : T₃.erase u = {a, c} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_insert.mp hx with hxa | hx'
          · rw [hxa]; exact ha₃e
          · rw [Finset.mem_singleton.mp hx']; exact hc₃e
        · rw [Finset.card_erase_of_mem (hcenter T₃ hT₃),
            (Finset.mem_powersetCard.mp (h𝒯 hT₃)).2, Finset.card_pair hac]
      -- Every T ∈ 𝒯 has T.erase u ∈ {{a, b}, {b, c}, {a, c}}, so 𝒯.card ≤ 3 (hence = 3)
      have h𝒯_tri : 𝒯 ⊆ {insert u {a, b}, insert u {b, c}, insert u {a, c}} := by
        intro T hT
        have hTe_card : (T.erase u).card = 2 := by
          rw [Finset.card_erase_of_mem (hcenter T hT), (Finset.mem_powersetCard.mp (h𝒯 hT)).2]
        have hTe_eq_T : insert u (T.erase u) = T := Finset.insert_erase (hcenter T hT)
        by_cases haT : a ∈ T.erase u
        · obtain ⟨x, hx2, hxT⟩ := Finset.not_disjoint_iff.mp (hdisj2 T₂ hT₂ T hT)
          rw [hT₂e] at hx2
          rcases Finset.mem_insert.mp hx2 with hxb | hx2'
          · rw [hxb] at hxT
            have heq : T.erase u = {a, b} := (Finset.eq_of_subset_of_card_le
              (fun t ht => by
                rcases Finset.mem_insert.mp ht with hta | ht'
                · rw [hta]; exact haT
                · rw [Finset.mem_singleton.mp ht']; exact hxT)
              (by rw [hTe_card, Finset.card_pair hab])).symm
            rw [← hTe_eq_T, heq]; simp
          · rw [Finset.mem_singleton.mp hx2'] at hxT
            have heq : T.erase u = {a, c} := (Finset.eq_of_subset_of_card_le
              (fun t ht => by
                rcases Finset.mem_insert.mp ht with hta | ht'
                · rw [hta]; exact haT
                · rw [Finset.mem_singleton.mp ht']; exact hxT)
              (by rw [hTe_card, Finset.card_pair hac])).symm
            rw [← hTe_eq_T, heq]; simp
        · have hbT : b ∈ T.erase u := by
            obtain ⟨x, hx1, hxT⟩ := Finset.not_disjoint_iff.mp (hdisj2 T₁ hT₁ T hT)
            rw [hT₁e] at hx1
            rcases Finset.mem_insert.mp hx1 with hxa | hx1'
            · rw [hxa] at hxT; exact (haT hxT).elim
            · rwa [Finset.mem_singleton.mp hx1'] at hxT
          have hcT : c ∈ T.erase u := by
            obtain ⟨x, hx3, hxT⟩ := Finset.not_disjoint_iff.mp (hdisj2 T₃ hT₃ T hT)
            rw [hT₃e] at hx3
            rcases Finset.mem_insert.mp hx3 with hxa | hx3'
            · rw [hxa] at hxT; exact (haT hxT).elim
            · rwa [Finset.mem_singleton.mp hx3'] at hxT
          have heq : T.erase u = {b, c} := (Finset.eq_of_subset_of_card_le
            (fun t ht => by
              rcases Finset.mem_insert.mp ht with htb | ht'
              · rw [htb]; exact hbT
              · rw [Finset.mem_singleton.mp ht']; exact hcT)
            (by rw [hTe_card, Finset.card_pair hbc])).symm
          rw [← hTe_eq_T, heq]; simp
      have h𝒯_le3 : 𝒯.card ≤ 3 :=
        (Finset.card_le_card h𝒯_tri).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) _))
      let Su := 𝒮.filter fun S => u ∈ S
      let Sn := 𝒮.filter fun S => u ∉ S
      have hS_split : 𝒮.card = Su.card + Sn.card :=
        (Finset.card_filter_add_card_filter_not (fun S => u ∈ S)).symm
      have hSu_le : Su.card ≤ (U.card - 1).choose 2 := by
        have hsub : Su ⊆ (U.powersetCard 3).filter fun S => u ∈ S := fun S hS =>
          Finset.mem_filter.mpr ⟨h𝒮 (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
        exact (Finset.card_le_card hsub).trans (star_three_card U huU).le
      have hSn_W : Sn ⊆ W.powersetCard 3 := by
        intro S hS
        obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp (h𝒮 hS𝒮)
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hSc⟩
        exact Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hx), hSU hx⟩
      have hSn_tri : ∀ S ∈ Sn,
          ¬ Disjoint S ({a, b} : Finset (Fin k)) ∧
          ¬ Disjoint S ({a, c} : Finset (Fin k)) ∧
          ¬ Disjoint S ({b, c} : Finset (Fin k)) := by
        intro S hS
        obtain ⟨hS𝒮, hnu⟩ := Finset.mem_filter.mp hS
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨x, hxS, hx1⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₁ hT₁)
          have hxe : x ∈ T₁.erase u := Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx1⟩
          rw [hT₁e] at hxe; exact Finset.not_disjoint_iff.mpr ⟨x, hxS, hxe⟩
        · obtain ⟨x, hxS, hx3⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₃ hT₃)
          have hxe : x ∈ T₃.erase u := Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx3⟩
          rw [hT₃e] at hxe; exact Finset.not_disjoint_iff.mpr ⟨x, hxS, hxe⟩
        · obtain ⟨x, hxS, hx2⟩ := Finset.not_disjoint_iff.mp (hcross S hS𝒮 T₂ hT₂)
          have hxe : x ∈ T₂.erase u := Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hxS), hx2⟩
          rw [hT₂e] at hxe; exact Finset.not_disjoint_iff.mpr ⟨x, hxS, hxe⟩
      have hSn_le : Sn.card ≤ 3 * (U.card - 3) := by
        have hb := hit_triangle_pairs_bound W haW hbW hcW hab hac hbc Sn hSn_W hSn_tri
        rwa [Finset.card_erase_of_mem huU, show U.card - 1 - 2 = U.card - 3 by omega] at hb
      omega

/-- **Main Subcase B2 Theorem**: on `m ≥ 14` points, cross-intersecting 3-families `𝒮, 𝒯`
with `2 ≤ |𝒮|`, `2 ≤ |𝒯|`, and `|𝒮 ∩ 𝒯| ≤ 1` satisfy `|𝒮| + |𝒯| ≤ 2 * C(m - 1, 2)`. -/
theorem cross_three_one_overlap_bound {k : ℕ} (U : Finset (Fin k)) (hm : 14 ≤ U.card)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (h𝒮2 : 2 ≤ 𝒮.card) (h𝒯2 : 2 ≤ 𝒯.card) (hov : (𝒮 ∩ 𝒯).card ≤ 1)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    𝒮.card + 𝒯.card ≤ 2 * (U.card - 1).choose 2 := by
  have hcross_symm : ∀ T ∈ 𝒯, ∀ S ∈ 𝒮, ¬ Disjoint T S :=
    fun T hT S hS hd => hcross S hS T hT hd.symm
  have hov_symm : (𝒯 ∩ 𝒮).card ≤ 1 := by rwa [Finset.inter_comm]
  by_cases h𝒯_eq2 : 𝒯.card = 2
  · exact cross_three_card_two_side U hm 𝒮 𝒯 h𝒮 h𝒯 h𝒯_eq2 hov hcross
  · by_cases h𝒮_eq2 : 𝒮.card = 2
    · rw [Nat.add_comm]
      exact cross_three_card_two_side U hm 𝒯 𝒮 h𝒯 h𝒮 h𝒮_eq2 hov_symm hcross_symm
    · have h𝒮3 : 3 ≤ 𝒮.card := by omega
      have h𝒯3 : 3 ≤ 𝒯.card := by omega
      by_cases hcT : ∃ u ∈ U, ∀ T ∈ 𝒯, u ∈ T
      · obtain ⟨u, huU, huT⟩ := hcT
        exact cross_three_centered_side U hm huU 𝒮 𝒯 h𝒮 h𝒯 h𝒯3 hov huT hcross
      · by_cases hcS : ∃ w ∈ U, ∀ S ∈ 𝒮, w ∈ S
        · obtain ⟨w, hwU, hwS⟩ := hcS
          rw [Nat.add_comm]
          exact cross_three_centered_side U hm hwU 𝒯 𝒮 h𝒯 h𝒮 h𝒮3 hov_symm hwS hcross_symm
        · push Not at hcT hcS
          have hbS := no_center_cross_bound U hm 𝒮 𝒯 h𝒮 h𝒯 h𝒯3 hcT hcross
          have hbT := no_center_cross_bound U hm 𝒯 𝒮 h𝒯 h𝒮 h𝒮3 hcS hcross_symm
          omega

/-- **Main Subcase B1 Theorem**: on `m ≥ 14` points, nonempty disjoint cross-intersecting
3-families `𝒮, 𝒯` satisfy `|𝒮| + |𝒯| ≤ C(m, 3) - C(m - 3, 3)`. -/
theorem cross_three_disjoint_bound {k : ℕ} (U : Finset (Fin k)) (hm : 14 ≤ U.card)
    (𝒮 𝒯 : Finset (Finset (Fin k)))
    (h𝒮 : 𝒮 ⊆ U.powersetCard 3) (h𝒯 : 𝒯 ⊆ U.powersetCard 3)
    (h𝒮1 : 1 ≤ 𝒮.card) (h𝒯1 : 1 ≤ 𝒯.card) (hdisj : Disjoint 𝒮 𝒯)
    (hcross : ∀ S ∈ 𝒮, ∀ T ∈ 𝒯, ¬ Disjoint S T) :
    𝒮.card + 𝒯.card ≤ U.card.choose 3 - (U.card - 3).choose 3 := by
  by_cases h𝒯_eq1 : 𝒯.card = 1
  · obtain ⟨T₀, h𝒯_sing⟩ := Finset.card_eq_one.mp h𝒯_eq1
    have hT₀ : T₀ ∈ 𝒯 := h𝒯_sing ▸ Finset.mem_singleton_self T₀
    have hT₀3 : T₀ ∈ U.powersetCard 3 := h𝒯 hT₀
    obtain ⟨hT₀U, hT₀c⟩ := Finset.mem_powersetCard.mp hT₀3
    have hT₀_not𝒮 : T₀ ∉ 𝒮 := fun h => Finset.disjoint_left.mp hdisj h hT₀
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < T₀.card by omega)
    have hins : insert T₀ 𝒮 ⊆ U.powersetCard 3 \ (U \ T₀).powersetCard 3 := by
      intro X hX
      rcases Finset.mem_insert.mp hX with hXT | hX𝒮
      · rw [hXT]
        exact (hit_set_three_mem_iff U T₀ T₀).mpr ⟨hT₀3, Finset.not_disjoint_iff.mpr ⟨x₀, hx₀, hx₀⟩⟩
      · exact (hit_set_three_mem_iff U T₀ X).mpr ⟨h𝒮 hX𝒮, hcross X hX𝒮 T₀ hT₀⟩
    have hc := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hT₀_not𝒮, hit_set_three_card U T₀ hT₀U, hT₀c] at hc
    omega
  · by_cases h𝒮_eq1 : 𝒮.card = 1
    · obtain ⟨S₀, h𝒮_sing⟩ := Finset.card_eq_one.mp h𝒮_eq1
      have hS₀ : S₀ ∈ 𝒮 := h𝒮_sing ▸ Finset.mem_singleton_self S₀
      have hS₀3 : S₀ ∈ U.powersetCard 3 := h𝒮 hS₀
      obtain ⟨hS₀U, hS₀c⟩ := Finset.mem_powersetCard.mp hS₀3
      have hS₀_not𝒯 : S₀ ∉ 𝒯 := fun h => Finset.disjoint_left.mp hdisj hS₀ h
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < S₀.card by omega)
      have hins : insert S₀ 𝒯 ⊆ U.powersetCard 3 \ (U \ S₀).powersetCard 3 := by
        intro X hX
        rcases Finset.mem_insert.mp hX with hXS | hX𝒯
        · rw [hXS]
          exact (hit_set_three_mem_iff U S₀ S₀).mpr ⟨hS₀3, Finset.not_disjoint_iff.mpr ⟨x₀, hx₀, hx₀⟩⟩
        · exact (hit_set_three_mem_iff U S₀ X).mpr
            ⟨h𝒯 hX𝒯, fun hd => hcross S₀ hS₀ X hX𝒯 hd.symm⟩
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hS₀_not𝒯, hit_set_three_card U S₀ hS₀U, hS₀c] at hc
      omega
    · have hov0 : (𝒮 ∩ 𝒯).card ≤ 1 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
      exact (cross_three_one_overlap_bound U hm 𝒮 𝒯 h𝒮 h𝒯 (by omega) (by omega) hov0 hcross).trans
        (b1_two_le_ident hm)

/-! ## Section 6: Link Bound for Case C (`shifted_three_link_bound`) -/

/-- **Case C Link Theorem**: Let `15 ≤ n` (`n = k - 1`), `z₀ : Fin n`, and `ℱ₁` be an
intersecting 3-family on `Fin n` such that:
1. shifting any member missing `z₀` onto `z₀` stays in `ℱ₁`;
2. every `T ∈ ℱ₁` hits `C ∪ {u₁}` and `C ∪ {u₂}` where `C ⊆ univ.erase z₀` has size 3 and
   `u₁ ≠ u₂` lie in `univ.erase z₀ \ C` (corresponding to `{1,2,3,4}` and `{1,2,3,5}`).
Then `ℱ₁.card ≤ (n - 1).choose 2 - (n - 4).choose 2 + 1`. -/
theorem shifted_three_link_bound {n : ℕ} (hn : 15 ≤ n) (z₀ : Fin n)
    (C : Finset (Fin n)) (u₁ u₂ : Fin n)
    (hCz : z₀ ∉ C) (hCc : C.card = 3)
    (hu₁z : u₁ ≠ z₀) (hu₂z : u₂ ≠ z₀) (hu₁C : u₁ ∉ C) (hu₂C : u₂ ∉ C) (hu₁₂ : u₁ ≠ u₂)
    (ℱ₁ : Finset (Finset (Fin n)))
    (hℱ₁ : ℱ₁ ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3)
    (hint : ∀ T₁ ∈ ℱ₁, ∀ T₂ ∈ ℱ₁, ¬ Disjoint T₁ T₂)
    (hshift₀ : ∀ B ∈ ℱ₁, z₀ ∉ B → ∀ w ∈ B, insert z₀ (B.erase w) ∈ ℱ₁)
    (hhit₁ : ∀ T ∈ ℱ₁, ¬ Disjoint T (insert u₁ C))
    (hhit₂ : ∀ T ∈ ℱ₁, ¬ Disjoint T (insert u₂ C)) :
    ℱ₁.card ≤ (n - 1).choose 2 - (n - 4).choose 2 + 1 := by
  let V : Finset (Fin n) := Finset.univ.erase z₀
  have hVc : V.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin]
  let ℋ := ℱ₁.filter fun T => z₀ ∈ T
  let 𝒢 := ℱ₁.filter fun T => z₀ ∉ T
  have hpart : ℱ₁.card = ℋ.card + 𝒢.card :=
    (Finset.card_filter_add_card_filter_not (fun T => z₀ ∈ T)).symm
  let ℋ' := ℋ.image fun T => T.erase z₀
  have hℋ_card : ℋ.card = ℋ'.card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
  have hℋ'_sub : ℋ' ⊆ V.powersetCard 2 := by
    intro E hE
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hTℱ, hzT⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase z₀ (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem hzT, (Finset.mem_powersetCard.mp (hℱ₁ hTℱ)).2]
  have hℋ'_hit_𝒢 : ∀ E ∈ ℋ', ∀ B ∈ 𝒢, ¬ Disjoint E B := by
    intro E hE B hB hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hTℱ, hzT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hBℱ, hnzB⟩ := Finset.mem_filter.mp hB
    apply hint T hTℱ B hBℱ
    rw [← Finset.insert_erase hzT]
    refine Finset.disjoint_insert_left.mpr ⟨hnzB, hd⟩
  -- Arithmetic helper for 2-choose differences on n ≥ 15
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h_arith2 :
      ((14 + x).choose 2 - (12 + x).choose 2 + 1) + 4 ≤
        (14 + x).choose 2 - (11 + x).choose 2 + 1 ∧
      ((14 + x).choose 2 - (12 + x).choose 2) + (11 + x) ≤
        (14 + x).choose 2 - (11 + x).choose 2 + 1 := by
    have hle1 : (12 + x).choose 2 ≤ (14 + x).choose 2 := Nat.choose_le_choose _ (by omega)
    have hle2 : (11 + x).choose 2 ≤ (14 + x).choose 2 := Nat.choose_le_choose _ (by omega)
    have e12 : 2 * (12 + x).choose 2 = (12 + x) * (11 + x) := p2_add 12 x (by decide)
    have e11 : 2 * (11 + x).choose 2 = (11 + x) * (10 + x) := p2_add 11 x (by decide)
    have hdiff : (12 + x).choose 2 = (11 + x).choose 2 + (11 + x) := by
      have h2 : 2 * (12 + x).choose 2 = 2 * ((11 + x).choose 2 + (11 + x)) := by
        calc
          2 * (12 + x).choose 2 = (12 + x) * (11 + x) := e12
          _ = (11 + x) * (10 + x) + 2 * (11 + x) := by ring
          _ = 2 * (11 + x).choose 2 + 2 * (11 + x) := by rw [e11]
          _ = 2 * ((11 + x).choose 2 + (11 + x)) := by ring
      omega
    omega
  rw [show 15 + x - 1 = 14 + x by omega, show 15 + x - 4 = 11 + x by omega]
  rw [show 15 + x - 1 = 14 + x by omega] at hVc
  -- Case 1: 𝒢.card = 0
  by_cases h𝒢0 : 𝒢.card = 0
  · have hCV : C ⊆ V := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h => hCz (h ▸ hy), Finset.mem_univ y⟩
    let H_in := ℋ'.filter fun E => ¬ Disjoint E C
    let H_out := ℋ'.filter fun E => Disjoint E C
    have hH_split : H_out.card + H_in.card = ℋ'.card :=
      Finset.card_filter_add_card_filter_not (fun E => Disjoint E C)
    have hHin_le : H_in.card ≤ (14 + x).choose 2 - (11 + x).choose 2 := by
      have hb := hit_set_two_bound V C hCV H_in
        (Finset.filter_subset _ ℋ' |>.trans hℋ'_sub)
        (fun E hE => (Finset.mem_filter.mp hE).2)
      rwa [hVc, hCc, show 14 + x - 3 = 11 + x by omega] at hb
    have hHout_sub : H_out ⊆ {{u₁, u₂}} := by
      intro E hE
      obtain ⟨hEℋ', hdEC⟩ := Finset.mem_filter.mp hE
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hEℋ'
      obtain ⟨hTℱ, hzT⟩ := Finset.mem_filter.mp hT
      have hEc : (T.erase z₀).card = 2 := (Finset.mem_powersetCard.mp (hℋ'_sub hEℋ')).2
      have hu₁E : u₁ ∈ T.erase z₀ := by
        obtain ⟨y, hyT, hy1⟩ := Finset.not_disjoint_iff.mp (hhit₁ T hTℱ)
        rcases Finset.mem_insert.mp hy1 with hyu | hyC
        · rw [hyu] at hyT; exact Finset.mem_erase.mpr ⟨hu₁z, hyT⟩
        · have hne : y ≠ z₀ := fun h => hCz (h ▸ hyC)
          exact (Finset.disjoint_left.mp hdEC (Finset.mem_erase.mpr ⟨hne, hyT⟩) hyC).elim
      have hu₂E : u₂ ∈ T.erase z₀ := by
        obtain ⟨y, hyT, hy2⟩ := Finset.not_disjoint_iff.mp (hhit₂ T hTℱ)
        rcases Finset.mem_insert.mp hy2 with hyu | hyC
        · rw [hyu] at hyT; exact Finset.mem_erase.mpr ⟨hu₂z, hyT⟩
        · have hne : y ≠ z₀ := fun h => hCz (h ▸ hyC)
          exact (Finset.disjoint_left.mp hdEC (Finset.mem_erase.mpr ⟨hne, hyT⟩) hyC).elim
      have heq : T.erase z₀ = {u₁, u₂} := (Finset.eq_of_subset_of_card_le
        (fun t ht => by
          rcases Finset.mem_insert.mp ht with htu | ht'
          · rw [htu]; exact hu₁E
          · rw [Finset.mem_singleton.mp ht']; exact hu₂E)
        (by rw [hEc, Finset.card_pair hu₁₂])).symm
      exact Finset.mem_singleton.mpr heq
    have hHout_le : H_out.card ≤ 1 :=
      (Finset.card_le_card hHout_sub).trans (by simp)
    omega
  -- Case 2: 𝒢.card = 1
  · by_cases h𝒢1 : 𝒢.card = 1
    · obtain ⟨B₀, h𝒢_sing⟩ := Finset.card_eq_one.mp h𝒢1
      have hB₀ : B₀ ∈ 𝒢 := h𝒢_sing ▸ Finset.mem_singleton_self B₀
      obtain ⟨hB₀ℱ, hnzB₀⟩ := Finset.mem_filter.mp hB₀
      have hB₀V : B₀ ⊆ V := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => hnzB₀ (h ▸ hy), Finset.mem_univ y⟩
      have hB₀c : B₀.card = 3 := (Finset.mem_powersetCard.mp (hℱ₁ hB₀ℱ)).2
      have hℋ'_le : ℋ'.card ≤ (14 + x).choose 2 - (11 + x).choose 2 := by
        have hb := hit_set_two_bound V B₀ hB₀V ℋ' hℋ'_sub (fun E hE => hℋ'_hit_𝒢 E hE B₀ hB₀)
        rwa [hVc, hB₀c, show 14 + x - 3 = 11 + x by omega] at hb
      omega
    -- Case 3: 𝒢.card ≥ 2 => every two distinct members of 𝒢 meet in 2 points!
    · have h𝒢_card3 : ∀ B ∈ 𝒢, B.card = 3 :=
        fun B hB => (Finset.mem_powersetCard.mp (hℱ₁ (Finset.mem_filter.mp hB).1)).2
      have h𝒢_pair2 : ∀ B₁ ∈ 𝒢, ∀ B₂ ∈ 𝒢, B₁ ≠ B₂ → (B₁ ∩ B₂).card = 2 := by
        intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨hB₁ℱ, hnz₁⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨hB₂ℱ, hnz₂⟩ := Finset.mem_filter.mp hB₂
        have hlt3 : (B₁ ∩ B₂).card < 3 := by
          by_contra hge
          have heq := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_left : B₁ ∩ B₂ ⊆ B₁)
            (by rw [h𝒢_card3 B₁ hB₁]; omega)
          have heq' := Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_right : B₁ ∩ B₂ ⊆ B₂)
            (by rw [h𝒢_card3 B₂ hB₂, heq, h𝒢_card3 B₁ hB₁])
          exact hne (heq.symm.trans heq')
        by_contra hne2
        have hle1 : (B₁ ∩ B₂).card ≤ 1 := by omega
        -- Pick w ∈ B₁ such that B₁.erase w is disjoint from B₂
        have hex_w : ∃ w ∈ B₁, Disjoint (B₁.erase w) B₂ := by
          by_cases hc0 : (B₁ ∩ B₂).card = 0
          · have hd : Disjoint B₁ B₂ :=
              Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc0)
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < B₁.card by rw [h𝒢_card3 B₁ hB₁]; decide)
            exact ⟨w, hw, hd.mono_left (Finset.erase_subset w B₁)⟩
          · obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (show (B₁ ∩ B₂).card = 1 by omega)
            have hw_mem : w ∈ B₁ ∩ B₂ := hw_eq ▸ Finset.mem_singleton_self w
            refine ⟨w, (Finset.mem_inter.mp hw_mem).1, Finset.disjoint_left.mpr fun y hy1 hy2 => ?_⟩
            have hne_w : y ≠ w := (Finset.mem_erase.mp hy1).1
            have hyi : y ∈ B₁ ∩ B₂ := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hy1).2, hy2⟩
            rw [hw_eq, Finset.mem_singleton] at hyi
            exact hne_w hyi
        obtain ⟨w, hwB₁, hdisj_w⟩ := hex_w
        have hsh : insert z₀ (B₁.erase w) ∈ ℱ₁ := hshift₀ B₁ hB₁ℱ hnz₁ w hwB₁
        exact hint (insert z₀ (B₁.erase w)) hsh B₂ hB₂ℱ
          (Finset.disjoint_insert_left.mpr ⟨hnz₂, hdisj_w⟩)
      obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := Finset.one_lt_card.mp (show 1 < 𝒢.card by omega)
      let E₀ := B₁ ∩ B₂
      have hE₀c : E₀.card = 2 := h𝒢_pair2 B₁ hB₁ B₂ hB₂ hne12
      have hE₀V : E₀ ⊆ V := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hB₁).2 (h ▸ Finset.inter_subset_left hy),
          Finset.mem_univ y⟩
      -- Bound ℋ' using B₁ and B₂
      let H_in := ℋ'.filter fun E => ¬ Disjoint E E₀
      let H_out := ℋ'.filter fun E => Disjoint E E₀
      have hH_split : H_out.card + H_in.card = ℋ'.card :=
        Finset.card_filter_add_card_filter_not (fun E => Disjoint E E₀)
      have hHin_le : H_in.card ≤ (14 + x).choose 2 - (12 + x).choose 2 := by
        have hb := hit_set_two_bound V E₀ hE₀V H_in
          (Finset.filter_subset _ ℋ' |>.trans hℋ'_sub)
          (fun E hE => (Finset.mem_filter.mp hE).2)
        rwa [hVc, hE₀c, show 14 + x - 2 = 12 + x by omega] at hb
      have hc1 : (B₁ \ E₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, h𝒢_card3 B₁ hB₁, hE₀c]
      have hc2 : (B₂ \ E₀).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, h𝒢_card3 B₂ hB₂, hE₀c]
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hc2
      have ha_mem : a ∈ B₁ \ E₀ := ha_eq ▸ Finset.mem_singleton_self a
      have hb_mem : b ∈ B₂ \ E₀ := hb_eq ▸ Finset.mem_singleton_self b
      have hab : a ≠ b := fun h =>
        (Finset.mem_sdiff.mp ha_mem).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha_mem).1,
            h ▸ (Finset.mem_sdiff.mp hb_mem).1⟩)
      have hHout_eq : ∀ E ∈ H_out, E = {a, b} := by
        intro E hE
        obtain ⟨hEℋ', hdEE₀⟩ := Finset.mem_filter.mp hE
        have hEc : E.card = 2 := (Finset.mem_powersetCard.mp (hℋ'_sub hEℋ')).2
        have haE : a ∈ E := by
          obtain ⟨y, hyE, hy1⟩ := Finset.not_disjoint_iff.mp (hℋ'_hit_𝒢 E hEℋ' B₁ hB₁)
          have hym : y ∈ B₁ \ E₀ := Finset.mem_sdiff.mpr ⟨hy1, Finset.disjoint_left.mp hdEE₀ hyE⟩
          rw [ha_eq, Finset.mem_singleton] at hym
          exact hym ▸ hyE
        have hbE : b ∈ E := by
          obtain ⟨y, hyE, hy2⟩ := Finset.not_disjoint_iff.mp (hℋ'_hit_𝒢 E hEℋ' B₂ hB₂)
          have hym : y ∈ B₂ \ E₀ := Finset.mem_sdiff.mpr ⟨hy2, Finset.disjoint_left.mp hdEE₀ hyE⟩
          rw [hb_eq, Finset.mem_singleton] at hym
          exact hym ▸ hyE
        exact (Finset.eq_of_subset_of_card_le
          (fun t ht => by
            rcases Finset.mem_insert.mp ht with hta | ht'
            · rw [hta]; exact haE
            · rw [Finset.mem_singleton.mp ht']; exact hbE)
          (by rw [hEc, Finset.card_pair hab])).symm
      have hHout_le1 : H_out.card ≤ 1 := by
        have hsub : H_out ⊆ {{a, b}} := fun E hE => Finset.mem_singleton.mpr (hHout_eq E hE)
        exact (Finset.card_le_card hsub).trans (by simp)
      by_cases hallE : ∀ B ∈ 𝒢, E₀ ⊆ B
      · by_cases h𝒢2 : 𝒢.card = 2
        · omega
        · have h𝒢_sub : 𝒢 ⊆ (V.powersetCard 3).filter fun B => E₀ ⊆ B := by
            intro B hB
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, h𝒢_card3 B hB⟩, hallE B hB⟩
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hB).2 (h ▸ hy), Finset.mem_univ y⟩
          have h𝒢_le : 𝒢.card ≤ 12 + x := by
            have hb := (Finset.card_le_card h𝒢_sub).trans
              (three_containing_pair_card V E₀ hE₀V hE₀c)
            rw [hVc] at hb
            omega
          -- When 𝒢.card ≥ 3, pick B₃ ∉ {B₁, B₂}; H_out must be empty!
          have hrem_pos : 0 < (𝒢 \ {B₁, B₂}).card := by
            have hsub12 : ({B₁, B₂} : Finset _) ⊆ 𝒢 := by
              intro X hX; rcases Finset.mem_insert.mp hX with hXB | hX'
              · rw [hXB]; exact hB₁
              · rw [Finset.mem_singleton.mp hX']; exact hB₂
            rw [Finset.card_sdiff_of_subset hsub12, Finset.card_pair hne12]
            omega
          obtain ⟨B₃, hB₃_mem⟩ := Finset.card_pos.mp hrem_pos
          have hB₃ : B₃ ∈ 𝒢 := (Finset.mem_sdiff.mp hB₃_mem).1
          have hne31 : B₃ ≠ B₁ := fun h => (Finset.mem_sdiff.mp hB₃_mem).2 (by simp [h])
          have hne32 : B₃ ≠ B₂ := fun h => (Finset.mem_sdiff.mp hB₃_mem).2 (by simp [h])
          have hc3 : (B₃ \ E₀).card = 1 := by
            rw [Finset.card_sdiff_of_subset (hallE B₃ hB₃), h𝒢_card3 B₃ hB₃, hE₀c]
          obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc3
          have hca : c ≠ a := by
            intro h; apply hne31
            have h1 := Finset.union_sdiff_of_subset (hallE B₃ hB₃)
            have h2 := Finset.union_sdiff_of_subset (Finset.inter_subset_left : E₀ ⊆ B₁)
            rw [← h1, ← h2, hc_eq, ha_eq, h]
          have hcb : c ≠ b := by
            intro h; apply hne32
            have h1 := Finset.union_sdiff_of_subset (hallE B₃ hB₃)
            have h2 := Finset.union_sdiff_of_subset (Finset.inter_subset_right : E₀ ⊆ B₂)
            rw [← h1, ← h2, hc_eq, hb_eq, h]
          have hHout_zero : H_out.card = 0 := by
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun E hE => ?_)
            obtain ⟨hEℋ', hdEE₀⟩ := Finset.mem_filter.mp hE
            obtain ⟨y, hyE, hy3⟩ := Finset.not_disjoint_iff.mp (hℋ'_hit_𝒢 E hEℋ' B₃ hB₃)
            have hym : y ∈ B₃ \ E₀ := Finset.mem_sdiff.mpr ⟨hy3, Finset.disjoint_left.mp hdEE₀ hyE⟩
            rw [hc_eq, Finset.mem_singleton] at hym
            rw [hHout_eq E hE, hym] at hyE
            simp [hca, hcb] at hyE
          -- Wait: 𝒢.card ≤ V.card - 2 = (14 + x) - 2 = 12 + x? Wait: V.card = 14 + x, V.card - 2 = 12 + x!
          have h_exact : ((14 + x).choose 2 - (12 + x).choose 2) + (12 + x) =
              (14 + x).choose 2 - (11 + x).choose 2 + 1 := by
            have hle1 : (12 + x).choose 2 ≤ (14 + x).choose 2 := Nat.choose_le_choose _ (by omega)
            have e12 : 2 * (12 + x).choose 2 = (12 + x) * (11 + x) := p2_add 12 x (by decide)
            have e11 : 2 * (11 + x).choose 2 = (11 + x) * (10 + x) := p2_add 11 x (by decide)
            have hdiff : (12 + x).choose 2 = (11 + x).choose 2 + (11 + x) := by
              have h2 : 2 * (12 + x).choose 2 = 2 * ((11 + x).choose 2 + (11 + x)) := by
                calc
                  2 * (12 + x).choose 2 = (12 + x) * (11 + x) := e12
                  _ = (11 + x) * (10 + x) + 2 * (11 + x) := by ring
                  _ = 2 * (11 + x).choose 2 + 2 * (11 + x) := by rw [e11]
                  _ = 2 * ((11 + x).choose 2 + (11 + x)) := by ring
              omega
            omega
          omega
      · push Not at hallE
        obtain ⟨B₃, hB₃, hnotE⟩ := hallE
        obtain ⟨_, h𝒢_le4, _⟩ :=
          three_pairwise_two_four 𝒢 h𝒢_card3 h𝒢_pair2 hB₁ hB₂ hB₃ hne12 hnotE
        omega

end K4.Cap

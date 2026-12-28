import K4.Weighted.Equivalence
import K4.Eleven.OneWeight

/-!
# Unconditional Formalization of the `K = 4` Stahl Conjecture for `n ≤ 11` and `(11, 4, 45) = 126`

This top-level module removes **all** unproved external assumptions (`HMto`, `Schrijver`, and
the `PaletteAssignment 11 37` test hypothesis) for ground sets `8 ≤ n ≤ 11`, establishing:
- `through_ten_unconditional : K4.Stahl.Through 10`
- `through_eleven_unconditional : K4.Stahl.Through 11`
- `stahl_kg11_4 : ∀ s : ℕ, 0 < s → K4.Sieve.Exact (n := 11) (fun _ => s) (11 * ((s - 1) / 4) + 3 + 2 * ((s - 1) % 4 + 1))`
- `stahl_11_4_45_eq_126 : K4.Sieve.Exact (n := 11) (fun _ => 45) 126`
-/

/-- Transparent alias exposing `K4.Stahl.Exact` also under `K4.Sieve.Exact`. -/
abbrev K4.Sieve.Exact {n : ℕ} (D : K4.Vertex n → ℕ) (b : ℕ) : Prop :=
  K4.Stahl.Exact D b

namespace K4.Eleven

open K4.Sieve

/-- Bounded-ground-set failure predicate (`8 ≤ n ≤ 11`) closed under `K4.Sieve.peel`. -/
def Failure11 (u : ℕ) : Prop :=
  ∃ (n d : ℕ) (w : PointWeight n) (P : PaletteAssignment n u),
    n ≤ 11 ∧ 8 ≤ n ∧ (∑ i, w i) = d ∧ u = colors n d ∧ Separated P ∧
    shortfall (weightedDemand 1 w) P ≤ allowance d

/-- Unconditional exclusion of any `Failure11` instance on `8 ≤ n ≤ 11`. -/
theorem no_failure_11 : ¬ ∃ u, Failure11 u := by
  classical
  intro bad
  let u := Nat.find bad
  have mini : ∀ t < u, ¬ Failure11 t := fun _ h => Nat.find_min bad h
  have hf : Failure11 u := Nat.find_spec bad
  obtain ⟨n, d, w, P, hn11, hn8, hw, hu, hp, hl⟩ := hf
  have hc : u = n - 7 + d := hu
  have hl2 : shortfall (weightedDemand 1 w) P ≤ 2 := by
    unfold allowance delta at hl
    split_ifs at hl <;> omega
  have hn10 : 10 ≤ n := by
    by_contra hn_small
    rcases (show n = 8 ∨ n = 9 by omega) with rfl | rfl
    · have h8 := K4.eight w P (by omega) hp
      omega
    · have h9 := K4.nine w P (by omega) hp
      omega
  have prev : ∀ (c : Fin u) (x : Fin n),
      1 ≤ outside P c x ∧ (2 ≤ d → d ≤ 3 → outside P c x ≤ 1 → w x = 0) := by
    intro c x
    by_contra! h
    obtain ⟨m, v, Q, sep, cost, branch⟩ := peel w P hp c x
    unfold colors at hu
    apply mini (u - 1) (by omega)
    refine ⟨m, ∑ i, v i, v, Q, by omega, by omega, rfl, ?_, sep, ?_⟩
    · unfold colors
      omega
    · unfold allowance delta at hl ⊢
      split at hl <;> split <;> try omega
      all_goals split_ifs at * <;> omega
  by_cases hd1 : d ≤ 1
  · rcases (show n = 10 ∨ n = 11 by omega) with rfl | rfl
    · have h10 := ten_low w P hd1 hw hu hp
      omega
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · have hu4 : u = 4 := by unfold colors at hu; omega
        clear_value u
        subst hu4
        have h0 := eleven_low_zero w P hp
        omega
      · have hu5 : u = 5 := by unfold colors at hu; omega
        clear_value u
        subst hu5
        have h1 := eleven_one_shortfall w hw P hp
        omega
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨H, z, near, source⟩ := classify P (by omega)
    have single : ∀ c ∈ H, outside P c (z c) = 1 :=
      fun c hc => Nat.le_antisymm (near c hc) (prev c (z c)).1
    have hH : ∀ c ∈ H, (colorClass P c).card ≤ hm n :=
      fun c hc => one_exception _ (colorClass_isIntersecting _ hp c) (z c) (single c hc)
    have hG : ∀ c ∈ Hᶜ, (colorClass P c).card ≤ general n :=
      fun c hc => general_9_11 (by omega) hn11 _ (colorClass_isIntersecting _ hp c) (source c hc)
    have hR : RestrictedBound P H := by
      intro m hm9 e g hg c
      have hm_le : m ≤ n := by
        have hcard := Fintype.card_le_of_embedding e
        rw [Fintype.card_fin, Fintype.card_fin] at hcard
        exact hcard
      have hin : g c ∈ Finset.univ.map g := Finset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩
      have hgc : g c ∉ removed g := fun h => (Finset.mem_sdiff.mp h).2 hin
      rw [hg] at hgc
      by_contra! hgt
      have hret := K4.Shape.retained_general P hp e g c
        (source _ (Finset.mem_compl.mpr hgc)) (by omega) (by omega)
      exact (Nat.not_le.mpr hgt)
        (general_9_11 hm9 (by omega) _ (colorClass_isIntersecting _ (hp.restrict e g) c) hret)
    have center : d ≤ 3 → ∀ c ∈ H, w (z c) = 0 :=
      fun hd3 c hc => (prev c (z c)).2 hd2 hd3 (near c hc)
    rw [allowance, ite_eq_right hd1] at hl
    obtain ⟨_, m, e, _, _, h12, _⟩ := reduce w P hp H z (by omega) hd2 hw hu near hH hG hR
      (fun hd3 => zero_paid w z H (center hd3)) hl
    have hm_le : m ≤ n := by
      have hcard := Fintype.card_le_of_embedding e
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      exact hcard
    omega

/-- Unconditional exclusion of lossless `(n - 7 + D)`-colorings on `8 ≤ n ≤ 11`. -/
theorem no_lossless_11 : ¬ ∃ t, K4.Stahl.Lossless 11 t := by
  rintro ⟨t, n, w, P, hn11, hn8, ht, hp, hl⟩
  exact no_failure_11 ⟨t, n, ∑ i, w i, w, P, hn11, hn8, rfl, ht, hp,
    by rw [hl]; exact Nat.zero_le _⟩

end K4.Eleven

/-- Unconditional full weighted Stahl formula through `n = 11`:
for `8 ≤ n ≤ 11`, any `w : PointWeight n`, `q ≥ 0`, and `1 ≤ r ≤ 4`,
`χ_w(KG(n, 4)) = (∑ i, w i) + n * q + (n - 8) + 2 * r`. -/
theorem through_eleven_unconditional : K4.Stahl.Through 11 := by
  intro n hnb hn w q r hr h4
  refine ⟨K4.Stahl.upper hn w q r h4, ?_⟩
  intro t P hp
  by_contra! ht
  rw [K4.Stahl.raised_demand] at hp
  have he : K4.weightedDemand r (K4.Stahl.raised w q) =
      fun A => K4.weightedDemand 1 (K4.Stahl.raised w q) A + (r - 1) := by
    funext A
    unfold K4.weightedDemand
    omega
  rw [he] at hp
  obtain ⟨_, Q, hq⟩ := K4.Stahl.lower_many hn _ _ _ hp
  let v := K4.Stahl.raised w q
  have hk : t - 2 * (r - 1) ≤ K4.Sieve.colors n (∑ i, v i) := by
    unfold v
    rw [K4.Stahl.raised_sum]
    unfold K4.Stahl.target at ht
    unfold K4.Sieve.colors
    omega
  let e := Fin.castLEEmb hk
  apply K4.Eleven.no_lossless_11
  refine ⟨_, n, v, fun A => (Q A).map e, hnb, hn, rfl, ?_, ?_⟩
  · exact fun _ _ h => (Finset.disjoint_map e).mpr (hq.2 h)
  · simp [K4.shortfall, hq.1, v]

/-- Unconditional full weighted Stahl formula through `n = 10`. -/
theorem through_ten_unconditional : K4.Stahl.Through 10 :=
  K4.Stahl.through_ten K4.Eleven.hmto_10

/-- Unconditional exact multichromatic number of `KG(11, 4)` for every positive multiplicity `s`:
`χ_s(KG(11, 4)) = 11 * ((s - 1) / 4) + 3 + 2 * ((s - 1) % 4 + 1)`. -/
theorem stahl_kg11_4 :
    ∀ s : ℕ, 0 < s →
      K4.Sieve.Exact (n := 11) (fun _ => s)
        (11 * ((s - 1) / 4) + 3 + 2 * ((s - 1) % 4 + 1)) := by
  intro s hs
  let q := (s - 1) / 4
  let r := (s - 1) % 4 + 1
  have h := through_eleven_unconditional (n := 11) le_rfl (by decide) (fun _ => 0) q r
    (by omega) (by omega)
  have hdemand : K4.weightedDemand (n := 11) (4 * q + r) (fun _ => 0) = fun _ => s := by
    funext A
    have hqr : 4 * q + r = s := by omega
    simp [K4.weightedDemand, hqr]
  have htarget : K4.Stahl.target (n := 11) (fun _ => 0) q r = 11 * q + 3 + 2 * r := by
    unfold K4.Stahl.target
    simp
  rw [hdemand, htarget] at h
  exact h

/-- Unconditional resolution of the van den Heuvel–Xu open problem (`arXiv:2407.05730v2`, p. 4):
`χ_{45}(KG(11, 4)) = 126`. -/
theorem stahl_11_4_45_eq_126 : K4.Sieve.Exact (n := 11) (fun _ => 45) 126 :=
  stahl_kg11_4 45 (by decide)

namespace K4.Stahl

export _root_ (through_ten_unconditional through_eleven_unconditional stahl_kg11_4 stahl_11_4_45_eq_126)

end K4.Stahl

#check @through_ten_unconditional
#check @through_eleven_unconditional
#check @stahl_kg11_4
#check @stahl_11_4_45_eq_126

#print axioms K4.Eleven.shadow_iterate_initSeg
#print axioms K4.Eleven.iterated_kk_fin
#print axioms K4.Eleven.shadow_card_ge_of_witness
#print axioms K4.Eleven.evalJumps_sound
#print axioms K4.Eleven.kk_7_3_2_le
#print axioms K4.Eleven.kk_7_4_3_le
#print axioms K4.Eleven.kk_8_4_2_le
#print axioms K4.Eleven.kk_8_5_2_le
#print axioms K4.Eleven.kk_8_5_3_le
#print axioms K4.Eleven.kk_8_6_3_le
#print axioms K4.Eleven.kk_9_5_2_le
#print axioms K4.Eleven.kk_9_5_3_le
#print axioms K4.Eleven.kk_9_6_3_le
#print axioms K4.Eleven.kk_10_6_3_le
#print axioms K4.Eleven.family_cross_shadow
#print axioms K4.Eleven.sum_deg_eq_four_mul
#print axioms K4.Eleven.exists_max_deg
#print axioms K4.Eleven.exists_max_codeg
#print axioms K4.Eleven.single_point_shadow
#print axioms K4.Eleven.hm_ten
#print axioms K4.Eleven.hm_eleven
#print axioms K4.Eleven.hmto_10
#print axioms K4.Eleven.hmto_11
#print axioms K4.Eleven.two_point_shadow
#print axioms K4.Eleven.general_9_le
#print axioms K4.Eleven.general_10_le
#print axioms K4.Eleven.general_11_le
#print axioms K4.Eleven.general_9_11
#print axioms K4.Eleven.PairEccentric
#print axioms K4.Eleven.InTriangle
#print axioms K4.Eleven.trichotomy_11
#print axioms K4.Eleven.svert
#print axioms K4.Eleven.svert_stable
#print axioms K4.Eleven.noFourSG11
#print axioms K4.Eleven.sg11_uncolorable
#print axioms K4.Eleven.eleven_zero_shortfall
#print axioms K4.Eleven.eleven_low_zero
#print axioms K4.Eleven.pair_and_two_order
#print axioms K4.Eleven.pair_and_avoid_two
#print axioms K4.Eleven.triFamily
#print axioms K4.Eleven.triFamily_intersecting
#print axioms K4.Eleven.triFamily_general
#print axioms K4.Eleven.triFamily_card_le_92
#print axioms K4.Eleven.triangle_overlap_ge_nine
#print axioms K4.Eleven.eleven_one_shortfall
#print axioms K4.Sieve.Exact
#print axioms K4.Eleven.Failure11
#print axioms K4.Eleven.no_failure_11
#print axioms K4.Eleven.no_lossless_11
#print axioms through_ten_unconditional
#print axioms through_eleven_unconditional
#print axioms stahl_kg11_4
#print axioms stahl_11_4_45_eq_126

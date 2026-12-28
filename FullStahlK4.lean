import K4.Weighted.Equivalence
import UnconditionalEleven
import K4.Single.CenterRemoval
import K4.Double.LeafSplit
import K4.Cap.GlobalCap
import K4.Schrijver.Chromatic

/-!
# Weighted multicoloring of four-uniform Kneser graphs

Stahl lowering reduces every positive base demand to one. The weighted sieve uses
the capacity bound for general intersecting families and the stable-set obstruction.
The single-weight and double-weight arguments then rule out both residual cases.

The finite equivalence uses the 22 tests on ground sets of sizes 11 through 32.
The stable-set theorem is proved for every uniformity in `K4.Schrijver.Chromatic`.
-/

namespace K4.Master

/-- Unconditional global non-near-star capacity bound (`∀ k ≥ 9`). -/
theorem global_general_bound : K4.Shape.GlobalBound :=
  K4.Cap.global_general_bound

/-- Unconditional bounded non-near-star capacity bound (`9 ≤ k ≤ 182`), eliminating
`ExternalFacts.general`. -/
theorem bounded_cap_unconditional : K4.Sieve.BoundedCap :=
  K4.Sieve.bounded_of_global global_general_bound

/-- Unconditional four-uniform Hilton–Milner bound (`10 ≤ k ≤ 182`). -/
theorem finite_hm_unconditional : K4.Stahl.FiniteHM :=
  K4.Single.finite_hm_unconditional

/-- Unconditional elimination of `K4.Stahl.SingleGap` (`11 ≤ n ≤ 32`). -/
theorem no_single_gap : ¬ K4.Stahl.SingleGap :=
  K4.Single.no_single_gap

/-- Unconditional elimination of `K4.Sieve.DoubleGap` (`12 ≤ m ≤ 15`). -/
theorem no_double_gap : ¬ K4.Sieve.DoubleGap :=
  K4.Double.no_double_gap

/-- Unconditional 4-uniform Schrijver circular-stability theorem for **all** `n ≥ 8`. -/
theorem schrijver_all_ge_eight :
    ∀ {n : ℕ}, 8 ≤ n → ∀ (σ : Equiv.Perm (Fin n))
      (P : K4.PaletteAssignment n (n - 7)), K4.Separated P →
      ∃ A : K4.Vertex n, K4.Stahl.Stable σ A ∧ P A = ∅ :=
  K4.Schrijver.schrijver_all_ge_eight

/-- Unconditional proof of `K4.Stahl.Schrijver` (`11 ≤ n ≤ 36`), eliminating
`ExternalFacts.stable`. -/
theorem schrijver_unconditional : K4.Stahl.Schrijver :=
  K4.Schrijver.schrijver_unconditional

/-- Conditional compatibility wrapper (`Schrijver → Full`). -/
theorem full_of_schrijver (sch : K4.Stahl.Schrijver) : K4.Stahl.Full :=
  K4.Stahl.structural_route ⟨bounded_cap_unconditional, sch⟩ no_single_gap no_double_gap

/-- Conditional compatibility wrapper for positive multiplicities from `Schrijver`. -/
theorem positive_multiplicity_of_schrijver (sch : K4.Stahl.Schrijver)
    {n : ℕ} (hn : 8 ≤ n) (w : K4.PointWeight n) (s : ℕ) (hs : 0 < s) :
    K4.Stahl.Exact (K4.weightedDemand s w) (K4.Stahl.target w ((s - 1) / 4) ((s - 1) % 4 + 1)) :=
  K4.Stahl.positive_multiplicity (full_of_schrijver sch) hn w s hs

/-- Conditional compatibility wrapper for constant multiplicities from `Schrijver`. -/
theorem constant_stahl_k4_of_schrijver (sch : K4.Stahl.Schrijver)
    {n : ℕ} (hn : 8 ≤ n) (q r : ℕ) (hr : 1 ≤ r) (h4 : r ≤ 4) :
    K4.Stahl.Exact (n := n) (fun _ => 4 * q + r) (n * q + (n - 8) + 2 * r) :=
  K4.Stahl.constant_of_full (full_of_schrijver sch) hn q r hr h4

/-- Conditional compatibility wrapper `Full ↔ Tests` from `Schrijver`. -/
theorem finite_equivalence_of_schrijver (sch : K4.Stahl.Schrijver) :
    K4.Stahl.Full ↔ K4.Stahl.Tests :=
  K4.Stahl.finite_equivalence finite_hm_unconditional sch

/-- **Weighted multicoloring theorem (`K = 4` Weighted Stahl Conjecture)**:
For every `n ≥ 8`, every point weight `w : PointWeight n`, every `q : ℕ`, and every `1 ≤ r ≤ 4`,
the exact weighted multichromatic number of `KG(n, 4)` under demand `4q + r + ∑ i ∈ A, w i` is
`D + n * q + (n - 8) + 2 * r`, with **zero** external assumptions. -/
theorem stahl_k4_full : K4.Stahl.Full :=
  full_of_schrijver schrijver_unconditional

/-- **Unconditional Positive-Multiplicity Weighted Kneser Formula (`∀ n ≥ 8, ∀ w, ∀ s > 0`)**. -/
theorem stahl_k4_positive_multiplicity :
    ∀ {n : ℕ}, 8 ≤ n → ∀ (w : K4.PointWeight n) (s : ℕ), 0 < s →
      K4.Stahl.Exact (K4.weightedDemand s w)
        (K4.Stahl.target w ((s - 1) / 4) ((s - 1) % 4 + 1)) :=
  fun hn w s hs => K4.Stahl.positive_multiplicity stahl_k4_full hn w s hs

/-- **Unconditional Constant-Multiplicity `K = 4` Stahl Conjecture (`∀ n ≥ 8, ∀ s = 4q + r`)**:
`χ_{4q+r}(KG(n, 4)) = n * q + (n - 8) + 2 * r` (`1 ≤ r ≤ 4`), with **zero** external assumptions. -/
theorem stahl_k4_constant :
    ∀ {n : ℕ}, 8 ≤ n → ∀ (q r : ℕ), 1 ≤ r → r ≤ 4 →
      K4.Stahl.Exact (n := n) (fun _ => 4 * q + r) (n * q + (n - 8) + 2 * r) :=
  fun hn q r hr h4 => K4.Stahl.constant_of_full stahl_k4_full hn q r hr h4

/-- **Unconditional Finite-Window Benchmark Suite (`K4.Stahl.Tests`, `11 ≤ n ≤ 32`)**. -/
theorem stahl_k4_tests : K4.Stahl.Tests :=
  K4.Stahl.tests_of_full stahl_k4_full

/-- **Unconditional Equivalence `K4.Stahl.Full ↔ K4.Stahl.Tests`**. -/
theorem stahl_k4_finite_equivalence : K4.Stahl.Full ↔ K4.Stahl.Tests :=
  finite_equivalence_of_schrijver schrijver_unconditional

/-- Fully unconditional weighted Stahl formula through `n = 10` (zero external assumptions). -/
theorem through_ten_unconditional : K4.Stahl.Through 10 :=
  _root_.through_ten_unconditional

/-- Fully unconditional weighted Stahl formula through `n = 11` (zero external assumptions). -/
theorem through_eleven_unconditional : K4.Stahl.Through 11 :=
  _root_.through_eleven_unconditional

/-- Fully unconditional full-multiplicity formula on `KG(11, 4)` (zero external assumptions). -/
theorem stahl_kg11_4 :
    ∀ s : ℕ, 0 < s →
      K4.Sieve.Exact (n := 11) (fun _ => s)
        (11 * ((s - 1) / 4) + 3 + 2 * ((s - 1) % 4 + 1)) :=
  _root_.stahl_kg11_4

/-- Fully unconditional resolution of `χ_{45}(KG(11, 4)) = 126` (zero external assumptions). -/
theorem stahl_11_4_45_eq_126 : K4.Sieve.Exact (n := 11) (fun _ => 45) 126 :=
  _root_.stahl_11_4_45_eq_126

end K4.Master

/-! ## Top-Level (`_root_`) Exports of the Zero-Hypothesis Master Theorems -/

/-- Unconditional 4-uniform Schrijver circular-stability theorem for all `n ≥ 8`. -/
theorem schrijver_all_ge_eight :
    ∀ {n : ℕ}, 8 ≤ n → ∀ (σ : Equiv.Perm (Fin n))
      (P : K4.PaletteAssignment n (n - 7)), K4.Separated P →
      ∃ A : K4.Vertex n, K4.Stahl.Stable σ A ∧ P A = ∅ :=
  K4.Master.schrijver_all_ge_eight

/-- Unconditional proof of `K4.Stahl.Schrijver` (`11 ≤ n ≤ 36`). -/
theorem schrijver_unconditional : K4.Stahl.Schrijver :=
  K4.Master.schrijver_unconditional

/-- **Complete Zero-Hypothesis `K = 4` Weighted Stahl Conjecture (`K4.Stahl.Full`)**. -/
theorem stahl_k4_full : K4.Stahl.Full :=
  K4.Master.stahl_k4_full

/-- **Complete Zero-Hypothesis Positive-Multiplicity Weighted Kneser Formula (`K = 4`)**. -/
theorem stahl_k4_positive_multiplicity :
    ∀ {n : ℕ}, 8 ≤ n → ∀ (w : K4.PointWeight n) (s : ℕ), 0 < s →
      K4.Stahl.Exact (K4.weightedDemand s w)
        (K4.Stahl.target w ((s - 1) / 4) ((s - 1) % 4 + 1)) :=
  K4.Master.stahl_k4_positive_multiplicity

/-- **Complete Zero-Hypothesis Constant-Multiplicity `K = 4` Stahl Conjecture**. -/
theorem stahl_k4_constant :
    ∀ {n : ℕ}, 8 ≤ n → ∀ (q r : ℕ), 1 ≤ r → r ≤ 4 →
      K4.Stahl.Exact (n := n) (fun _ => 4 * q + r) (n * q + (n - 8) + 2 * r) :=
  K4.Master.stahl_k4_constant

/-- **Complete Zero-Hypothesis Benchmark Suite `K4.Stahl.Tests`**. -/
theorem stahl_k4_tests : K4.Stahl.Tests :=
  K4.Master.stahl_k4_tests

#check @schrijver_all_ge_eight
#check @schrijver_unconditional
#check @stahl_k4_full
#check @stahl_k4_positive_multiplicity
#check @stahl_k4_constant
#check @stahl_k4_tests
#check @K4.Master.global_general_bound
#check @K4.Master.bounded_cap_unconditional
#check @K4.Master.finite_hm_unconditional
#check @K4.Master.no_single_gap
#check @K4.Master.no_double_gap
#check @K4.Master.schrijver_all_ge_eight
#check @K4.Master.schrijver_unconditional
#check @K4.Master.stahl_k4_full
#check @K4.Master.stahl_k4_positive_multiplicity
#check @K4.Master.stahl_k4_constant
#check @K4.Master.stahl_k4_tests
#check @K4.Master.stahl_k4_finite_equivalence
#check @K4.Master.through_ten_unconditional
#check @K4.Master.through_eleven_unconditional
#check @K4.Master.stahl_kg11_4
#check @K4.Master.stahl_11_4_45_eq_126

#print axioms schrijver_all_ge_eight
#print axioms schrijver_unconditional
#print axioms stahl_k4_full
#print axioms stahl_k4_positive_multiplicity
#print axioms stahl_k4_constant
#print axioms stahl_k4_tests
#print axioms K4.Master.global_general_bound
#print axioms K4.Master.bounded_cap_unconditional
#print axioms K4.Master.finite_hm_unconditional
#print axioms K4.Master.no_single_gap
#print axioms K4.Master.no_double_gap
#print axioms K4.Master.schrijver_unconditional
#print axioms K4.Master.stahl_k4_full
#print axioms K4.Master.through_ten_unconditional
#print axioms K4.Master.through_eleven_unconditional
#print axioms K4.Master.stahl_kg11_4
#print axioms K4.Master.stahl_11_4_45_eq_126

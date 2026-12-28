import K4.Cap.GlobalCap
import K4.Double.LeafSplit
import K4.Weighted.Equivalence

/-!
# Capacities of intersecting four-uniform families

A general family has at least two members missing each point.
Shifting and cross-intersection bound such families for every ground set
of size at least nine. The one-exception estimate supplies the remaining
case of the Hilton–Milner inequality.
-/

/-- Unconditional global general-family capacity bound for all `k ≥ 9`. -/
theorem global_general_bound : K4.Shape.GlobalBound :=
  K4.Cap.global_general_bound

/-- Unconditional bounded general-family capacity bound (`9 ≤ k ≤ 182`), eliminating
the `general : BoundedCap` field of `K4.Stahl.ExternalFacts`. -/
theorem bounded_cap_unconditional : K4.Sieve.BoundedCap :=
  K4.Sieve.bounded_of_global global_general_bound

/-- Unconditional global four-uniform Hilton–Milner theorem for all `k ≥ 10`. -/
theorem global_hm_unconditional :
    ∀ {k : ℕ}, 10 ≤ k → ∀ F : K4.ColorFamily k, K4.IsIntersecting F →
      (∀ x : Fin k, 1 ≤ (F.filter fun A => x ∉ A.val).card) → F.card ≤ K4.Sieve.hm k := by
  intro k hk F hi hn
  by_cases hg : K4.Shape.General F
  · exact (global_general_bound (by omega) F hi hg).trans (K4.Sieve.general_le k (by omega))
  · unfold K4.Shape.General at hg
    push Not at hg
    obtain ⟨x, hx⟩ := hg
    exact K4.Sieve.one_exception F hi x (by have := hn x; omega)

/-- Unconditional `FiniteHM` (`10 ≤ k ≤ 182`) derived from `bounded_cap_unconditional`. -/
theorem finite_hm_unconditional : K4.Stahl.FiniteHM :=
  K4.Stahl.hm_of_cap bounded_cap_unconditional

namespace K4.Shape

export _root_ (global_general_bound)

end K4.Shape

namespace K4.Sieve

export _root_ (bounded_cap_unconditional global_hm_unconditional)

end K4.Sieve

namespace K4.Stahl

export _root_ (global_general_bound bounded_cap_unconditional finite_hm_unconditional)

/-- `K4.Stahl.structural_route` with BOTH `BoundedCap` (`ExternalFacts.general`) and
`¬ DoubleGap` discharged unconditionally, leaving only `Schrijver` and `¬ SingleGap`. -/
theorem structural_route_of_schrijver_and_single
    (sch : Schrijver) (one : ¬ SingleGap) : Full :=
  structural_route ⟨_root_.bounded_cap_unconditional, sch⟩ one K4.Double.no_double_gap

end K4.Stahl

#check @global_general_bound
#check @bounded_cap_unconditional
#check @global_hm_unconditional
#check @finite_hm_unconditional
#check @K4.Stahl.structural_route_of_schrijver_and_single

#print axioms K4.Cap.cross_three_one_overlap_bound
#print axioms K4.Cap.cross_three_disjoint_bound
#print axioms K4.Cap.shifted_three_link_bound
#print axioms K4.Cap.shiftFamily_card
#print axioms K4.Cap.shiftFamily_isIntersecting
#print axioms K4.Cap.shiftFamily_weight_lt
#print axioms K4.Cap.outside_le_shiftFamily_of_ne
#print axioms K4.Cap.mem_1234_and_1235_of_shifted
#print axioms K4.Cap.general_base_9_15
#print axioms K4.Cap.case_b_collapse_bound
#print axioms K4.Cap.case_c_shifted_step
#print axioms K4.Cap.global_general_bound
#print axioms global_general_bound
#print axioms bounded_cap_unconditional
#print axioms global_hm_unconditional
#print axioms finite_hm_unconditional
#print axioms K4.Stahl.structural_route_of_schrijver_and_single

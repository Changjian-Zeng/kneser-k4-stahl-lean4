import K4.Weighted.Equivalence

#print axioms K4.Sieve.outside
#print axioms K4.Sieve.peel
#print axioms K4.Sieve.one_exception
#print axioms K4.Sieve.classify
#print axioms K4.Sieve.allowance
#print axioms K4.Sieve.Failure
#print axioms K4.Sieve.minimal_peel
#print axioms K4.Sieve.zero_paid
#print axioms K4.Sieve.low_cutoff
#print axioms K4.Sieve.ten_low
#print axioms K4.Sieve.BoundedCap
#print axioms K4.Sieve.bounded_of_global
#print axioms K4.Sieve.coarse_no_center
#print axioms K4.Sieve.coarse_limit
#print axioms K4.Sieve.restricted_local
#print axioms K4.Sieve.LowGap
#print axioms K4.Sieve.ParentGap
#print axioms K4.Sieve.finite_failure
#print axioms K4.Sieve.DoubleGap
#print axioms K4.Sieve.actual_residual
#print axioms K4.Stahl.neighbor
#print axioms K4.Stahl.Trim
#print axioms K4.Stahl.trim_exists
#print axioms K4.Stahl.trim_new
#print axioms K4.Stahl.trim_disjoint
#print axioms K4.Stahl.lower_one
#print axioms K4.Stahl.lower_many
#print axioms K4.Stahl.base_upper
#print axioms K4.Stahl.append_stars
#print axioms K4.Stahl.raised
#print axioms K4.Stahl.raised_sum
#print axioms K4.Stahl.raised_demand
#print axioms K4.Stahl.target
#print axioms K4.Stahl.upper
#print axioms K4.Stahl.bad_one
#print axioms K4.Stahl.obstruction
#print axioms K4.Stahl.Exact
#print axioms K4.Stahl.exact_of_checks
#print axioms K4.Stahl.constant_of_checks
#print axioms K4.Stahl.Stable
#print axioms K4.Stahl.Avoids
#print axioms K4.Stahl.Schrijver
#print axioms K4.Stahl.place
#print axioms K4.Stahl.placed
#print axioms K4.Stahl.fixed
#print axioms K4.Stahl.pair_order
#print axioms K4.Stahl.avoid_two
#print axioms K4.Stahl.Private
#print axioms K4.Stahl.private_of_schrijver
#print axioms K4.Stahl.SingleGap
#print axioms K4.Stahl.single_of_low
#print axioms K4.Stahl.ExternalFacts
#print axioms K4.Stahl.exact_of_two
#print axioms K4.Stahl.trim_surplus
#print axioms K4.Stahl.complete_stars
#print axioms K4.Stahl.FiniteHM
#print axioms K4.Stahl.hm_of_cap
#print axioms K4.Stahl.index
#print axioms K4.Stahl.Tests
#print axioms K4.Stahl.HMto
#print axioms K4.Stahl.Ordinary
#print axioms K4.Stahl.Checks
#print axioms K4.Stahl.Lossless
#print axioms K4.Stahl.exact_range
#print axioms K4.Stahl.no_lossless
#print axioms K4.Stahl.Full
#print axioms K4.Stahl.Through
#print axioms K4.Stahl.prove_through
#print axioms K4.Stahl.full_of_tests
#print axioms K4.Stahl.through_eleven
#print axioms K4.Stahl.through_ten
#print axioms K4.Stahl.through_nine
#print axioms K4.Stahl.eleven_45
#print axioms K4.Stahl.constant_of_full
#print axioms K4.Stahl.tests_of_full
#print axioms K4.Stahl.finite_equivalence
#print axioms K4.Stahl.structural_route
#print axioms K4.Stahl.positive_multiplicity
#print axioms K4.Stahl.ExternalFacts.mk
#print axioms K4.Stahl.ExternalFacts.general
#print axioms K4.Stahl.ExternalFacts.stable
#print K4.Stahl.Full
#print K4.Stahl.Tests
#print K4.Stahl.FiniteHM
#print K4.Stahl.Schrijver
#print K4.Stahl.ExternalFacts
#check K4.Stahl.through_nine
#check K4.Stahl.through_ten
#check K4.Stahl.through_eleven
#check K4.Stahl.eleven_45
#check K4.Stahl.finite_equivalence
#check K4.Stahl.structural_route
#check K4.Stahl.upper
#check K4.Stahl.positive_multiplicity
#eval (List.range 22).map fun i =>
  let n := i + 11
  let j := K4.Stahl.index n
  (n,4*j+1,n*j+(n-7),n*j+(n-8)+2)

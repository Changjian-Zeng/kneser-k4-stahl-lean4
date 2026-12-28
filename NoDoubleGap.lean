import K4.Double.LeafSplit
import K4.Weighted.Equivalence

/-!
# The two-unit obstruction

Above the size threshold each class lies in a three-edge template.
Sequential waste on the ordinary layer leaves two distinct heavy points.
Splitting repeated leaves gives incompatible bounds on the other three layers.
-/

/-- No restricted two-unit assignment meets the shortfall threshold. -/
theorem no_double_gap : ¬ K4.Sieve.DoubleGap :=
  K4.Double.no_double_gap

namespace K4.Sieve

export _root_ (no_double_gap)

end K4.Sieve

namespace K4.Stahl

export _root_ (no_double_gap)

/-- `K4.Stahl.structural_route` with the `two : ¬ K4.Sieve.DoubleGap` hypothesis discharged unconditionally. -/
theorem structural_route_of_single (ext : ExternalFacts) (one : ¬ SingleGap) : Full :=
  structural_route ext one _root_.no_double_gap

end K4.Stahl

#check @no_double_gap
#check @K4.Sieve.no_double_gap
#check @K4.Stahl.structural_route_of_single

#print axioms K4.Double.initSeg_card_eq_colexCard
#print axioms K4.Double.shadow_card_ge_of_colex_witness
#print axioms K4.Double.evalJumps_colex_sound
#print axioms K4.Double.kk_9_6_2_le
#print axioms K4.Double.kk_9_7_3_le
#print axioms K4.Double.kk_10_6_2_le
#print axioms K4.Double.kk_10_7_2_le
#print axioms K4.Double.kk_10_7_3_le
#print axioms K4.Double.kk_10_8_3_le
#print axioms K4.Double.kk_11_7_2_le
#print axioms K4.Double.kk_11_8_2_le
#print axioms K4.Double.kk_11_8_3_le
#print axioms K4.Double.kk_11_9_3_le
#print axioms K4.Double.kk_12_8_2_le
#print axioms K4.Double.kk_12_9_2_le
#print axioms K4.Double.kk_12_9_3_le
#print axioms K4.Double.kk_12_10_3_le
#print axioms K4.Double.kk_13_9_2_le
#print axioms K4.Double.kk_13_10_3_le
#print axioms K4.Double.triTemplate
#print axioms K4.Double.commonTripleTemplate
#print axioms K4.Double.small_eccentric_template
#print axioms K4.Double.EdgeTemplate.ord_card_le
#print axioms K4.Double.EdgeTemplate.three_mixed_leaves
#print axioms K4.Double.large_color_in_template
#print axioms K4.Double.DoubleSurvivor.swap
#print axioms K4.Double.doubleGap_implies_survivor
#print axioms K4.Double.hitExcess_mono
#print axioms K4.Double.truncate_leaves
#print axioms K4.Double.leaf_split_min
#print axioms K4.Double.e3List_ge_nine
#print axioms K4.Double.not_doubleSurvivor
#print axioms K4.Double.no_double_gap
#print axioms no_double_gap
#print axioms K4.Stahl.structural_route_of_single

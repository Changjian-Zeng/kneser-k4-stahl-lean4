import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.Intersecting
import K4.Core.Basic
import K4.Core.Coloring
import K4.Core.ColorClasses
import K4.Combinatorics.EKR
import K4.Combinatorics.Counting
import K4.Combinatorics.Capacity
import K4.Weighted.PointWeight
import K4.Weighted.Incidence
import K4.Weighted.Reduction
import K4.Audit.Transfer
#check Finset.kruskal_katona
#check Finset.erdos_ko_rado
#check K4.Vertex
#check K4.isIntersecting_iff_no_distinct_adj
#check K4.weightedDemand
#check K4.IsWeightedColoring
#check K4.colorClass
#check K4.colorClass_isIntersecting
#check K4.colorClass_card_le_erdos_ko_rado
#check K4.total_colorClass_card_eq_total_palette_card
#check K4.stuple_total_capacity_bound
#check K4.weighted_total_capacity_bound
#check K4.incidenceCount
#check K4.weightedDemand_sum_decomposition
#check K4.incidenceCount_sum_eq_four_mul_card
#check K4.fixedPointFinsets_card
#check K4.incidenceCount_eq_choose
#check K4.vertex_card_eq_choose_four
#check K4.weightedDemand_sum_closed
#check K4.weightedDemand_capacity_bound
#check K4.Ten.union_le_199
#check K4.Ten.four_deficient
#check K4.restrict_shortfall
#check K4.Sieve.reduce
#print axioms K4.Ten.noThree
#print axioms K4.Ten.noFour
#print axioms K4.Ten.union_le_199
#print axioms K4.Ten.four_deficient
#print axioms K4.eight
#print axioms K4.nine
#print axioms K4.restrict_shortfall
#print axioms K4.terminal_four
#print axioms K4.Sieve.cutoff
#print axioms K4.Sieve.final_table
#print axioms K4.Sieve.reduce
#print axioms K4.Shape.triple_or_five
#print axioms K4.Shape.hit_bound
#print axioms K4.Shape.new_center
#print axioms K4.Shape.original_on_points
#print axioms K4.Shape.retained_general
#print axioms K4.Shape.restricted_bound
#print axioms K4.Shape.split_pair

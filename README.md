# Stahl’s conjecture for 4-uniform Kneser graphs in Lean 4

[![Lean 4 CI](https://github.com/Changjian-Zeng/kneser-k4-stahl-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Changjian-Zeng/kneser-k4-stahl-lean4/actions/workflows/lean_ci.yml)
[![Paper DOI 10.5281/zenodo.25734437](https://img.shields.io/badge/Paper_DOI-10.5281%2Fzenodo.25734437-0077B6)](https://doi.org/10.5281/zenodo.25734437)
[![Software DOI 10.5281/zenodo.25734406](https://img.shields.io/badge/Software_DOI-10.5281%2Fzenodo.25734406-087F68)](https://doi.org/10.5281/zenodo.25734406)

This repository formalizes the weighted and constant-multiplicity formulas for the graph `KG(n, 4)`. Its vertices are the four-element subsets of `Fin n`. Disjoint vertices must receive disjoint palettes.

For `n ≥ 8`, give each point a weight `w : Fin n → ℕ` and put `D = ∑ i, w i`. Write the positive base multiplicity as `s = 4q + r`, with `q ≥ 0` and `1 ≤ r ≤ 4`. A vertex `A` requires `d_w(A) = s + ∑_{i ∈ A} w_i` distinct colors. The minimum number of colors is

> `χ_w(KG(n, 4)) = D + n * q + (n - 8) + 2 * r`.

The statement supplies a coloring at this value and a lower bound on every feasible palette universe. Setting `w = 0` gives `χ_{4q+r}(KG(n, 4)) = nq + (n - 8) + 2r`. In particular, `χ_{45}(KG(11, 4)) = 126` settles the case highlighted by van den Heuvel and Xu in [reference 3, p. 4](https://arxiv.org/pdf/2407.05730v2#page=4).

## Proof structure

[FullStahlK4.lean](FullStahlK4.lean) combines the weighted reduction in [K4/Weighted](K4/Weighted) with the following results.

1. [Local bounds](K4/Local) and [the eleven-point case](K4/Eleven) give the weighted theorem through eleven points and a separate proof of the value 126.
2. [One unit of weight](K4/Single) uses short paths, bounds on triple transversals and center removal. After excluding two disjoint transversal pairs, the proof of the `4v + 10` bound on a subset of size `v` treats four possibilities for the pair family. It can be empty, a single edge, a triangle or a star with at least two edges.
3. [Two units of weight](K4/Double) uses colex ranks, shadow tables and three designated edges in large families. Charging repetitions in order and separating repeated leaves eliminates the final configurations.
4. [Shifting](K4/Cap) bounds general intersecting families on every ground set of at least nine points. A general family has at least two members missing each point.
5. [Schrijver’s bound](K4/Schrijver) follows in arbitrary uniformity from a discrete cubical parity argument and integer Newton–Gale alternation. It includes the cyclic adjacency between the last and first points.

## Selected theorems available after importing `FullStahlK4`

| Theorem | Type / Statement Summary |
|---|---|
| `K4.Master.stahl_k4_full` | `K4.Stahl.Full` — complete weighted `K = 4` Stahl formula for all `n ≥ 8`, all `w`, all `4q + r`. |
| `K4.Master.stahl_k4_constant` | Constant-multiplicity `χ_{4q+r}(KG(n, 4)) = nq + (n - 8) + 2r` for all `n ≥ 8`. |
| `K4.Master.stahl_k4_positive_multiplicity` | Unified positive-multiplicity weighted formula for all `s > 0`. |
| `K4.Master.stahl_11_4_45_eq_126` | `K4.Sieve.Exact (n := 11) (fun _ => 45) 126`. |
| `K4.Schrijver.schrijver_chromatic_lower_bound` | For every `k ≥ 1` and `n ≥ 2k`, `χ(SG(n, k)) ≥ n - 2k + 2`. |
| `K4.Master.stahl_k4_finite_equivalence` | The weighted formula is equivalent to 22 constant-demand tests for `11 ≤ n ≤ 32`. |
| `K4.Master.schrijver_unconditional` | Unconditional `K4.Stahl.Schrijver` via finite discrete cubical Tucker lemma. |
| `K4.Master.no_single_gap` / `K4.Master.no_double_gap` | Unconditional elimination of all intermediate sieve gaps. |

## Build and verification

The toolchain is `leanprover/lean4:v4.36.0`. Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
lake exe cache get
lake build
~~~

The first command is optional. No generator is required for the build.

The [workflow](.github/workflows/lean_ci.yml) requests axiom reports for all 20 `K4.Master` theorems and six root exports declared in `FullStahlK4.lean`, plus `K4.Schrijver.schrijver_chromatic_lower_bound`. Each report must occur exactly once. The only permitted dependencies in these reports are `propext`, `Classical.choice` and `Quot.sound`. The source scan also checks for forbidden primitives outside comments and ordinary strings.

Seven separate type checks in the workflow expand the graph, palette, demand, optimality, benchmark and stability definitions. They compare the weighted theorem at both entry points, the positive and constant forms, the value 126, the finite equivalence and the general stable-set theorem against those specifications. A clean build and the workflow results are needed to confirm these checks for a given revision.

## Finite data

Run the optional generators from the repository root on a disposable copy. Each writes only its corresponding module. Importing any of them leaves the files untouched.

| Generator | Module |
|---|---|
| `scripts/ten.py` | `K4/Local/TenBoards.lean` |
| `scripts/heavy.py` | `K4/Local/HeavyBoards.lean` |
| `scripts/gen_shadow_tables.py` | `K4/Eleven/ShadowTables.lean` |

The eleven-point lookups certify lower bounds. The tables `(9,5,3)`, `(9,6,3)` and `(10,6,3)` store selected thresholds, so a lookup between thresholds may fall below the exact shadow size.

To reconstruct the 16 tables in [ShadowTables15.lean](K4/Double/ShadowTables15.lean), read each suffix `m_a_b`. Enumerate all `a`-subsets of `0,…,m−1` in increasing order of the integer `∑ 2^i` over their elements. Starting with an empty shadow, add all `b`-subsets of each new member. When the shadow size increases, record the one-based position, the new size and the member itself. Reverse the records and split them into the list of position–size pairs and the matching list of witnesses. The theorem `evalJumps_colex_sound` in [ColexCard.lean](K4/Double/ColexCard.lean) transfers the checked ranks to arbitrary families.

## References

1. Saul Stahl, *"n-tuple colorings and associated graphs"*, *Journal of Combinatorial Theory, Series B*, 20(2):185–203, 1976.
2. Alexander Schrijver, *"Vertex-critical subgraphs of Kneser graphs"*, *Nieuw Archief voor Wiskunde*, 26(3):454–461, 1978.
3. Jan van den Heuvel and Xinyi Xu, *Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture*, 2024, revised January 2025. [arXiv:2407.05730v2](https://arxiv.org/abs/2407.05730v2).

## License and citation

See [LICENSE](LICENSE) for Apache-2.0 and [CITATION.cff](CITATION.cff) for citation metadata.

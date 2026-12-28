import K4.Weighted.Circles
import K4.Schrijver.Chromatic
import Mathlib.Data.Finset.Sort

namespace K4.Eleven

/-!
# The 55 Circularly Stable 4-Subsets of `Fin 11` and Uncolorability of `SG(11, 4)`

Instead of a huge brute-force backtracking certificate, `noFourSG11` is derived directly
in a few lines from our purely discrete combinatorial Schrijver chromatic theorem
(`K4.Schrijver.schrijver_all_ge_eight`).
-/

/-- The 55 stable 4-subsets of `Fin 11` in the standard circular ordering `0..10`. -/
def svert (i : Fin 55) : Vertex 11 :=
  match i.val with
  | 0 => ⟨{0, 2, 4, 6}, by decide⟩
  | 1 => ⟨{0, 2, 4, 7}, by decide⟩
  | 2 => ⟨{0, 2, 4, 8}, by decide⟩
  | 3 => ⟨{0, 2, 4, 9}, by decide⟩
  | 4 => ⟨{0, 2, 5, 7}, by decide⟩
  | 5 => ⟨{0, 2, 5, 8}, by decide⟩
  | 6 => ⟨{0, 2, 5, 9}, by decide⟩
  | 7 => ⟨{0, 2, 6, 8}, by decide⟩
  | 8 => ⟨{0, 2, 6, 9}, by decide⟩
  | 9 => ⟨{0, 2, 7, 9}, by decide⟩
  | 10 => ⟨{0, 3, 5, 7}, by decide⟩
  | 11 => ⟨{0, 3, 5, 8}, by decide⟩
  | 12 => ⟨{0, 3, 5, 9}, by decide⟩
  | 13 => ⟨{0, 3, 6, 8}, by decide⟩
  | 14 => ⟨{0, 3, 6, 9}, by decide⟩
  | 15 => ⟨{0, 3, 7, 9}, by decide⟩
  | 16 => ⟨{0, 4, 6, 8}, by decide⟩
  | 17 => ⟨{0, 4, 6, 9}, by decide⟩
  | 18 => ⟨{0, 4, 7, 9}, by decide⟩
  | 19 => ⟨{0, 5, 7, 9}, by decide⟩
  | 20 => ⟨{1, 3, 5, 7}, by decide⟩
  | 21 => ⟨{1, 3, 5, 8}, by decide⟩
  | 22 => ⟨{1, 3, 5, 9}, by decide⟩
  | 23 => ⟨{1, 3, 5, 10}, by decide⟩
  | 24 => ⟨{1, 3, 6, 8}, by decide⟩
  | 25 => ⟨{1, 3, 6, 9}, by decide⟩
  | 26 => ⟨{1, 3, 6, 10}, by decide⟩
  | 27 => ⟨{1, 3, 7, 9}, by decide⟩
  | 28 => ⟨{1, 3, 7, 10}, by decide⟩
  | 29 => ⟨{1, 3, 8, 10}, by decide⟩
  | 30 => ⟨{1, 4, 6, 8}, by decide⟩
  | 31 => ⟨{1, 4, 6, 9}, by decide⟩
  | 32 => ⟨{1, 4, 6, 10}, by decide⟩
  | 33 => ⟨{1, 4, 7, 9}, by decide⟩
  | 34 => ⟨{1, 4, 7, 10}, by decide⟩
  | 35 => ⟨{1, 4, 8, 10}, by decide⟩
  | 36 => ⟨{1, 5, 7, 9}, by decide⟩
  | 37 => ⟨{1, 5, 7, 10}, by decide⟩
  | 38 => ⟨{1, 5, 8, 10}, by decide⟩
  | 39 => ⟨{1, 6, 8, 10}, by decide⟩
  | 40 => ⟨{2, 4, 6, 8}, by decide⟩
  | 41 => ⟨{2, 4, 6, 9}, by decide⟩
  | 42 => ⟨{2, 4, 6, 10}, by decide⟩
  | 43 => ⟨{2, 4, 7, 9}, by decide⟩
  | 44 => ⟨{2, 4, 7, 10}, by decide⟩
  | 45 => ⟨{2, 4, 8, 10}, by decide⟩
  | 46 => ⟨{2, 5, 7, 9}, by decide⟩
  | 47 => ⟨{2, 5, 7, 10}, by decide⟩
  | 48 => ⟨{2, 5, 8, 10}, by decide⟩
  | 49 => ⟨{2, 6, 8, 10}, by decide⟩
  | 50 => ⟨{3, 5, 7, 9}, by decide⟩
  | 51 => ⟨{3, 5, 7, 10}, by decide⟩
  | 52 => ⟨{3, 5, 8, 10}, by decide⟩
  | 53 => ⟨{3, 6, 8, 10}, by decide⟩
  | 54 => ⟨{4, 6, 8, 10}, by decide⟩
  | _ => ⟨{0, 2, 4, 6}, by decide⟩

theorem svert_stable : ∀ i : Fin 55, K4.Stahl.Stable (Equiv.refl (Fin 11)) (svert i) := by
  unfold K4.Stahl.Stable
  decide +kernel

private def findSvertIdx (a b c d : Fin 11) : Fin 55 :=
  match a.val, b.val, c.val, d.val with
  | 0, 2, 4, 6 => ⟨0, by decide⟩
  | 0, 2, 4, 7 => ⟨1, by decide⟩
  | 0, 2, 4, 8 => ⟨2, by decide⟩
  | 0, 2, 4, 9 => ⟨3, by decide⟩
  | 0, 2, 5, 7 => ⟨4, by decide⟩
  | 0, 2, 5, 8 => ⟨5, by decide⟩
  | 0, 2, 5, 9 => ⟨6, by decide⟩
  | 0, 2, 6, 8 => ⟨7, by decide⟩
  | 0, 2, 6, 9 => ⟨8, by decide⟩
  | 0, 2, 7, 9 => ⟨9, by decide⟩
  | 0, 3, 5, 7 => ⟨10, by decide⟩
  | 0, 3, 5, 8 => ⟨11, by decide⟩
  | 0, 3, 5, 9 => ⟨12, by decide⟩
  | 0, 3, 6, 8 => ⟨13, by decide⟩
  | 0, 3, 6, 9 => ⟨14, by decide⟩
  | 0, 3, 7, 9 => ⟨15, by decide⟩
  | 0, 4, 6, 8 => ⟨16, by decide⟩
  | 0, 4, 6, 9 => ⟨17, by decide⟩
  | 0, 4, 7, 9 => ⟨18, by decide⟩
  | 0, 5, 7, 9 => ⟨19, by decide⟩
  | 1, 3, 5, 7 => ⟨20, by decide⟩
  | 1, 3, 5, 8 => ⟨21, by decide⟩
  | 1, 3, 5, 9 => ⟨22, by decide⟩
  | 1, 3, 5, 10 => ⟨23, by decide⟩
  | 1, 3, 6, 8 => ⟨24, by decide⟩
  | 1, 3, 6, 9 => ⟨25, by decide⟩
  | 1, 3, 6, 10 => ⟨26, by decide⟩
  | 1, 3, 7, 9 => ⟨27, by decide⟩
  | 1, 3, 7, 10 => ⟨28, by decide⟩
  | 1, 3, 8, 10 => ⟨29, by decide⟩
  | 1, 4, 6, 8 => ⟨30, by decide⟩
  | 1, 4, 6, 9 => ⟨31, by decide⟩
  | 1, 4, 6, 10 => ⟨32, by decide⟩
  | 1, 4, 7, 9 => ⟨33, by decide⟩
  | 1, 4, 7, 10 => ⟨34, by decide⟩
  | 1, 4, 8, 10 => ⟨35, by decide⟩
  | 1, 5, 7, 9 => ⟨36, by decide⟩
  | 1, 5, 7, 10 => ⟨37, by decide⟩
  | 1, 5, 8, 10 => ⟨38, by decide⟩
  | 1, 6, 8, 10 => ⟨39, by decide⟩
  | 2, 4, 6, 8 => ⟨40, by decide⟩
  | 2, 4, 6, 9 => ⟨41, by decide⟩
  | 2, 4, 6, 10 => ⟨42, by decide⟩
  | 2, 4, 7, 9 => ⟨43, by decide⟩
  | 2, 4, 7, 10 => ⟨44, by decide⟩
  | 2, 4, 8, 10 => ⟨45, by decide⟩
  | 2, 5, 7, 9 => ⟨46, by decide⟩
  | 2, 5, 7, 10 => ⟨47, by decide⟩
  | 2, 5, 8, 10 => ⟨48, by decide⟩
  | 2, 6, 8, 10 => ⟨49, by decide⟩
  | 3, 5, 7, 9 => ⟨50, by decide⟩
  | 3, 5, 7, 10 => ⟨51, by decide⟩
  | 3, 5, 8, 10 => ⟨52, by decide⟩
  | 3, 6, 8, 10 => ⟨53, by decide⟩
  | 4, 6, 8, 10 => ⟨54, by decide⟩
  | _, _, _, _ => ⟨0, by decide⟩

private theorem svert_findSvertIdx :
    ∀ a b c d : Fin 11,
      a.val + 1 < b.val → b.val + 1 < c.val → c.val + 1 < d.val →
      (d.val = 10 → a.val ≠ 0) →
      (svert (findSvertIdx a b c d)).val = {a, b, c, d} := by
  decide +kernel

private theorem svert_surj (A : Vertex 11) (h : K4.Stahl.Stable (Equiv.refl (Fin 11)) A) :
    ∃ i : Fin 55, svert i = A := by
  let e := A.val.orderEmbOfFin A.property
  let a : Fin 11 := e 0
  let b : Fin 11 := e 1
  let c : Fin 11 := e 2
  let d : Fin 11 := e 3
  have ha : a ∈ A.val := Finset.orderEmbOfFin_mem A.val A.property 0
  have hb : b ∈ A.val := Finset.orderEmbOfFin_mem A.val A.property 1
  have hc : c ∈ A.val := Finset.orderEmbOfFin_mem A.val A.property 2
  have hd : d ∈ A.val := Finset.orderEmbOfFin_mem A.val A.property 3
  have hAeq : A.val = {a, b, c, d} := by
    ext x
    constructor
    · intro hx
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hrange with ⟨k, rfl⟩
      rcases k with ⟨kv, hk⟩
      match kv, hk with
      | 0, _ => simp [a]
      | 1, _ => simp [b]
      | 2, _ => simp [c]
      | 3, _ => simp [d]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hab1 : a.val + 1 < b.val := by
    have hlt : a < b := e.strictMono (by decide : (0 : Fin 4) < 1)
    have hne : a.val + 1 ≠ b.val := (h a ha b hb).1
    omega
  have hbc1 : b.val + 1 < c.val := by
    have hlt : b < c := e.strictMono (by decide : (1 : Fin 4) < 2)
    have hne : b.val + 1 ≠ c.val := (h b hb c hc).1
    omega
  have hcd1 : c.val + 1 < d.val := by
    have hlt : c < d := e.strictMono (by decide : (2 : Fin 4) < 3)
    have hne : c.val + 1 ≠ d.val := (h c hc d hd).1
    omega
  have hwrap : d.val = 10 → a.val ≠ 0 := by
    intro hd10
    have hw := (h d hd a ha).2
    simp only [Equiv.refl_apply] at hw
    exact hw (by omega)
  refine ⟨findSvertIdx a b c d, Subtype.ext ?_⟩
  rw [svert_findSvertIdx a b c d hab1 hbc1 hcd1 hwrap, hAeq]

/-- Pure discrete combinatorial proof via Schrijver's theorem:
the 55-vertex stable Kneser graph `SG(11, 4)` has no proper 4-coloring. -/
theorem noFourSG11 (f : Fin 55 → Fin 4)
    (ok : ∀ i j : Fin 55, KneserAdj (svert i) (svert j) → f i ≠ f j) : False := by
  classical
  let P : PaletteAssignment 11 4 := fun A =>
    if h : ∃ i : Fin 55, svert i = A then {f h.choose} else ∅
  have hsep : Separated P := by
    intro A B hAB
    dsimp only [P]
    split_ifs with hA hB
    · apply Finset.disjoint_singleton.mpr
      exact ok hA.choose hB.choose (by rw [hA.choose_spec, hB.choose_spec]; exact hAB)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  obtain ⟨A, hst, hempty⟩ :=
    K4.Schrijver.schrijver_all_ge_eight (n := 11) (by decide) (Equiv.refl (Fin 11)) P hsep
  have hex : ∃ i : Fin 55, svert i = A := svert_surj A hst
  simp only [P, hex, ↓reduceDIte] at hempty
  exact Finset.singleton_ne_empty _ hempty

end K4.Eleven

import Mathlib.Combinatorics.SetFamily.KruskalKatona

namespace K4

/-! Basic objects for the four-uniform Kneser graph. -/

abbrev Vertex (n : ℕ) := {A : Finset (Fin n) // A.card = 4}

instance (n : ℕ) : DecidableEq (Vertex n) := inferInstance

def KneserAdj {n : ℕ} (A B : Vertex n) : Prop := Disjoint A.1 B.1

abbrev ColorFamily (n : ℕ) := Finset (Vertex n)

def IsIntersecting {n : ℕ} (F : ColorFamily n) : Prop :=
  ∀ ⦃A B : Vertex n⦄, A ∈ F → B ∈ F → KneserAdj A B → A = B

theorem isIntersecting_iff_no_distinct_adj {n : ℕ} (F : ColorFamily n) :
    IsIntersecting F ↔
      ∀ ⦃A B : Vertex n⦄, A ∈ F → B ∈ F → A ≠ B → ¬ KneserAdj A B := by
  constructor
  · intro h A B hA hB hne hab
    exact hne (h hA hB hab)
  · intro h A B hA hB hab
    by_cases hAB : A = B
    · exact hAB
    · exact False.elim (h hA hB hAB hab)

theorem kneserAdj_symm {n : ℕ} {A B : Vertex n} :
    KneserAdj A B → KneserAdj B A := by
  intro h
  exact h.symm

end K4

import K4.Weighted.Incidence
import Mathlib.Data.Fintype.Perm

namespace K4

variable {n : ℕ}

def relabel (σ : Equiv.Perm (Fin n)) (A : Vertex n) : Vertex n :=
  ⟨A.val.map σ.toEmbedding, by rw [Finset.card_map, A.property]⟩

theorem relabel_adj (σ : Equiv.Perm (Fin n)) {A B : Vertex n} :
    KneserAdj (relabel σ A) (relabel σ B) ↔ KneserAdj A B :=
  Finset.disjoint_map σ.toEmbedding

theorem relabel_trans (σ τ : Equiv.Perm (Fin n)) (A : Vertex n) :
    relabel σ (relabel τ A) = relabel (τ.trans σ) A := by
  apply Subtype.ext
  exact Finset.map_map _ _ _

def relabelEquiv (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n) where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv A := by
    apply Subtype.ext
    ext x
    simp [relabel]
  right_inv A := by
    apply Subtype.ext
    ext x
    simp [relabel]

/-- Extend a bijection on the two four-sets by a bijection of their complements. -/
theorem relabel_exists (A B : Vertex n) : ∃ σ, relabel σ A = B := by
  let p := fun x => x ∈ A.val
  let q := fun x => x ∈ B.val
  have h : Fintype.card {x // p x} = Fintype.card {x // q x} := by
    simp [p, q, A.property, B.property]
  let e := Fintype.equivOfCardEq h
  let d := Fintype.equivOfCardEq (show Fintype.card {x // ¬ p x} =
      Fintype.card {x // ¬ q x} by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h])
  refine ⟨Equiv.subtypeCongr e d, Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    change q (Equiv.subtypeCongr e d x)
    have hp : p x := hx
    simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp]
    exact (e ⟨x,hp⟩).property
  · rw [(relabel _ _).property, B.property]

/-- The orbit sum does not depend on the chosen four-set. -/
theorem orbit_uniform (f : Vertex n → ℕ) (A B : Vertex n) :
    (∑ σ : Equiv.Perm (Fin n), f (relabel σ A)) =
      ∑ σ : Equiv.Perm (Fin n), f (relabel σ B) := by
  obtain ⟨τ, rfl⟩ := relabel_exists A B
  simp_rw [relabel_trans]
  let E : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ,
      fun σ => by ext; simp, fun σ => by ext; simp⟩
  exact (Equiv.sum_comp E (fun σ => f (relabel σ A))).symm

theorem orbit_mass (f : Vertex n → ℕ) (A : Vertex n) :
    n.choose 4 * (∑ σ : Equiv.Perm (Fin n), f (relabel σ A)) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ B, f B := by
  calc
    _ = ∑ _B : Vertex n, ∑ σ : Equiv.Perm (Fin n), f (relabel σ A) := by
      simp
    _ = ∑ B : Vertex n, ∑ σ : Equiv.Perm (Fin n), f (relabel σ B) :=
      Finset.sum_congr rfl fun B _ => orbit_uniform f A B
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ B, f (relabel σ B) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ B, f B :=
      Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (relabelEquiv σ) f
    _ = _ := by simp

/-- A local lower bound valid for every relabelling implies a global density bound.
The template may have repeated slots. -/
theorem average_template {ι : Type} [Fintype ι] (v : ι → Vertex n)
    (f : Vertex n → ℕ) (k : ℕ)
    (hit : ∀ σ : Equiv.Perm (Fin n), k ≤ ∑ i, f (relabel σ (v i))) :
    n.choose 4 * k ≤ Fintype.card ι * ∑ A, f A := by
  let G := Equiv.Perm (Fin n)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) _ Fintype.card_pos
  calc
    _ = n.choose 4 * ∑ _σ : G, k := by simp [Nat.mul_left_comm]
    _ ≤ n.choose 4 * ∑ σ : G, ∑ i, f (relabel σ (v i)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun σ _ => hit σ)
    _ = ∑ i, n.choose 4 * ∑ σ : G, f (relabel σ (v i)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ _i : ι, Fintype.card G * ∑ A, f A :=
      Finset.sum_congr rfl fun i _ => orbit_mass f (v i)
    _ = _ := by simp [Nat.mul_left_comm]

end K4

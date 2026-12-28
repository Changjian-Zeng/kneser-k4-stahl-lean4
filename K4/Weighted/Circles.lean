import K4.Weighted.Exact

namespace K4.Stahl
variable {n t : ℕ}

/-- σ assigns each point a position in the circular ordering. -/
def Stable (σ : Equiv.Perm (Fin n)) (A : Vertex n) : Prop :=
  ∀ i ∈ A.val, ∀ j ∈ A.val, (σ i).val + 1 ≠ (σ j).val ∧
    ((σ i).val + 1 = n → (σ j).val ≠ 0)

def Avoids (σ : Equiv.Perm (Fin n)) (F : ColorFamily n) : Prop :=
  ∀ A ∈ F, ¬ Stable σ A

/-- The only external stable-graph assertion used here. -/
def Schrijver : Prop :=
  ∀ {n : ℕ}, 11 ≤ n → n ≤ 36 → ∀ (σ : Equiv.Perm (Fin n))
    (P : PaletteAssignment n (n-7)), Separated P → ∃ A, Stable σ A ∧ P A = ∅

def place (σ : Equiv.Perm (Fin n)) (a i : Fin n) : Equiv.Perm (Fin n) :=
  σ.trans (Equiv.swap (σ a) i)

theorem placed (σ : Equiv.Perm (Fin n)) (a i : Fin n) : place σ a i a = i :=
  Equiv.swap_apply_left _ _

theorem fixed (σ : Equiv.Perm (Fin n)) (a i b j : Fin n)
    (h : σ b = j) (hne : b ≠ a) (hji : j ≠ i) : place σ a i b = j :=
  (Equiv.swap_apply_of_ne_of_ne (fun he => hne (σ.injective he))
    (show σ b ≠ i by rw [h]; exact hji)).trans h

theorem pair_order (hn : 4 ≤ n) (A B : Vertex n) :
    ∃ σ : Equiv.Perm (Fin n), ¬ Stable σ A ∧ ¬ Stable σ B := by
  obtain ⟨X,hX,h2⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.val.card by rw [A.property]; decide)
  have ht : 2 ≤ (B.val \ X).card := by
    have he := Finset.card_sdiff_add_card_inter B.val X
    have hi : (B.val ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    rw [B.property] at he
    omega
  obtain ⟨Y,hY,hy⟩ := Finset.exists_subset_card_eq ht
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp hy
  have ha := hX (by simp : a ∈ ({a,b} : Finset _))
  have hb := hX (by simp : b ∈ ({a,b} : Finset _))
  obtain ⟨hc,hc'⟩ := Finset.mem_sdiff.mp (hY (by simp : c ∈ ({c,d} : Finset _)))
  obtain ⟨hd,hd'⟩ := Finset.mem_sdiff.mp (hY (by simp : d ∈ ({c,d} : Finset _)))
  simp at hc' hd'
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  let s := place (Equiv.refl _) a i
  let u := place s b j
  let v := place u c k
  let z := place v d l
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [i,k] at this
  have hil : i ≠ l := by intro h; have := congrArg Fin.val h; simp [i,l] at this
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [j,k] at this
  have hjl : j ≠ l := by intro h; have := congrArg Fin.val h; simp [j,l] at this
  have hkl : k ≠ l := by intro h; have := congrArg Fin.val h; simp [k,l] at this
  have ea : z a = i := fixed v d l a i (fixed u c k a i
    (fixed s b j a i (placed _ _ _) hab hij) (Ne.symm hc'.1) hik) (Ne.symm hd'.1) hil
  have eb : z b = j := fixed v d l b j (fixed u c k b j
    (placed _ _ _) (Ne.symm hc'.2) hjk) (Ne.symm hd'.2) hjl
  have ec : z c = k := fixed v d l c k (placed _ _ _) hcd hkl
  have ed : z d = l := placed _ _ _
  exact ⟨z,fun h => (h a ha b hb).1 (by rw [ea,eb]),
    fun h => (h c hc d hd).1 (by rw [ec,ed])⟩

theorem avoid_two (hn : 4 ≤ n) (F : ColorFamily n) (hf : F.card ≤ 2) :
    ∃ σ, Avoids σ F := by
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨Equiv.refl _,fun A ha => (Finset.notMem_empty A ha).elim⟩
  · obtain ⟨A,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨σ,ha,_⟩ := pair_order hn A A
    exact ⟨σ,by simpa [Avoids]⟩
  · obtain ⟨A,B,_,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨σ,ha,hb⟩ := pair_order hn A B
    exact ⟨σ,by simp [Avoids,ha,hb]⟩

end K4.Stahl

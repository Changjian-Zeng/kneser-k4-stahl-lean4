import K4.Audit.Transfer

namespace K4.Cap

/-!
# Coordinate Left-Shifting on Four-Uniform Set Families (`ColorFamily k`)

Implements `(i, j)`-compression (`shiftFamily i j F`) via the involution `Equiv.swap i j` and proves:
1. Cardinality preservation (`shiftFamily_card`);
2. Membership characterization on the `{i, j}` fibers (`mem_shiftFamily_*`);
3. Intersection preservation (`shiftFamily_isIntersecting`);
4. Strict coordinate-weight decrease when `i < j` and `shiftFamily i j F ≠ F` (`shiftFamily_weight_lt`);
5. Monotonicity of off-point counts `outside x` for all `x ≠ i` (`outside_le_shiftFamily_of_ne`);
6. Structural properties of completely left-shifted families (`∀ i < j, shiftFamily i j F = F`):
   - `mem_swap_of_shifted`,
   - `outside_zero_le_of_shifted` (`0` minimizes `outside x`),
   - `mem_1234_and_1235_of_shifted_general` (`{1,2,3,4} ∈ F` and `{1,2,3,5} ∈ F`).
-/

/-! ## Section 1: Point-Swap Involution on `Vertex k` -/

def swapVertex {k : ℕ} (i j : Fin k) (A : Vertex k) : Vertex k :=
  ⟨A.val.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, A.property]⟩

@[simp]
theorem swapVertex_involutive {k : ℕ} (i j : Fin k) (A : Vertex k) :
    swapVertex i j (swapVertex i j A) = A := by
  apply Subtype.ext
  ext x
  simp [swapVertex]

theorem swapVertex_injective {k : ℕ} (i j : Fin k) :
    Function.Injective (swapVertex i j) := by
  intro A B h
  have := congrArg (swapVertex i j) h
  simpa using this

theorem mem_swapVertex_iff {k : ℕ} (i j : Fin k) (A : Vertex k) (x : Fin k) :
    x ∈ (swapVertex i j A).val ↔ Equiv.swap i j x ∈ A.val := by
  change x ∈ A.val.map (Equiv.swap i j).toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Equiv.swap i j (Equiv.swap i j y) ∈ A.val
    simpa using hy
  · intro hx
    exact ⟨Equiv.swap i j x, hx, by change Equiv.swap i j (Equiv.swap i j x) = x; simp⟩

theorem disjoint_swapVertex_iff {k : ℕ} (i j : Fin k) (A B : Vertex k) :
    Disjoint (swapVertex i j A).val (swapVertex i j B).val ↔ Disjoint A.val B.val :=
  Finset.disjoint_map (Equiv.swap i j).toEmbedding

theorem swapVertex_val_eq_insert_erase {k : ℕ} {i j : Fin k} {A : Vertex k}
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    (swapVertex i j A).val = insert i (A.val.erase j) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext x
  rw [mem_swapVertex_iff, Finset.mem_insert, Finset.mem_erase]
  by_cases hxi : x = i
  · subst hxi
    simp [Equiv.swap_apply_left, hj]
  · by_cases hxj : x = j
    · subst hxj
      simp [Equiv.swap_apply_right, hij.symm, hi]
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      simp [hxi, hxj]

/-! ## Section 2: `(i, j)`-Shifting Operator and Basic Invariants -/

def shiftMember {k : ℕ} (i j : Fin k) (F : ColorFamily k) (A : Vertex k) : Vertex k :=
  if j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F then swapVertex i j A else A

theorem shiftMember_pos {k : ℕ} {i j : Fin k} {F : ColorFamily k} {A : Vertex k}
    (h : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F) :
    shiftMember i j F A = swapVertex i j A := by
  unfold shiftMember
  split_ifs
  rfl

theorem shiftMember_neg {k : ℕ} {i j : Fin k} {F : ColorFamily k} {A : Vertex k}
    (h : ¬ (j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F)) :
    shiftMember i j F A = A := by
  unfold shiftMember
  split_ifs
  rfl

def shiftFamily {k : ℕ} (i j : Fin k) (F : ColorFamily k) : ColorFamily k :=
  F.image (shiftMember i j F)

theorem shiftMember_injOn {k : ℕ} (i j : Fin k) (F : ColorFamily k) :
    Set.InjOn (shiftMember i j F) ↑F := by
  intro A hA B hB heq
  have hA' : A ∈ F := hA
  have hB' : B ∈ F := hB
  by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
  · rw [shiftMember_pos cA] at heq
    by_cases cB : j ∈ B.val ∧ i ∉ B.val ∧ swapVertex i j B ∉ F
    · rw [shiftMember_pos cB] at heq
      exact swapVertex_injective i j heq
    · rw [shiftMember_neg cB] at heq
      exact (cA.2.2 (heq ▸ hB')).elim
  · rw [shiftMember_neg cA] at heq
    by_cases cB : j ∈ B.val ∧ i ∉ B.val ∧ swapVertex i j B ∉ F
    · rw [shiftMember_pos cB] at heq
      exact (cB.2.2 (heq.symm ▸ hA')).elim
    · rw [shiftMember_neg cB] at heq
      exact heq

theorem shiftFamily_card {k : ℕ} (i j : Fin k) (F : ColorFamily k) :
    (shiftFamily i j F).card = F.card :=
  Finset.card_image_of_injOn (shiftMember_injOn i j F)

/-! ## Section 3: Fiberwise Membership in `shiftFamily i j F` -/

theorem mem_shiftFamily_neither {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∉ X.val) (hj : j ∉ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      have hiX : i ∈ X.val := by
        rw [← hAX, mem_swapVertex_iff, Equiv.swap_apply_left]
        exact cA.1
      exact (hi hiX).elim
    · rw [shiftMember_neg cA] at hAX
      exact hAX ▸ hAF
  · intro hXF
    refine ⟨X, hXF, shiftMember_neg fun h => hj h.1⟩

theorem mem_shiftFamily_both {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∈ X.val) (hj : j ∈ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      have hjX : i ∈ A.val := by
        have := hj
        rwa [← hAX, mem_swapVertex_iff, Equiv.swap_apply_right] at this
      exact (cA.2.1 hjX).elim
    · rw [shiftMember_neg cA] at hAX
      exact hAX ▸ hAF
  · intro hXF
    refine ⟨X, hXF, shiftMember_neg fun h => h.2.1 hi⟩

theorem mem_shiftFamily_right_only {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∉ X.val) (hj : j ∈ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F ∧ swapVertex i j X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      have hiX : i ∈ X.val := by
        rw [← hAX, mem_swapVertex_iff, Equiv.swap_apply_left]
        exact cA.1
      exact (hi hiX).elim
    · rw [shiftMember_neg cA] at hAX
      subst hAX
      refine ⟨hAF, ?_⟩
      by_contra hnot
      exact cA ⟨hj, hi, hnot⟩
  · rintro ⟨hXF, hswapF⟩
    exact ⟨X, hXF, shiftMember_neg fun h => h.2.2 hswapF⟩

theorem mem_shiftFamily_left_only {k : ℕ} {i j : Fin k} (F : ColorFamily k)
    {X : Vertex k} (hi : i ∈ X.val) (hj : j ∉ X.val) :
    X ∈ shiftFamily i j F ↔ X ∈ F ∨ swapVertex i j X ∈ F := by
  unfold shiftFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hAF, hAX⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAX
      right
      rw [← hAX, swapVertex_involutive]
      exact hAF
    · rw [shiftMember_neg cA] at hAX
      left
      exact hAX ▸ hAF
  · intro hor
    by_cases hXF : X ∈ F
    · exact ⟨X, hXF, shiftMember_neg fun h => hj h.1⟩
    · rcases hor with hXF' | hswapF
      · exact (hXF hXF').elim
      · refine ⟨swapVertex i j X, hswapF, ?_⟩
        have hj' : j ∈ (swapVertex i j X).val := by
          rw [mem_swapVertex_iff, Equiv.swap_apply_right]; exact hi
        have hi' : i ∉ (swapVertex i j X).val := by
          rw [mem_swapVertex_iff, Equiv.swap_apply_left]; exact hj
        have hnot' : swapVertex i j (swapVertex i j X) ∉ F := by
          rw [swapVertex_involutive]; exact hXF
        rw [shiftMember_pos ⟨hj', hi', hnot'⟩, swapVertex_involutive]

/-! ## Section 4: Intersection Preservation, Weight Decrease, and `outside` Monotonicity -/

theorem shiftFamily_isIntersecting {k : ℕ} (i j : Fin k)
    (F : ColorFamily k) (hint : IsIntersecting F) :
    IsIntersecting (shiftFamily i j F) := by
  have hno_disj_F : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A.val B.val := by
    intro A hA B hB hd
    have heq := hint hA hB hd
    subst heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
    exact Finset.disjoint_left.mp hd hx hx
  intro X Y hX hY hd
  exfalso
  -- Helper: if X ∉ F and X ∈ shiftFamily i j F, then i ∈ X.val, j ∉ X.val, and swapVertex i j X ∈ F
  have hnew : ∀ Z ∈ shiftFamily i j F, Z ∉ F →
      i ∈ Z.val ∧ j ∉ Z.val ∧ swapVertex i j Z ∈ F := by
    intro Z hZ hZF
    obtain ⟨A, hAF, hAZ⟩ := Finset.mem_image.mp hZ
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA] at hAZ
      have hiZ : i ∈ Z.val := by
        rw [← hAZ, mem_swapVertex_iff, Equiv.swap_apply_left]; exact cA.1
      have hjZ : j ∉ Z.val := by
        rw [← hAZ, mem_swapVertex_iff, Equiv.swap_apply_right]; exact cA.2.1
      have hswZ : swapVertex i j Z ∈ F := by
        rw [← hAZ, swapVertex_involutive]; exact hAF
      exact ⟨hiZ, hjZ, hswZ⟩
    · rw [shiftMember_neg cA] at hAZ
      exact (hZF (hAZ ▸ hAF)).elim
  -- Helper: when one member Z is new (Z ∉ F) and the other W ∈ F is disjoint from Z
  have hone_new : ∀ Z W : Vertex k,
      Z ∈ shiftFamily i j F → Z ∉ F → W ∈ shiftFamily i j F → W ∈ F →
      Disjoint Z.val W.val → False := by
    intro Z W hZ hZF hW hWF hdZW
    obtain ⟨hiZ, hjZ, hswZ⟩ := hnew Z hZ hZF
    have hiW : i ∉ W.val := Finset.disjoint_left.mp hdZW hiZ
    by_cases hjW : j ∈ W.val
    · have hswW : swapVertex i j W ∈ F :=
        ((mem_shiftFamily_right_only F hiW hjW).mp hW).2
      have hd_sw : Disjoint (swapVertex i j Z).val (swapVertex i j W).val :=
        (disjoint_swapVertex_iff i j Z W).mpr hdZW
      exact hno_disj_F _ hswZ _ hswW hd_sw
    · have hd_A : Disjoint (swapVertex i j Z).val W.val := by
        refine Finset.disjoint_left.mpr fun x hxA hxW => ?_
        have hxi : x ≠ i := fun h => hiW (h ▸ hxW)
        have hxj : x ≠ j := fun h => hjW (h ▸ hxW)
        rw [mem_swapVertex_iff, Equiv.swap_apply_of_ne_of_ne hxi hxj] at hxA
        exact Finset.disjoint_left.mp hdZW hxA hxW
      exact hno_disj_F _ hswZ _ hWF hd_A
  by_cases hXF : X ∈ F
  · by_cases hYF : Y ∈ F
    · exact hno_disj_F X hXF Y hYF hd
    · exact hone_new Y X hY hYF hX hXF hd.symm
  · by_cases hYF : Y ∈ F
    · exact hone_new X Y hX hXF hY hYF hd
    · obtain ⟨hiX, _, _⟩ := hnew X hX hXF
      obtain ⟨hiY, _, _⟩ := hnew Y hY hYF
      exact Finset.disjoint_left.mp hd hiX hiY

def vertexWeight {k : ℕ} (A : Vertex k) : ℕ :=
  ∑ x ∈ A.val, x.val

def familyWeight {k : ℕ} (F : ColorFamily k) : ℕ :=
  ∑ A ∈ F, vertexWeight A

theorem swapVertex_weight_lt {k : ℕ} {i j : Fin k} (hij : i < j)
    {A : Vertex k} (hj : j ∈ A.val) (hi : i ∉ A.val) :
    vertexWeight (swapVertex i j A) < vertexWeight A := by
  unfold vertexWeight
  rw [swapVertex_val_eq_insert_erase hj hi]
  have hi_er : i ∉ A.val.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi_er]
  have heq := Finset.add_sum_erase A.val (fun x : Fin k => x.val) hj
  have hlt : i.val < j.val := hij
  omega

theorem shiftMember_weight_le {k : ℕ} {i j : Fin k} (hij : i < j)
    (F : ColorFamily k) (A : Vertex k) :
    vertexWeight (shiftMember i j F A) ≤ vertexWeight A := by
  by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
  · rw [shiftMember_pos cA]
    exact (swapVertex_weight_lt hij cA.1 cA.2.1).le
  · rw [shiftMember_neg cA]

theorem shiftFamily_weight_lt {k : ℕ} {i j : Fin k} (hij : i < j)
    (F : ColorFamily k) (hne : shiftFamily i j F ≠ F) :
    familyWeight (shiftFamily i j F) < familyWeight F := by
  unfold familyWeight shiftFamily
  rw [Finset.sum_image (shiftMember_injOn i j F)]
  have hex : ∃ A ∈ F, shiftMember i j F A ≠ A := by
    by_contra hall
    push Not at hall
    apply hne
    unfold shiftFamily
    ext X
    rw [Finset.mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩; rwa [hall A hA]
    · intro hX; exact ⟨X, hX, hall X hX⟩
  obtain ⟨A₀, hA₀, hne₀⟩ := hex
  have hlt₀ : vertexWeight (shiftMember i j F A₀) < vertexWeight A₀ := by
    by_cases cA : j ∈ A₀.val ∧ i ∉ A₀.val ∧ swapVertex i j A₀ ∉ F
    · rw [shiftMember_pos cA]
      exact swapVertex_weight_lt hij cA.1 cA.2.1
    · rw [shiftMember_neg cA] at hne₀
      exact (hne₀ rfl).elim
  exact Finset.sum_lt_sum (fun A _ => shiftMember_weight_le hij F A) ⟨A₀, hA₀, hlt₀⟩

theorem outside_le_shiftFamily_of_ne {k : ℕ} {i j x : Fin k} (hx : x ≠ i)
    (F : ColorFamily k) :
    (F.filter fun A => x ∉ A.val).card ≤
      ((shiftFamily i j F).filter fun A => x ∉ A.val).card := by
  apply Finset.card_le_card_of_injOn (shiftMember i j F)
  · intro A hA
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hAF, ?_⟩
    by_cases cA : j ∈ A.val ∧ i ∉ A.val ∧ swapVertex i j A ∉ F
    · rw [shiftMember_pos cA, mem_swapVertex_iff]
      have hxj : x ≠ j := fun h => hxA (h ▸ cA.1)
      rw [Equiv.swap_apply_of_ne_of_ne hx hxj]
      exact hxA
    · rw [shiftMember_neg cA]
      exact hxA
  · exact (shiftMember_injOn i j F).mono (Finset.filter_subset _ F)

/-! ## Section 5: Fully Left-Shifted Families -/

def IsLeftShifted {k : ℕ} (F : ColorFamily k) : Prop :=
  ∀ i j : Fin k, i < j → shiftFamily i j F = F

theorem mem_swap_of_shifted {k : ℕ} {F : ColorFamily k} (hsh : IsLeftShifted F)
    {i j : Fin k} (hij : i < j) {A : Vertex k} (hA : A ∈ F)
    (hj : j ∈ A.val) (hi : i ∉ A.val) :
    swapVertex i j A ∈ F := by
  by_contra hnot
  have hlt : vertexWeight (shiftMember i j F A) < vertexWeight A := by
    rw [shiftMember_pos ⟨hj, hi, hnot⟩]
    exact swapVertex_weight_lt hij hj hi
  have hsum_lt : familyWeight (shiftFamily i j F) < familyWeight F := by
    unfold familyWeight shiftFamily
    rw [Finset.sum_image (shiftMember_injOn i j F)]
    exact Finset.sum_lt_sum (fun B _ => shiftMember_weight_le hij F B) ⟨A, hA, hlt⟩
  rw [hsh i j hij] at hsum_lt
  exact Nat.lt_irrefl _ hsum_lt

theorem outside_zero_le_of_shifted {k : ℕ} (hk : 0 < k)
    {F : ColorFamily k} (hsh : IsLeftShifted F) (x : Fin k) :
    (F.filter fun A => (⟨0, hk⟩ : Fin k) ∉ A.val).card ≤
      (F.filter fun A => x ∉ A.val).card := by
  let z₀ : Fin k := ⟨0, hk⟩
  by_cases hxz : x = z₀
  · subst hxz; exact le_rfl
  · have hlt : z₀ < x := Nat.pos_of_ne_zero fun h => hxz (Fin.ext h)
    let g : Vertex k → Vertex k := fun A => if x ∈ A.val then swapVertex z₀ x A else A
    apply Finset.card_le_card_of_injOn g
    · intro A hA
      obtain ⟨hAF, hzA⟩ := Finset.mem_filter.mp hA
      by_cases hxA : x ∈ A.val
      · have hg : g A = swapVertex z₀ x A := by simp [g, hxA]
        rw [hg]
        refine Finset.mem_filter.mpr ⟨mem_swap_of_shifted hsh hlt hAF hxA hzA, ?_⟩
        rw [mem_swapVertex_iff, Equiv.swap_apply_right]
        exact hzA
      · have hg : g A = A := by simp [g, hxA]
        rw [hg]
        exact Finset.mem_filter.mpr ⟨hAF, hxA⟩
    · intro A hA B hB heq
      obtain ⟨_, hzA⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, hzB⟩ := Finset.mem_filter.mp hB
      dsimp only [g] at heq
      by_cases hxA : x ∈ A.val
      · simp only [hxA, ↓reduceIte] at heq
        by_cases hxB : x ∈ B.val
        · simp only [hxB, ↓reduceIte] at heq
          exact swapVertex_injective z₀ x heq
        · simp only [hxB, ↓reduceIte] at heq
          have hz_in : z₀ ∈ B.val := by
            rw [← heq, mem_swapVertex_iff, Equiv.swap_apply_left]; exact hxA
          exact (hzB hz_in).elim
      · simp only [hxA, ↓reduceIte] at heq
        by_cases hxB : x ∈ B.val
        · simp only [hxB, ↓reduceIte] at heq
          have hz_in : z₀ ∈ A.val := by
            rw [heq, mem_swapVertex_iff, Equiv.swap_apply_left]; exact hxB
          exact (hzA hz_in).elim
        · simp only [hxB, ↓reduceIte] at heq
          exact heq

/-- Canonical 4-vertex `{1, 2, 3, 4}` in `Fin k` for `6 ≤ k`. -/
def v1234 {k : ℕ} (hk : 6 ≤ k) : Vertex k :=
  ⟨{⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}, by
    have h1 : (⟨1, by omega⟩ : Fin k) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin k)) := by
      simp [Fin.ext_iff]
    have h2 : (⟨2, by omega⟩ : Fin k) ∉ ({⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin k)) := by
      simp [Fin.ext_iff]
    have h3 : (⟨3, by omega⟩ : Fin k) ≠ ⟨4, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]⟩

/-- Canonical 4-vertex `{1, 2, 3, 5}` in `Fin k` for `6 ≤ k`. -/
def v1235 {k : ℕ} (hk : 6 ≤ k) : Vertex k :=
  ⟨{⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩}, by
    have h1 : (⟨1, by omega⟩ : Fin k) ∉ ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩} : Finset (Fin k)) := by
      simp [Fin.ext_iff]
    have h2 : (⟨2, by omega⟩ : Fin k) ∉ ({⟨3, by omega⟩, ⟨5, by omega⟩} : Finset (Fin k)) := by
      simp [Fin.ext_iff]
    have h3 : (⟨3, by omega⟩ : Fin k) ≠ ⟨5, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h3]⟩

private theorem exists_pos_shift_of_ne_1234 {k : ℕ} (hk : 6 ≤ k)
    (A : Vertex k) (hz₀ : (⟨0, by omega⟩ : Fin k) ∉ A.val) (hne : A ≠ v1234 hk) :
    ∃ i j : Fin k, 0 < i.val ∧ i < j ∧ j ∈ A.val ∧ i ∉ A.val := by
  have hnot_sub : ¬ (v1234 hk).val ⊆ A.val := by
    intro hsub
    apply hne
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [A.property, (v1234 hk).property])).symm
  obtain ⟨i, hi1234, hiA⟩ := Finset.not_subset.mp hnot_sub
  have hi_bounds : 1 ≤ i.val ∧ i.val ≤ 4 := by
    simp only [v1234, Finset.mem_insert, Finset.mem_singleton] at hi1234
    rcases hi1234 with rfl | rfl | rfl | rfl <;> simp
  -- Not all elements of A.val can be in (v1234 hk).val, since (v1234 hk).val.erase i has card 3 < 4
  have hnot_A_sub : ¬ A.val ⊆ (v1234 hk).val := by
    intro hsubA
    have hsub_er : A.val ⊆ (v1234 hk).val.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ hx), hsubA hx⟩
    have hc := Finset.card_le_card hsub_er
    rw [A.property, Finset.card_erase_of_mem hi1234, (v1234 hk).property] at hc
    omega
  obtain ⟨j, hjA, hj_not⟩ := Finset.not_subset.mp hnot_A_sub
  have hj0 : j.val ≠ 0 := fun h => hz₀ ((Fin.ext h : j = ⟨0, by omega⟩) ▸ hjA)
  have hj5 : 5 ≤ j.val := by
    by_contra hlt5
    have h14 : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    apply hj_not
    simp only [v1234, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    exact h14
  exact ⟨i, j, by omega, show i.val < j.val by omega, hjA, hiA⟩

private theorem exists_pos_shift_of_ne_1234_1235 {k : ℕ} (hk : 7 ≤ k)
    (A : Vertex k) (hz₀ : (⟨0, by omega⟩ : Fin k) ∉ A.val)
    (hne4 : A ≠ v1234 (by omega)) (hne5 : A ≠ v1235 (by omega)) :
    ∃ i j : Fin k, 0 < i.val ∧ i < j ∧ j ∈ A.val ∧ i ∉ A.val ∧
      swapVertex i j A ≠ v1234 (by omega) := by
  let z₁ : Fin k := ⟨1, by omega⟩
  let z₂ : Fin k := ⟨2, by omega⟩
  let z₃ : Fin k := ⟨3, by omega⟩
  let z₄ : Fin k := ⟨4, by omega⟩
  let z₅ : Fin k := ⟨5, by omega⟩
  let C₃ : Finset (Fin k) := {z₁, z₂, z₃}
  have hC₃_card : C₃.card = 3 := by
    have h1 : z₁ ∉ ({z₂, z₃} : Finset (Fin k)) := by simp [z₁, z₂, z₃, Fin.ext_iff]
    have h2 : z₂ ≠ z₃ := by simp [z₂, z₃, Fin.ext_iff]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  by_cases hsub3 : C₃ ⊆ A.val
  · -- Branch 1: {1, 2, 3} ⊆ A.val; unique 4th element j ∈ A.val \ C₃ has j.val ≥ 6
    have hdiff1 : (A.val \ C₃).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub3, A.property, hC₃_card]
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hj_mem : j ∈ A.val \ C₃ := hj_eq ▸ Finset.mem_singleton_self j
    have hjA : j ∈ A.val := (Finset.mem_sdiff.mp hj_mem).1
    have hjC₃ : j ∉ C₃ := (Finset.mem_sdiff.mp hj_mem).2
    have hA_decomp : A.val = C₃ ∪ {j} := by
      rw [← hj_eq, Finset.union_sdiff_of_subset hsub3]
    have hj0 : j.val ≠ 0 := fun h => hz₀ ((Fin.ext h : j = ⟨0, by omega⟩) ▸ hjA)
    have hj_not123 : j.val ≠ 1 ∧ j.val ≠ 2 ∧ j.val ≠ 3 := by
      refine ⟨fun h => hjC₃ ?_, fun h => hjC₃ ?_, fun h => hjC₃ ?_⟩
      · simp [C₃, z₁, Fin.ext_iff, h]
      · simp [C₃, z₂, Fin.ext_iff, h]
      · simp [C₃, z₃, Fin.ext_iff, h]
    have hj_ne4 : j ≠ z₄ := by
      intro h; subst h
      apply hne4
      apply Subtype.ext
      ext x
      simp [hA_decomp, C₃, v1234, z₁, z₂, z₃, z₄]
    have hj_ne5 : j ≠ z₅ := by
      intro h; subst h
      apply hne5
      apply Subtype.ext
      ext x
      simp [hA_decomp, C₃, v1235, z₁, z₂, z₃, z₅]
    have hj6 : 6 ≤ j.val := by
      have : j.val ≠ 4 := fun h => hj_ne4 (Fin.ext h)
      have : j.val ≠ 5 := fun h => hj_ne5 (Fin.ext h)
      omega
    have hz₅_notA : z₅ ∉ A.val := by
      rw [hA_decomp, Finset.mem_union, Finset.mem_singleton]
      rintro (h5C | h5j)
      · simp [C₃, z₁, z₂, z₃, z₅, Fin.ext_iff] at h5C
      · exact hj_ne5 h5j.symm
    refine ⟨z₅, j, by simp [z₅], show z₅.val < j.val by simp [z₅]; omega, hjA, hz₅_notA, ?_⟩
    intro heq
    have hz₅_in : z₅ ∈ (swapVertex z₅ j A).val := by
      rw [mem_swapVertex_iff, Equiv.swap_apply_left]; exact hjA
    rw [heq] at hz₅_in
    simp [v1234, z₅, Fin.ext_iff] at hz₅_in
  · -- Branch 2: ∃ i ∈ {1, 2, 3} with i ∉ A.val
    obtain ⟨i, hiC₃, hiA⟩ := Finset.not_subset.mp hsub3
    have hi_bounds : 1 ≤ i.val ∧ i.val ≤ 3 := by
      simp only [C₃, z₁, z₂, z₃, Finset.mem_insert, Finset.mem_singleton] at hiC₃
      rcases hiC₃ with rfl | rfl | rfl <;> simp
    let H := A.val.filter fun x => 5 ≤ x.val
    let L := A.val.filter fun x => ¬ 5 ≤ x.val
    have hLH : H.card + L.card = 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := A.val) (fun x => 5 ≤ x.val)
      rw [A.property] at h; exact h
    have hL_sub4 : L ⊆ (v1234 (by omega)).val.erase i := by
      intro x hx
      obtain ⟨hxA, hx5⟩ := Finset.mem_filter.mp hx
      have hx0 : x.val ≠ 0 := fun h => hz₀ ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hxA)
      refine Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ hxA), ?_⟩
      have h14 : x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
      simp only [v1234, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      exact h14
    have hi1234 : i ∈ (v1234 (by omega)).val := by
      simp only [C₃, z₁, z₂, z₃, Finset.mem_insert, Finset.mem_singleton] at hiC₃
      rcases hiC₃ with rfl | rfl | rfl <;> simp [v1234]
    have hL_le3 : L.card ≤ 3 := by
      have hc := Finset.card_le_card hL_sub4
      rw [Finset.card_erase_of_mem hi1234, (v1234 (by omega)).property] at hc
      exact hc
    obtain ⟨w₁, hw₁H⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    obtain ⟨hw₁A, hw₁5⟩ := Finset.mem_filter.mp hw₁H
    by_cases hz₄A : z₄ ∈ A.val
    · -- Subcase 2a: z₄ ∈ A.val => swap i and z₄, leaving w₁ (≥ 5) inside!
      refine ⟨i, z₄, by omega, show i.val < z₄.val by simp [z₄]; omega, hz₄A, hiA, ?_⟩
      intro heq
      have hw₁_ne_i : w₁ ≠ i := fun h => by have := congrArg Fin.val h; omega
      have hw₁_ne_4 : w₁ ≠ z₄ := fun h => by have := congrArg Fin.val h; simp [z₄] at this; omega
      have hw₁_in : w₁ ∈ (swapVertex i z₄ A).val := by
        rw [mem_swapVertex_iff, Equiv.swap_apply_of_ne_of_ne hw₁_ne_i hw₁_ne_4]
        exact hw₁A
      rw [heq] at hw₁_in
      simp only [v1234, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hw₁_in
      omega
    · -- Subcase 2b: z₄ ∉ A.val => L ⊆ C₃.erase i (card 2), so 2 ≤ H.card!
      have hL_sub2 : L ⊆ C₃.erase i := by
        intro x hx
        obtain ⟨hxA, hx5⟩ := Finset.mem_filter.mp hx
        have hx0 : x.val ≠ 0 := fun h => hz₀ ((Fin.ext h : x = ⟨0, by omega⟩) ▸ hxA)
        have hx4 : x.val ≠ 4 := fun h => hz₄A ((Fin.ext h : x = z₄) ▸ hxA)
        refine Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ hxA), ?_⟩
        have h13 : x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
        simp only [C₃, z₁, z₂, z₃, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact h13
      have hL_le2 : L.card ≤ 2 := by
        have hc := Finset.card_le_card hL_sub2
        rw [Finset.card_erase_of_mem hiC₃, hC₃_card] at hc
        exact hc
      obtain ⟨u₁, hu₁H, u₂, hu₂H, hne_u⟩ :=
        Finset.one_lt_card.mp (show 1 < H.card by omega)
      obtain ⟨hu₁A, hu₁5⟩ := Finset.mem_filter.mp hu₁H
      obtain ⟨hu₂A, hu₂5⟩ := Finset.mem_filter.mp hu₂H
      refine ⟨i, u₁, by omega, show i.val < u₁.val by omega, hu₁A, hiA, ?_⟩
      intro heq
      have hu₂_ne_i : u₂ ≠ i := fun h => by have := congrArg Fin.val h; omega
      have hu₂_in : u₂ ∈ (swapVertex i u₁ A).val := by
        rw [mem_swapVertex_iff, Equiv.swap_apply_of_ne_of_ne hu₂_ne_i hne_u.symm]
        exact hu₂A
      rw [heq] at hu₂_in
      simp only [v1234, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu₂_in
      omega

/-- In any completely left-shifted family `F` on `k ≥ 7` points having at least 2 members
missing vertex `0`, both `{1, 2, 3, 4}` and `{1, 2, 3, 5}` belong to `F`. -/
theorem mem_1234_and_1235_of_shifted {k : ℕ} (hk : 7 ≤ k)
    {F : ColorFamily k} (hsh : IsLeftShifted F)
    (hout0 : 2 ≤ (F.filter fun A => (⟨0, by omega⟩ : Fin k) ∉ A.val).card) :
    v1234 (by omega) ∈ F ∧ v1235 (by omega) ∈ F := by
  let z₀ : Fin k := ⟨0, by omega⟩
  let G₀ := F.filter fun A => z₀ ∉ A.val
  have hG₀_card : 2 ≤ G₀.card := hout0
  have hG₀_nonempty : G₀.Nonempty := Finset.card_pos.mp (by omega)
  -- 1. Minimum-weight element of G₀ must be v1234
  obtain ⟨A, hAG₀, hAmin⟩ := Finset.exists_min_image G₀ vertexWeight hG₀_nonempty
  obtain ⟨hAF, hzA⟩ := Finset.mem_filter.mp hAG₀
  have hA_eq : A = v1234 (by omega) := by
    by_contra hne
    obtain ⟨i, j, hi0, hij, hjA, hiA⟩ := exists_pos_shift_of_ne_1234 (by omega) A hzA hne
    have hswF : swapVertex i j A ∈ F := mem_swap_of_shifted hsh hij hAF hjA hiA
    have hsw_z₀ : z₀ ∉ (swapVertex i j A).val := by
      rw [mem_swapVertex_iff]
      have hzi : z₀ ≠ i := fun h => by have := congrArg Fin.val h; simp [z₀] at this; omega
      have hzj : z₀ ≠ j := fun h => by
        have := congrArg Fin.val h; simp [z₀] at this; have : i.val < j.val := hij; omega
      rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
      exact hzA
    have hswG₀ : swapVertex i j A ∈ G₀ := Finset.mem_filter.mpr ⟨hswF, hsw_z₀⟩
    have hlt := swapVertex_weight_lt hij hjA hiA
    exact Nat.lt_irrefl _ (hlt.trans_le (hAmin _ hswG₀))
  have hv4_G₀ : v1234 (by omega) ∈ G₀ := hA_eq ▸ hAG₀
  have hv4_F : v1234 (by omega) ∈ F := hA_eq ▸ hAF
  -- 2. Minimum-weight element of G₀.erase v1234 must be v1235
  have hG₁_nonempty : (G₀.erase (v1234 (by omega))).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem hv4_G₀]
    omega
  obtain ⟨B, hBG₁, hBmin⟩ :=
    Finset.exists_min_image (G₀.erase (v1234 (by omega))) vertexWeight hG₁_nonempty
  have hne4 : B ≠ v1234 (by omega) := (Finset.mem_erase.mp hBG₁).1
  obtain ⟨hBF, hzB⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hBG₁).2
  have hB_eq : B = v1235 (by omega) := by
    by_contra hne5
    obtain ⟨i, j, hi0, hij, hjB, hiB, hsw_ne4⟩ :=
      exists_pos_shift_of_ne_1234_1235 hk B hzB hne4 hne5
    have hswF : swapVertex i j B ∈ F := mem_swap_of_shifted hsh hij hBF hjB hiB
    have hsw_z₀ : z₀ ∉ (swapVertex i j B).val := by
      rw [mem_swapVertex_iff]
      have hzi : z₀ ≠ i := fun h => by have := congrArg Fin.val h; simp [z₀] at this; omega
      have hzj : z₀ ≠ j := fun h => by
        have := congrArg Fin.val h; simp [z₀] at this; have : i.val < j.val := hij; omega
      rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
      exact hzB
    have hswG₁ : swapVertex i j B ∈ G₀.erase (v1234 (by omega)) :=
      Finset.mem_erase.mpr ⟨hsw_ne4, Finset.mem_filter.mpr ⟨hswF, hsw_z₀⟩⟩
    have hlt := swapVertex_weight_lt hij hjB hiB
    exact Nat.lt_irrefl _ (hlt.trans_le (hBmin _ hswG₁))
  exact ⟨hv4_F, hB_eq ▸ hBF⟩

end K4.Cap

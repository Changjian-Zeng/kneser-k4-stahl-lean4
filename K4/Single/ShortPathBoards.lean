import K4.Core.Basic

/-!
# Kernel-Verified Canonical `Fin 14` Short-Path Forest Boards

Checks the three canonical boards on `Fin 14` together in four blocks with
`decide +kernel`. Downstream modules import `canon_T1_ok`, `canon_T2_ok` and
`canon_T3_ok` from the resulting `.olean`.
-/

namespace K4.Single

/-- Unordered adjacency of `u, v` as consecutive entries in a list `L`. -/
def ListHasAdj {α : Type*} (L : List α) (u v : α) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < L.length),
    (L[k]'(Nat.lt_of_succ_lt hk) = u ∧ L[k + 1]'hk = v) ∨
    (L[k]'(Nat.lt_of_succ_lt hk) = v ∧ L[k + 1]'hk = u)

def nodupBool : List (Fin 14) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

theorem nodupBool_sound : ∀ {L : List (Fin 14)}, nodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupBool_sound h.2⟩

def listHasAdjBool (L : List (Fin 14)) (u v : Fin 14) : Bool :=
  match L with
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    ((a == u && b == v) || (a == v && b == u)) || listHasAdjBool (b :: rest) u v

theorem listHasAdjBool_sound : ∀ {L : List (Fin 14)} {u v : Fin 14},
    listHasAdjBool L u v = true → ListHasAdj L u v
  | [], _, _, h => by simp [listHasAdjBool] at h
  | [_], _, _, h => by simp [listHasAdjBool] at h
  | _ :: _ :: _, _, _, h => by
    simp only [listHasAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | htail
    · exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨k, hk, hcase⟩ := listHasAdjBool_sound htail
      exact ⟨k + 1, Nat.succ_lt_succ hk, hcase⟩

def listHitsPredBool (L : List (Fin 14)) (S : Fin 14 → Bool) : Bool :=
  match L with
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    (S a && S b) || listHitsPredBool (b :: rest) S

theorem listHitsPredBool_sound : ∀ {L : List (Fin 14)} {S : Fin 14 → Bool},
    listHitsPredBool L S = true → ∃ u v : Fin 14, S u = true ∧ S v = true ∧ ListHasAdj L u v
  | [], _, h => by simp [listHitsPredBool] at h
  | [_], _, h => by simp [listHitsPredBool] at h
  | a :: b :: _, _, h => by
    simp only [listHitsPredBool, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩ | htail
    · exact ⟨a, b, ha, hb, 0, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨u, v, hu, hv, k, hk, hcase⟩ := listHitsPredBool_sound htail
      exact ⟨u, v, hu, hv, k + 1, Nat.succ_lt_succ hk, hcase⟩

def checkValidPred (baseEdges : List (Fin 14 × Fin 14))
    (A B : Fin 14 → Bool) (L : List (Fin 14)) : Bool :=
  nodupBool L &&
  L.all (fun x => decide (x.val < 6) || A x || B x) &&
  baseEdges.all (fun e => listHasAdjBool L e.1 e.2) &&
  listHitsPredBool L A &&
  listHitsPredBool L B

private def walkComponent (adj : Fin 14 → List (Fin 14)) :
    ℕ → Fin 14 → Option (Fin 14) → List (Fin 14)
  | 0, _, _ => []
  | fuel + 1, cur, prev =>
    let nxts := (adj cur).filter fun w =>
      match prev with
      | none => true
      | some p => w != p
    match nxts with
    | [] => [cur]
    | nxt :: _ => cur :: walkComponent adj fuel nxt (some cur)

private def buildForestList (verts : List (Fin 14))
    (edges : List (Fin 14 × Fin 14)) : Option (List (Fin 14)) :=
  let adj : Fin 14 → List (Fin 14) := fun v =>
    edges.foldl (fun acc e =>
      if e.1 == v then
        if acc.contains e.2 then acc else e.2 :: acc
      else if e.2 == v then
        if acc.contains e.1 then acc else e.1 :: acc
      else acc) []
  if verts.any (fun v => decide (2 < (adj v).length)) then
    none
  else
    let st := verts.foldl (fun (st : List (Fin 14) × List (Fin 14)) v =>
      if st.2.contains v || decide (2 ≤ (adj v).length) then
        st
      else
        let comp := walkComponent adj 14 v none
        (st.1 ++ comp, st.2 ++ comp)) ([], [])
    if decide (st.2.length = verts.length) && verts.all (fun v => st.2.contains v) then
      some st.1
    else
      none

private def pairsOfList : List (Fin 14) → List (Fin 14 × Fin 14)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ pairsOfList xs

private def searchFin14Pred (baseEdges : List (Fin 14 × Fin 14))
    (A B : Fin 14 → Bool) : List (Fin 14) :=
  let verts := (List.finRange 14).filter fun x => decide (x.val < 6) || A x || B x
  let al := (List.finRange 14).filter A
  let bl := (List.finRange 14).filter B
  let pA := pairsOfList al
  let pB := pairsOfList bl
  let hitA := pA.filter fun e =>
    baseEdges.any fun b => (b.1 == e.1 && b.2 == e.2) || (b.1 == e.2 && b.2 == e.1)
  let hitB := pB.filter fun e =>
    baseEdges.any fun b => (b.1 == e.1 && b.2 == e.2) || (b.1 == e.2 && b.2 == e.1)
  let cA := match hitA with | e :: _ => [e] | [] => pA
  let cB := match hitB with | e :: _ => [e] | [] => pB
  let rec tryPairs : List (Fin 14 × Fin 14) → List (Fin 14)
    | [] => []
    | e1 :: rest1 =>
      let rec tryB : List (Fin 14 × Fin 14) → Option (List (Fin 14))
        | [] => none
        | e2 :: rest2 =>
          match buildForestList verts (e1 :: e2 :: baseEdges) with
          | some L =>
            if checkValidPred baseEdges A B L then some L else tryB rest2
          | none => tryB rest2
      match tryB cB with
      | some L => L
      | none => tryPairs rest1
  tryPairs cA

/-- For a canonical pair the allowed vertices form an initial interval.
Try orders of that interval with the block 0, ..., 5 intact. This block
contains every edge of T1, T2a and T3. Index by the *largest* allowed
vertex so a gap in a noncanonical input always fails the validity check. -/
private def intervalOrders (keep : Fin 14 → Bool) : List (List (Fin 14)) :=
  if keep 13 then
    [[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13]] else
  if keep 12 then
    [[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12]] else
  if keep 11 then
    [[8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7]] else
  if keep 10 then
    [[8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7],
     [9, 10, 6, 0, 1, 2, 3, 4, 5, 8, 7],
     [8, 6, 7, 0, 1, 2, 3, 4, 5, 10, 9]] else
  if keep 9 then
    [[8, 9, 0, 1, 2, 3, 4, 5, 6, 7],
     [9, 6, 0, 1, 2, 3, 4, 5, 8, 7],
     [8, 6, 7, 0, 1, 2, 3, 4, 5, 9]] else
  if keep 8 then
    [[8, 0, 1, 2, 3, 4, 5, 6, 7],
     [6, 0, 1, 2, 3, 4, 5, 8, 7],
     [8, 6, 7, 0, 1, 2, 3, 4, 5],
     [7, 6, 0, 1, 2, 3, 4, 5, 8],
     [7, 8, 0, 1, 2, 3, 4, 5, 6]] else
  if keep 7 then
    [[0, 1, 2, 3, 4, 5, 6, 7],
     [6, 0, 1, 2, 3, 4, 5, 7],
     [6, 7, 0, 1, 2, 3, 4, 5],
     [7, 6, 0, 1, 2, 3, 4, 5],
     [7, 0, 1, 2, 3, 4, 5, 6]] else
  if keep 6 then
    [[0, 1, 2, 3, 4, 5, 6],
     [6, 0, 1, 2, 3, 4, 5]] else
  [[0, 1, 2, 3, 4, 5]]

private def suggestOrder (A B : Fin 14 → Bool) : Option (List (Fin 14)) :=
  (intervalOrders fun x => A x || B x).find? fun L =>
    listHitsPredBool L A && listHitsPredBool L B

/-- Use a checked order when possible. The original search handles the
exceptional pairs and inputs outside the scope of the templates. -/
def solveFin14Pred (baseEdges : List (Fin 14 × Fin 14))
    (A B : Fin 14 → Bool) : List (Fin 14) :=
  match suggestOrder A B with
  | some L =>
    if checkValidPred baseEdges A B L then L else searchFin14Pred baseEdges A B
  | none => searchFin14Pred baseEdges A B

def maskBit (m : Fin 64) (i : Fin 6) : Bool :=
  ((m.val >>> i.val) &&& 1) == 1

def maskPop (m : Fin 64) : ℕ :=
  (if maskBit m 0 then 1 else 0) +
  (if maskBit m 1 then 1 else 0) +
  (if maskBit m 2 then 1 else 0) +
  (if maskBit m 3 then 1 else 0) +
  (if maskBit m 4 then 1 else 0) +
  (if maskBit m 5 then 1 else 0)

def canonPredA (m₁ : Fin 64) (r₁ : ℕ) (x : Fin 14) : Bool :=
  if h : x.val < 6 then maskBit m₁ ⟨x.val, h⟩
  else decide (x.val < 6 + r₁)

def canonPredB (m₂ : Fin 64) (r₁ r₂ j : ℕ) (x : Fin 14) : Bool :=
  if h : x.val < 6 then maskBit m₂ ⟨x.val, h⟩
  else decide (x.val < 6 + j) || (decide (6 + r₁ ≤ x.val) && decide (x.val < 6 + r₁ + (r₂ - j)))

def edgesT1 : List (Fin 14 × Fin 14) := [(0, 1), (1, 2), (2, 3), (3, 4)]
def edgesT2a : List (Fin 14 × Fin 14) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
def edgesT2b : List (Fin 14 × Fin 14) := [(5, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
def edgesT3 : List (Fin 14 × Fin 14) := [(0, 1), (1, 2), (3, 4), (4, 5)]

def checkCanonPair (opts : List (List (Fin 14 × Fin 14)))
    (m₁ m₂ : Fin 64) (j : Fin 5) : Bool :=
  let k₁ := maskPop m₁
  let k₂ := maskPop m₂
  if decide (k₁ ≤ 4) && decide (k₂ ≤ 4) then
    let r₁ := 4 - k₁
    let r₂ := 4 - k₂
    if decide (j.val ≤ r₁) && decide (j.val ≤ r₂) && decide (r₁ + r₂ - j.val ≤ 8) then
      let A := canonPredA m₁ r₁
      let B := canonPredB m₂ r₁ r₂ j.val
      opts.any fun be => checkValidPred be A B (solveFin14Pred be A B)
    else true
  else true

-- Share the canonical predicates and proposed order between all three checks.
-- Four independent reductions bound peak kernel memory on small CI workers.
private def boardsOK (m₁ m₂ : Fin 64) (j : Fin 5) : Prop :=
  checkCanonPair [edgesT1] m₁ m₂ j = true ∧
  checkCanonPair [edgesT2a, edgesT2b] m₁ m₂ j = true ∧
  checkCanonPair [edgesT3] m₁ m₂ j = true

private def boardIndex (b : Fin 4) (i : Fin 16) : Fin 64 :=
  ⟨16 * b.val + i.val, by omega⟩

private abbrev checkBlock (b : Fin 4) : Prop :=
  ∀ (i : Fin 16) (m₂ : Fin 64) (j : Fin 5), boardsOK (boardIndex b i) m₂ j

set_option maxHeartbeats 4000000 in
private theorem block0 : checkBlock 0 := by
  unfold checkBlock boardsOK
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem block1 : checkBlock 1 := by
  unfold checkBlock boardsOK
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem block2 : checkBlock 2 := by
  unfold checkBlock boardsOK
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem block3 : checkBlock 3 := by
  unfold checkBlock boardsOK
  decide +kernel

private theorem canon_all_ok (m₁ m₂ : Fin 64) (j : Fin 5) : boardsOK m₁ m₂ j := by
  let b : Fin 4 := ⟨m₁.val / 16, by omega⟩
  let i : Fin 16 := ⟨m₁.val % 16, by omega⟩
  have h : boardIndex b i = m₁ := by
    apply Fin.ext
    change 16 * (m₁.val / 16) + m₁.val % 16 = m₁.val
    omega
  have cases4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rw [← h]
  rcases cases4 b with hb | hb | hb | hb
  · rw [hb]
    exact block0 i m₂ j
  · rw [hb]
    exact block1 i m₂ j
  · rw [hb]
    exact block2 i m₂ j
  · rw [hb]
    exact block3 i m₂ j

theorem canon_T1_ok :
    ∀ m₁ : Fin 64, ∀ m₂ : Fin 64, ∀ j : Fin 5,
      checkCanonPair [edgesT1] m₁ m₂ j = true :=
  fun m₁ m₂ j => (canon_all_ok m₁ m₂ j).1

theorem canon_T2_ok :
    ∀ m₁ : Fin 64, ∀ m₂ : Fin 64, ∀ j : Fin 5,
      checkCanonPair [edgesT2a, edgesT2b] m₁ m₂ j = true :=
  fun m₁ m₂ j => (canon_all_ok m₁ m₂ j).2.1

theorem canon_T3_ok :
    ∀ m₁ : Fin 64, ∀ m₂ : Fin 64, ∀ j : Fin 5,
      checkCanonPair [edgesT3] m₁ m₂ j = true :=
  fun m₁ m₂ j => (canon_all_ok m₁ m₂ j).2.2

end K4.Single

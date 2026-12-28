import K4.Audit.Shape
import K4.Weighted.Reduction

namespace K4.Shape
variable {n m u t : ℕ}

def General (F : ColorFamily n) : Prop :=
  ∀ x : Fin n, 2 ≤ (F.filter fun A => x ∉ A.val).card

def onPoints (F : ColorFamily n) (S : Finset (Fin n)) := F.filter fun A => A.val ⊆ S

/-- A new center of a restriction leaves a four-set of the original family
outside the retained ground set. Its trace has size at most three. -/
theorem new_center (F : ColorFamily n) (hi : IsIntersecting F) (hg : General F)
    (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S)
    (hc : ((onPoints F S).filter fun A => x ∉ A.val).card ≤ 1) :
    (onPoints F S).card ≤ 1 + ((S.card-1).choose 3 - (S.card-4).choose 3) := by
  have lost : ¬ (F.filter fun A => x ∉ A.val) ⊆
      ((onPoints F S).filter fun A => x ∉ A.val) := by
    intro sub
    have := (hg x).trans ((Finset.card_le_card sub).trans hc)
    omega
  obtain ⟨B,hB,hn⟩ := Finset.not_subset.mp lost
  obtain ⟨hb,hbx⟩ := Finset.mem_filter.mp hB
  have hout : ¬ B.val ⊆ S := fun sub =>
    hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,sub⟩,hbx⟩)
  let Y := S \ {x}
  have hy : Y.card = S.card - 1 := by
    rw [show Y = S \ {x} from rfl, Finset.card_sdiff_of_subset (by simpa using hx)]
    simp
  have h3 : (Y ∩ B.val).card ≤ 3 := by
    have hlt : (Y ∩ B.val).card < B.val.card := by
      exact Finset.card_lt_card ⟨Finset.inter_subset_right,fun h =>
        hout ((h.trans Finset.inter_subset_left).trans Finset.sdiff_subset)⟩
    rw [B.property] at hlt
    omega
  let G := (onPoints F S).filter fun A => x ∈ A.val
  have hhit : ∀ A ∈ G, ¬ Disjoint A.val B.val := by
    intro A ha hd
    obtain ⟨ha',hax⟩ := Finset.mem_filter.mp ha
    have he := hi (Finset.mem_filter.mp ha').1 hb hd
    exact hbx (he ▸ hax)
  have hbound := hit_bound G {x} Y B.val 3 3 (by simp) h3 (by simpa using hbx)
    (fun A ha => Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ha).2)
    (fun A ha => Finset.sdiff_subset_sdiff_left _ (Finset.mem_filter.mp
      (Finset.mem_filter.mp ha).1).2) hhit
  rw [hy, Nat.sub_sub, show 1+3 = (4:ℕ) by decide] at hbound
  have eq := Finset.card_filter_add_card_filter_not (s := onPoints F S) (fun A => x ∈ A.val)
  unfold G at hbound
  omega

/-- Renaming the retained points does not lose any original member on them. -/
theorem original_on_points (P : PaletteAssignment n u) (e : Fin m ↪ Fin n)
    (g : Fin t ↪ Fin u) (c : Fin t) :
    onPoints (colorClass P (g c)) (Finset.univ.map e) =
      (colorClass (restrictPalette P e g) c).map (liftVertex e) := by
  ext A
  constructor
  · intro h
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp h
    let X := Finset.univ.filter fun i => e i ∈ A.val
    have hx : X.map e = A.val := by
      ext y
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hi).2
      · intro h
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (hs h)
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    let B : Vertex m := ⟨X,by rw [← Finset.card_map (f := e),hx,A.property]⟩
    have he : liftVertex e B = A := Subtype.ext hx
    refine Finset.mem_map.mpr ⟨B,?_,he⟩
    simp [colorClass,restrictPalette,he] at ha ⊢
    exact ha
  · intro h
    obtain ⟨B,hb,rfl⟩ := Finset.mem_map.mp h
    refine Finset.mem_filter.mpr ⟨?_,Finset.map_subset_map.mpr (Finset.subset_univ _)⟩
    simpa [colorClass,restrictPalette] using hb

/-- No bound on the original ground-set size is required. In particular, the
strict threshold forces the actual residual color class to retain diversity 2. -/
theorem retained_general (P : PaletteAssignment n u) (hp : Separated P)
    (e : Fin m ↪ Fin n) (g : Fin t ↪ Fin u) (c : Fin t)
    (hg : General (colorClass P (g c))) (hm : 5 ≤ m)
    (hl : Sieve.general m - (m-5) < (colorClass (restrictPalette P e g) c).card) :
    General (colorClass (restrictPalette P e g) c) := by
  intro i
  by_contra! h
  have has : e i ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hsmall : ((onPoints (colorClass P (g c)) (Finset.univ.map e)).filter
      fun A => e i ∉ A.val).card ≤ 1 := by
    rw [original_on_points P e g c,Finset.filter_map,Finset.card_map]
    have eq : (fun A : Vertex m => e i ∉ (liftVertex e A).val) = (fun A => i ∉ A.val) := by
      funext A
      change (e i ∉ A.val.map e) = _
      simp
    have heq : ((colorClass (restrictPalette P e g) c).filter
        ((fun A : Vertex n => e i ∉ A.val) ∘ ⇑(liftVertex e))) =
        ((colorClass (restrictPalette P e g) c).filter fun A => i ∉ A.val) := by
      ext A
      simp only [Finset.mem_filter, Function.comp_apply, congrFun eq A]
    rw [heq]
    omega
  have ht := new_center _ (colorClass_isIntersecting P hp _) hg _ has hsmall
  rw [original_on_points P e g c,Finset.card_map,Finset.card_map,Finset.card_univ,
    Fintype.card_fin] at ht
  unfold Sieve.general Sieve.star at hl
  omega

/-- Isolate the global diversity bound still needed from the restricted
version used by the final sieve. No additional restriction theorem is assumed. -/
def GlobalBound : Prop := ∀ {k : ℕ}, 9 ≤ k → ∀ F : ColorFamily k,
  IsIntersecting F → General F → F.card ≤ Sieve.general k

theorem restricted_bound (cap : GlobalBound) (P : PaletteAssignment n u)
    (hp : Separated P) (H : Finset (Fin u))
    (source : ∀ c ∈ Hᶜ, General (colorClass P c)) : Sieve.RestrictedBound P H := by
  intro m hm e g hg c
  have hc : g c ∈ Hᶜ := by
    have hin : g c ∈ Finset.univ.map g := Finset.mem_map.mpr ⟨c,Finset.mem_univ _,rfl⟩
    have hgc : g c ∉ removed g := fun h => (Finset.mem_sdiff.mp h).2 hin
    rw [hg] at hgc
    exact Finset.mem_compl.mpr hgc
  by_contra! h
  have hlarge := retained_general P hp e g c (source _ hc) (by omega) (by omega)
  exact (Nat.not_le.mpr h) (cap hm _ (colorClass_isIntersecting _ (hp.restrict e g) c) hlarge)

end K4.Shape

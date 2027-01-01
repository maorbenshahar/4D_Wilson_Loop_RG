module

public import CoreLean.WilsonLoop.Proof.ArcWordSplit
public import CoreLean.WilsonLoop.Proof.GroupInsertion
public import CoreLean.WilsonLoop.Proof.TermFactors
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# The word of a compatible family of groups of the step

## Main definitions

* `StepGroup.IsCompatibleFamily` tests compatibility on the constituent sets.
* `StepGroup.insertionFactors` indexes the untouched members and marked polymers.

## Main statements

`StepGroup.IsCompatibleFamily.word_insertion` evaluates the word of the insertions
as the numerical factor of the term times the word of these tensor factors.

## Implementation notes

The tilings of individual groups combine because their arc sets are disjoint. On
elementary tensors we can therefore refine all intervals at once. For arbitrary
tensors we index the inputs of the composed multilinear map by a group and one
of its factors. Each factor occurs exactly once.

## References

[WL] `def:groups-of-step`, `prop:regrouping`, `eq:regrouped`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop.StepGroup

open TermConstituent CyclicArc

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)]
  [DecidableEq (TermConstituent γ t.label.ord_le hk)]
  (𝔄 : Finset (StepGroup hk F P))

/-- Compatibility in [WL] `prop:regrouping` for groups given with their constituents. -/
def IsCompatibleFamily : Prop :=
  IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
    (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P))
    (𝔄.image StepGroup.constituents)

section Geometry

variable [Finite κ]

/-- The intervals carrying one tensor in [WL] `def:groups-of-step`. -/
def factorIntervals : TermGroup C γ t.label.ord_le ⊕
      MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk) (TermGroup C γ t.label.ord_le) →
    Finset (Σ c, CyclicArc (γ c).length)
  | .inl W => W.2.intervals
  | .inr M => M.tensorPieces

/-- The untouched members and marked polymers in [WL] `eq:regrouped`. -/
def insertionFactors : Finset (TermGroup C γ t.label.ord_le ⊕
      MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk) (TermGroup C γ t.label.ord_le)) :=
  (𝔄.biUnion fun A ↦ A.untouchedMembers).disjSum
    (open scoped Classical in 𝔄.biUnion fun A ↦ A.constituents.toRight)

omit [Finite κ] [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
/-- An old member contributes exactly when untouched in some group ([WL] `eq:regrouped`). -/
@[simp] theorem inl_mem_insertionFactors {W} :
    .inl W ∈ insertionFactors 𝔄 ↔ ∃ A ∈ 𝔄, W ∈ A.untouchedMembers := by
  simp [insertionFactors]

omit [Finite κ] [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
/-- A marked polymer contributes exactly when it belongs to a group ([WL] `eq:regrouped`). -/
@[simp] theorem inr_mem_insertionFactors {M} :
    .inr M ∈ insertionFactors 𝔄 ↔ ∃ A ∈ 𝔄, M ∈ A.constituents.toRight := by
  simp [insertionFactors]

variable {𝔄}

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- The intervals of compatible groups form an arc family ([WL] `prop:regrouping`). -/
theorem IsCompatibleFamily.isArcFamily (h : IsCompatibleFamily 𝔄) :
    IsArcFamily (fun A : StepGroup hk F P ↦ A.toInsertionGroup.intervals) 𝔄 := by
  refine isArcFamily_iff.2 ⟨fun A _ ↦ A.toInsertionGroup.intervals_nonempty,
    fun A _ ↦ A.toInsertionGroup.len_pos, ?_⟩
  rintro ⟨A, I⟩ ha ⟨B, J⟩ hb hne
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at ha hb
  by_cases hab : A = B
  · subst B
    exact A.toInsertionGroup.pairwiseDisjoint_places ha.2 hb.2 fun e ↦ hne (by rw [e])
  have hm := ((isCompatibleMergeFamily_and_iff_isGroupFamily
    (fun _ hv ↦ hv.carriersValid)).2 h).1.isMergeFamily
  have hd := hm.disjoint_arcSet (mem_image_of_mem _ ha.1) (mem_image_of_mem _ hb.1)
    (fun e ↦ hab (StepGroup.ext e))
  rw [← A.places_toInsertionGroup, ← B.places_toInsertionGroup] at hd
  exact (disjoint_coe.1 hd).mono (A.toInsertionGroup.places_subset_of_mem ha.2)
    (B.toInsertionGroup.places_subset_of_mem hb.2)

/-- Tiling of the entire family by transports and tensor factors ([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.isTiling (h : IsCompatibleFamily 𝔄) :
    IsTiling (𝔄.biUnion fun A ↦ A.factorArcs)
      (𝔄.biUnion fun A ↦ A.toInsertionGroup.intervals) :=
  h.isArcFamily.isTiling_biUnion fun A _ ↦ A.isTiling_factorArcs

private abbrev LocalFactor (A : StepGroup hk F P) :=
  A.untouchedMembers ⊕ A.constituents.toRight

/-- Forget the group of a factor ([WL] `def:groups-of-step`). -/
private def factorAt (A : 𝔄) : A.1.LocalFactor → insertionFactors 𝔄
  | .inl W => ⟨.inl W, (inl_mem_insertionFactors 𝔄).2 ⟨A, A.2, W.2⟩⟩
  | .inr M => ⟨.inr M, (inr_mem_insertionFactors 𝔄).2 ⟨A, A.2, M.2⟩⟩

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] [Finite κ] in
private theorem factorAt_surjective :
    Function.Surjective (fun i : Σ A : 𝔄, A.1.LocalFactor ↦ factorAt i.1 i.2) := by
  rintro ⟨W | M, hi⟩
  · obtain ⟨A, hA, hW⟩ := (inl_mem_insertionFactors 𝔄).1 hi
    exact ⟨⟨⟨A, hA⟩, .inl ⟨W, hW⟩⟩, rfl⟩
  · obtain ⟨A, hA, hM⟩ := (inr_mem_insertionFactors 𝔄).1 hi
    exact ⟨⟨⟨A, hA⟩, .inr ⟨M, hM⟩⟩, rfl⟩

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
private theorem factorIntervals_nonempty (i : insertionFactors 𝔄) :
    (factorIntervals (t := t) (hk := hk) i.1).Nonempty := by
  obtain ⟨⟨A, W | M⟩, rfl⟩ := factorAt_surjective i
  · exact W.1.2.intervals_nonempty
  · have hm := mem_toRight.1 M.2
    have hoc : M.1.occupied.Nonempty := by
      cases he : loopHull M.1.occupied with
      | some J => exact ⟨_, start_mem_of_loopHull_eq_some he⟩
      | none =>
        rw [← hullPlaces_of_loopHull_eq_none he]
        exact A.1.pieces_nonempty _ hm
    obtain ⟨p, hp⟩ := hoc
    obtain ⟨R, hr, I, hi, -⟩ := A.1.isTerm.touchingValid.exists_groupPiece hm hp
    exact ⟨I, MarkedConstituent.mem_tensorPieces.2 ⟨R, hr, hi⟩⟩

/-- The tensor factor owning a tile, or `none` for a transport ([WL] `def:groups-of-step`). -/
private def tileOwner (A : 𝔄) : A.1.transportArcs ⊕
    (Σ W : A.1.untouchedMembers, W.1.2.intervals) ⊕
    (Σ M : A.1.constituents.toRight, M.1.tensorPieces) → Option (insertionFactors 𝔄)
  | .inl _ => none
  | .inr (.inl w) => some (factorAt A (.inl w.1))
  | .inr (.inr m) => some (factorAt A (.inr m.1))

private theorem IsCompatibleFamily.eq_of_factorArc_eq (h : IsCompatibleFamily 𝔄)
    {A B : 𝔄} {i j} (he : A.1.factorArc i = B.1.factorArc j) : A = B := by
  have hp := head_mem_places (A.1.len_factorArc_pos i)
  have ha := A.1.exists_mem_places_factorArc.1 ⟨i, hp⟩
  have hb := B.1.exists_mem_places_factorArc.1 ⟨j, he ▸ hp⟩
  obtain ⟨I, hi, hpI⟩ := A.1.toInsertionGroup.mem_places.1 ha
  obtain ⟨J, hj, hpJ⟩ := B.1.toInsertionGroup.mem_places.1 hb
  rw [← he] at hpJ
  exact Subtype.ext (h.isArcFamily.eq_of_not_disjoint A.2 B.2 hi hj
    (not_disjoint_iff.2 ⟨_, hpI, hpJ⟩)).1

omit [Finite κ] in
private theorem IsCompatibleFamily.factorAt_bijective (h : IsCompatibleFamily 𝔄) :
    Function.Bijective (fun i : Σ A : 𝔄, A.1.LocalFactor ↦ factorAt i.1 i.2) := by
  refine ⟨?_, factorAt_surjective⟩
  rintro ⟨A, i⟩ ⟨B, j⟩ he
  have uniq {c} (ha : c ∈ A.1.constituents) (hb : c ∈ B.1.constituents) : A = B := by
    by_contra hne
    exact disjoint_left.1 (h.pairwise (mem_image_of_mem _ A.2) (mem_image_of_mem _ B.2)
      (fun e ↦ hne (Subtype.ext (StepGroup.ext e)))).1 ha hb
  have he' := congrArg Subtype.val he
  rcases i with ⟨W, hw⟩ | ⟨M, hm⟩ <;> rcases j with ⟨V, hv⟩ | ⟨L, hl⟩ <;>
    simp only [factorAt, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he'
  · subst V
    obtain rfl := uniq (mem_constituents_of_mem_untouchedMembers hw)
      (mem_constituents_of_mem_untouchedMembers hv)
    rfl
  · subst L
    obtain rfl := uniq (mem_toRight.1 hm) (mem_toRight.1 hl)
    rfl

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
private theorem exists_tile_of_mem (i : insertionFactors 𝔄) {I}
    (hi : I ∈ factorIntervals (t := t) (hk := hk) i.1) :
    ∃ A : 𝔄, ∃ j, A.1.factorArc j = I ∧ tileOwner A j = some i := by
  obtain ⟨⟨A, W | M⟩, rfl⟩ := factorAt_surjective i
  · exact ⟨A, .inr (.inl ⟨W, I, hi⟩), rfl, rfl⟩
  · exact ⟨A, .inr (.inr ⟨M, I, hi⟩), rfl, rfl⟩

private theorem IsCompatibleFamily.tileOwner_eq (h : IsCompatibleFamily 𝔄)
    {A B : 𝔄} {i j} (he : A.1.factorArc i = B.1.factorArc j) :
    tileOwner A i = tileOwner B j := by
  obtain rfl := h.eq_of_factorArc_eq (A := A) (B := B) he
  exact congrArg (tileOwner A) (A.1.factorArc_injective he)

private theorem IsCompatibleFamily.notMem_intervals_of_transport (h : IsCompatibleFamily 𝔄)
    (A : 𝔄) {I} (hi : I ∈ A.1.transportArcs) :
    I ∉ (insertionFactors 𝔄).biUnion (factorIntervals (t := t) (hk := hk)) := by
  intro hI
  obtain ⟨i, hi', hI⟩ := mem_biUnion.1 hI
  obtain ⟨B, j, hj, hown⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨i, hi'⟩ hI
  have he := h.tileOwner_eq (A := B) (B := A) (i := j) (j := .inl ⟨I, hi⟩) hj
  exact Option.some_ne_none _ (hown.symm.trans he)

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
private theorem intervals_subset_tiles :
    (insertionFactors 𝔄).biUnion (factorIntervals (t := t) (hk := hk)) ⊆
      𝔄.biUnion fun A ↦ A.factorArcs := by
  intro I hI
  obtain ⟨i, hi, hI⟩ := mem_biUnion.1 hI
  obtain ⟨A, k, hk, -⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨i, hi⟩ hI
  exact mem_biUnion.2 ⟨A, A.2, mem_image.2 ⟨k, mem_univ _, hk⟩⟩

/-- The untouched members and marked polymers of compatible groups form an arc family
on their actual tensor intervals ([WL] `prop:regrouping`). -/
theorem IsCompatibleFamily.isArcFamily_factors (h : IsCompatibleFamily 𝔄) :
    IsArcFamily (factorIntervals (t := t) (hk := hk)) (insertionFactors 𝔄) := by
  refine ⟨fun i hi ↦ factorIntervals_nonempty ⟨i, hi⟩, ?_,
    h.isTiling.isDisjointArcs.mono intervals_subset_tiles⟩
  intro i hi j hj hne
  refine disjoint_left.2 fun I hiI hjI ↦ hne ?_
  obtain ⟨A, x, hx, hxa⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨i, hi⟩ hiI
  obtain ⟨B, y, hy, hyb⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨j, hj⟩ hjI
  have he := h.tileOwner_eq (A := A) (B := B) (hx.trans hy.symm)
  exact congrArg Subtype.val (Option.some.inj (hxa.symm.trans (he.trans hyb)))

/-- The input tensor of an untouched member or marked polymer ([WL] `def:groups-of-step`). -/
def familyFactorTensor (y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ∀ i : TermGroup C γ t.label.ord_le ⊕
      MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk) (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) i,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ
  | .inl W => y W
  | .inr M => h M

end Geometry

variable {𝔄}

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- The scalar of the union is the product of the group scalars ([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.termFactor_biUnion (h : IsCompatibleFamily 𝔄)
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ) :
    termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        (𝔄.biUnion StepGroup.constituents) =
      ∏ A : 𝔄, termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        A.1.constituents := by
  have he := termFactor_sup_of_isGroupFamily (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀)
    F.clusterNumber (fun _ hv ↦ hv.carriersValid) h
  rw [sup_image, sup_eq_biUnion, prod_image (fun _ _ _ _ e ↦ StepGroup.ext e)] at he
  exact he.trans (prod_coe_sort 𝔄 (fun A ↦ termFactor (linkFactor φ φ₀)
    (vacuumOccurrenceFactor φ₀) F.clusterNumber A.constituents)).symm

/-! ### The composed multilinear map -/

variable [Fintype κ] (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)

/-- Contract the member and polymer slots of one group ([WL] `def:groups-of-step`). -/
private def contractionMap (A : 𝔄) :
    (Π i : A.1.LocalFactor, ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) (factorAt A i).1,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₘₗ[ℂ]
    ⨂[ℂ] I : A.1.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  (TensorProduct.lift (A.1.contraction (transportTensor ℂ u A.1.transportArcs))).compMultilinearMap
    (MultilinearMap.domCoprodDep (σ := RingHom.id ℂ) (N := fun i : A.1.LocalFactor ↦
      ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) (factorAt A i).1,
        Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
      (PiTensorProduct.tprod ℂ (s := fun W : A.1.untouchedMembers ↦
        ⨂[ℂ] I : W.1.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ))
      (PiTensorProduct.tprod ℂ (s := fun M : A.1.constituents.toRight ↦
        ⨂[ℂ] I : M.1.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)))

/-- The contraction word, indexed by the factors of the whole family
([WL] `prop:regrouping`). -/
private def IsCompatibleFamily.contractionWord (h : IsCompatibleFamily 𝔄) :
    (Π i : insertionFactors 𝔄, ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) i.1,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₘₗ[ℂ] ℂ :=
  (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id ℂ)
    (fun i : insertionFactors 𝔄 ↦ ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) i.1,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ℂ
    (Equiv.ofBijective _ h.factorAt_bijective).symm).symm
    ((h.isArcFamily.word (fun _ ↦ ntrL) u).toMultilinearMap.compMultilinearMap
      fun A ↦ contractionMap u A)

/-- Evaluate a group contraction on elementary factors using the tiling of the whole
family ([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.contractionMap_tprod (h : IsCompatibleFamily 𝔄) (A : 𝔄)
    (B : ∀ J : Σ c, CyclicArc (γ c).length, Matrix (Fin (d J.1)) (Fin (d J.1)) ℂ)
    (hB : ∀ J ∉ (insertionFactors 𝔄).biUnion (factorIntervals (t := t) (hk := hk)),
      B J = ((elems (γ J.1) J.2).map (u J.1)).prod) :
    contractionMap u A (fun i ↦
      ⨂ₜ[ℂ] I : factorIntervals (t := t) (hk := hk) (factorAt A i).1, B I) =
      ⨂ₜ[ℂ] I : A.1.toInsertionGroup.intervals,
        orderedProd (𝒳 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
          (𝔄.biUnion fun A ↦ A.factorArcs) B I := by
  have htr : transportTensor ℂ u A.1.transportArcs =
      ⨂ₜ[ℂ] I : A.1.transportArcs, B I := by
    exact congrArg (PiTensorProduct.tprod ℂ) <| funext fun I ↦
      (hB I (h.notMem_intervals_of_transport A I.2)).symm
  simp only [contractionMap, LinearMap.compMultilinearMap_apply, htr]
  refine (A.1.contraction_tprod B).trans ?_
  refine congrArg (PiTensorProduct.tprod ℂ) <| funext fun I ↦ Eq.symm ?_
  exact A.1.isTiling_factorArcs.orderedProd_of_subset
    (M := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (𝓢 := 𝔄.biUnion fun A ↦ A.factorArcs)
    (fun _ hj ↦ mem_biUnion.2 ⟨A.1, A.2, hj⟩) h.isTiling.isDisjointArcs B I.2

/-- Contracting and then reading the word agrees with reading the factors directly
([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.contractionWord_eq (h : IsCompatibleFamily 𝔄) :
    h.contractionWord u = (h.isArcFamily_factors.word (fun _ ↦ ntrL) u).toMultilinearMap := by
  refine PiTensorProduct.multilinearMap_ext fun m ↦ ?_
  obtain ⟨B, hm, hB⟩ := h.isArcFamily_factors.exists_intervalOperators
    (M := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) m
    fun J ↦ ((elems (γ J.1) J.2).map (u J.1)).prod
  have he := h.isArcFamily.word_orderedProd h.isArcFamily_factors h.isTiling
    intervals_subset_tiles (fun _ ↦ ntrL) (fun _ ↦ ntr_mul_comm) u B (fun J _ ↦ hB J)
  have hinput (i : insertionFactors 𝔄) :
      m i = (fun I : factorIntervals (t := t) (hk := hk) i.1 ↦ B I.1) :=
    funext fun I ↦ (hm i I).symm
  simp only [hinput]
  refine Eq.trans ?_ he
  exact congrArg (h.isArcFamily.word (fun _ ↦ ntrL) u) (funext fun A ↦
    h.contractionMap_tprod u A B hB)

/-- The word of the insertions of compatible groups is the numerical factor of their
union times the word of their untouched members and marked polymers
([WL] `prop:regrouping`, `eq:regrouped`). -/
theorem IsCompatibleFamily.word_insertion (h𝔄 : IsCompatibleFamily 𝔄)
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h𝔄.isArcFamily.word (fun _ ↦ ntrL) u (fun A ↦ A.1.insertion φ φ₀ u y h) =
      termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
          (𝔄.biUnion StepGroup.constituents) *
        h𝔄.isArcFamily_factors.word (fun _ ↦ ntrL) u (fun i ↦ familyFactorTensor y h i.1) := by
  rw [h𝔄.termFactor_biUnion φ φ₀]
  have he := MultilinearMap.congr_fun (h𝔄.contractionWord_eq u)
    (fun i ↦ familyFactorTensor y h i.1)
  refine Eq.trans ?_ (congrArg (_ * ·) he)
  exact (h𝔄.isArcFamily.word (fun _ ↦ ntrL) u).map_smul_univ
    (fun A ↦ termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
      A.1.constituents)
    (fun A ↦ A.1.contraction (transportTensor ℂ u A.1.transportArcs)
      (⨂ₜ[ℂ] W : A.1.untouchedMembers, y W)
      (⨂ₜ[ℂ] M : A.1.constituents.toRight, h M))

end CoreLean.WilsonLoop.StepGroup

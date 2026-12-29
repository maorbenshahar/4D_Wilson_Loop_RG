module

public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.PieceExpansion
public import CoreLean.WilsonLoop.Core.LeftBehindAssembly

/-!
# The index domains of the pieces which do not vanish

A piece of a term is a coefficient of three expansions (`Core/PieceChain.lean`).  This file shows
that the index domain `Y_ι` of a piece which does not vanish is connected after bridging small gaps,
and shares a cube with the enlarged components `𝒵^∼` as soon as one of its sets of outer cubes is
not empty (Core `lem:term-pieces`(ii), (iv), `def:left-behind`, `prop:r-local-terms`(i)).

## Main definitions

* `Cubes.ReadsActiveComponents`: the locality of the function of the parameters which a piece
  expands (Core `lem:term-pieces`(ii)), with its holomorphy: at each stage it reads the parameters
  of the components which meet a set `J` of inner cubes and the preceding domain only.
* `Label.IsLocalPiece`, `Label.IsLocalBodyPiece`: this locality for a piece of a term and for one of
  a function on a body.
* `Label.LeftBehindValues.HasLocalPieces`: the conditions on the terms of the two actions under
  which their index domains are those of the Core.

## Main statements

* `Cubes.ReadsActiveComponents.exists_of_ne_zero`: **a piece vanishes unless each outer group joins
  some `J_X` through active cubes and the resulting component meets the preceding domain** (Core
  `lem:term-pieces`(ii)).
* `Label.LeftBehindValues.HasLocalPieces.connected_and_meetsEnlargement`: **if a term `𝖥(Y)` which
  the components leave behind does not vanish, then `Y` is connected after bridging small gaps and
  has a cube in common with `𝒵^∼`** (Core `def:left-behind`, `prop:r-local-terms`(i)).
* `Label.AreSmallOld.connected_pieceIndex`, `Label.AreSmallOld.connected_bodyPieceIndex`: the index
  domain of a piece which does not vanish is connected after bridging small gaps (Core
  `lem:term-pieces`(iv)), for the pieces of a term and those of a function on a body.
* `Label.AreSmallOld.meetsEnlargement_pieceIndex`: it has a cube in common with `𝒵^∼`, the
  enlargement by one layer of cubes of `𝗋_n`, if some `σ_i` is not empty;
  `Label.MeetsComponent.exists_subset_pieceIndex`: the one of the piece without outer cubes
  contains a component if its domains meet one.

## Implementation notes

* **The preceding domain** is taken with one layer of cubes, as in `Core/PieceDomains.lean`: the
  third configuration is read on `D_*^⊛ ⊆ D_*^∼`.
* **The set `J`** may be any set of inner cubes, one for each stage: the centres of the first two
  fields and that of the third are different sets.

## References

* Core `def:term-pieces`, `lem:term-pieces`(ii), (iv), `def:wilson-part`, `def:left-behind`,
  `prop:r-local-terms`(i).
-/

@[expose] public section

open Finset Function Metric CoreLean.ParamExp

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Groups of cubes -/

namespace Cubes

variable {m : ℕ} [NeZero m] {A S T N : Finset (Fin 4 → ZMod m)} {c d : Fin 4 → ZMod m}

/-- **A group of cubes which is joined to a set through its cubes touches the set**: a chain of
cubes of `S ∪ N` from a cube of `S` to a cube of `N` has a cube of `S` in `N^∼`. -/
theorem exists_mem_enlarge_of_reachableIn (h : (wallGraph (ZMod m)).ReachableIn ↑(S ∪ N) c d)
    (hc : c ∈ S) (hd : d ∈ N) : ∃ a ∈ S, a ∈ enlarge N := by
  by_contra! hS
  refine hS d (h.mem_of_closed (t := (S : Set (Fin 4 → ZMod m))) hc fun u hu v hv huv ↦ ?_)
    (subset_enlarge _ hd)
  obtain hv | hv := mem_union.1 (mem_coe.1 hv)
  · exact hv
  · exact absurd (mem_enlarge.2 ⟨v, hv, touch_of_adj huv.symm⟩) (hS u hu)

/-- **A chain may be stopped before it enters a set `T`**: a cube of `S` which is joined to a cube
of `A` through cubes of `S ∪ T` is joined to `A` or to `T^∼` through cubes of `S`. -/
theorem exists_reachableIn_of_union (h : (wallGraph (ZMod m)).ReachableIn ↑(S ∪ T) c d)
    (hc : c ∈ S) (hd : d ∈ A) :
    ∃ a ∈ A ∪ enlarge T, (wallGraph (ZMod m)).ReachableIn ↑S c a := by
  by_contra! hS
  refine hS d (mem_union_left _ hd) (h.mem_of_closed
    (t := {v | (wallGraph (ZMod m)).ReachableIn ↑S c v}) (SimpleGraph.ReachableIn.refl c)
    fun u hu v hv huv ↦ ?_)
  obtain hv | hv := mem_union.1 (mem_coe.1 hv)
  · exact SimpleGraph.ReachableIn.trans hu (huv.reachableIn (hu.mem hc) hv)
  · exact absurd hu (hS u (mem_union_right _ (mem_enlarge.2 ⟨v, hv, touch_of_adj huv.symm⟩)))

variable {J A' σ : Fin 3 → Finset (Fin 4 → ZMod m)} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {f : (Fin 3 → (Fin 4 → ZMod m) → ℂ) → E}

/-! ### The locality of the function of the parameters -/

/-- **The function of the parameters which a piece expands reads active components only** (Core
`lem:term-pieces`(ii), (iii)): it is holomorphic on the polydiscs of the radius `r`, and of the
parameters of the stage `j`, which vanish outside the outer cubes `σ j` and inner cubes, it reads
those of the wall-connected components of their support, with the cubes of `J j`, which meet both
`J j` and the set `A j` on which the configuration is read. -/
structure ReadsActiveComponents (N : Finset (Fin 4 → ZMod m))
    (J A σ : Fin 3 → Finset (Fin 4 → ZMod m)) (r : ℝ)
    (f : (Fin 3 → (Fin 4 → ZMod m) → ℂ) → E) : Prop where
  /-- The function is holomorphic in the parameters. -/
  analyticOnNhd : AnalyticOnNhd ℂ f (ball 0 r)
  /-- At each stage it reads the active components only. -/
  dependsOnReached : ∀ j, ∀ s ∈ admissibleParams N σ r, DependsOnReached
    (fun S ↦ (wallGraph (ZMod m)).touchingPart (S ∪ J j) (A j) ∩
      (wallGraph (ZMod m)).touchingPart (S ∪ J j) (J j)) (σ j ∪ N) r fun t ↦ f (update s j t)

/-- **A piece vanishes unless each outer group joins some `J_X` through active cubes and the
resulting component meets the preceding domain** (Core `lem:term-pieces`(ii)). -/
theorem ReadsActiveComponents.exists_of_ne_zero [CompleteSpace E]
    (hf : ReadsActiveComponents N J A' σ r f)
    (hr : 1 < r) (h : stagesCoeff N σ f ≠ 0) (j : Fin 3) : ∃ T ⊆ N, ∀ c ∈ σ j,
      (∃ d ∈ A' j, (wallGraph (ZMod m)).ReachableIn ↑(σ j ∪ (T ∪ J j)) c d) ∧
        ∃ d ∈ J j, (wallGraph (ZMod m)).ReachableIn ↑(σ j ∪ (T ∪ J j)) c d := by
  obtain ⟨T, hT, hσ⟩ := exists_subset_of_stagesCoeff_ne_zero hr hf.analyticOnNhd j
    (hf.dependsOnReached j) h
  have key {B : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m}
      (hc : c ∈ (wallGraph (ZMod m)).touchingPart (σ j ∪ T ∪ J j) B) :
      ∃ d ∈ B, (wallGraph (ZMod m)).ReachableIn ↑(σ j ∪ (T ∪ J j)) c d := by
    obtain ⟨d, hd, hdB⟩ := not_disjoint_iff.1 (SimpleGraph.mem_touchingPart.1 hc).2
    rw [← union_assoc]
    exact ⟨d, hdB, (SimpleGraph.mem_part_componentsIn.1 hd).2.2⟩
  exact ⟨T, hT, fun c hc ↦
    ⟨key (mem_inter.1 (hσ hc)).1, key (mem_inter.1 (hσ hc)).2⟩⟩

/-- **The outer cubes of a piece which does not vanish reach the enlarged components** (Core
`lem:term-pieces`(ii), "each cluster has a wall on a set `J_X`"): a nonempty set `σ_j` has a cube
in the enlargement of the inner cubes. -/
theorem ReadsActiveComponents.exists_mem_enlarge [CompleteSpace E]
    (hf : ReadsActiveComponents N J A' σ r f)
    (hr : 1 < r) (hJ : ∀ j, J j ⊆ N) (h : stagesCoeff N σ f ≠ 0) {j : Fin 3}
    (hσ : (σ j).Nonempty) : ∃ c ∈ σ j, c ∈ enlarge N := by
  obtain ⟨T, hT, hr⟩ := hf.exists_of_ne_zero hr h j
  obtain ⟨c, hc⟩ := hσ
  obtain ⟨d, hd, hcd⟩ := (hr c hc).2
  exact exists_mem_enlarge_of_reachableIn (hcd.mono le_rfl
    (coe_subset.2 (union_subset_union_right (union_subset hT (hJ j))))) hc (hJ j hd)

end Cubes

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {D X : Finset (C.pi n ℓ.ord_le).Idx}
  {σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} {k : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

/-! ### The pieces of a term -/

theorem outerCubes_apply {α : Type*} (σ : Fin 3 → Finset α) (j : Fin 3) :
    outerCubes σ j = σ j := by simp [outerCubes]

/-- **A small and old component is connected through walls** (Core `def:treated-components`(ii)):
the components of `Z_n` are joined by touching cubes, and a small and old one is a box. -/
theorem IsSmallOld.isConn (hX : ℓ.IsSmallOld P X) : Cubes.IsConn X := by
  have h := hX.isBox_inter n hX.oldOrder_lt.le le_rfl
  rw [inter_eq_right.2 hX.unionSites_subset_Z] at h
  obtain ⟨c, l, rfl⟩ := CubeGrid.isBox_of_isBox_unionSites h
  exact Cubes.isConn_box (nonempty_of_mem_largeComponents hX.mem_largeComponents)

/-- The components of `𝒳` are separated by more than the cubes which the expansions add. -/
theorem AreSmallOld.pairwise_disjoint_enlarge (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 4 < C.R n) :
    Pairwise fun X X' : 𝒳 ↦ Disjoint (Cubes.enlarge (Cubes.enlargeIter 3 X.1))
      (Cubes.enlargeIter 3 X'.1) := by
  intro X X' hne
  have h := h𝒳.disjoint_bodyCubes_enlargeIter X.2 X'.2 (fun h ↦ hne (Subtype.ext h.symm))
    (zero_le_three (α := ℕ)) le_rfl
  refine disjoint_of_subset_left (fun c hc ↦ ?_) h
  rw [← Cubes.enlargeIter_succ] at hc
  exact CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨_,
    (h𝒳 _ X.2).centre_mem_componentNbhd (l := 2) (by omega) hc, CubeGrid.cubeOf_centre _⟩

variable (ℓ 𝒳 D σ) in
/-- The sets on which the configurations of a piece are read: the preceding domains, each with one
layer of cubes. -/
def precedingDomains (j : Fin 3) : Finset (C.pi n ℓ.ord_le).Idx :=
  Cubes.enlarge (Cubes.pieceDomain (fun X : 𝒳 ↦ X.1) D (outerCubes σ) j)

variable (ℓ 𝒳 D σ) in
/-- **The piece `T_{D;σ}` is local** (Core `lem:term-pieces`(ii), (iii)): the function of the
parameters which it expands is holomorphic on polydiscs of a radius `r > 1`, and at each stage it
reads the components of the parameter cubes which join the preceding domain to a fixed set of inner
cubes. -/
def IsLocalPiece (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) : Prop :=
  ∃ r > 1, ∃ J : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx,
    (∀ j, J j ⊆ univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) ∧
      Cubes.ReadsActiveComponents (univ.biUnion fun X : 𝒳 ↦ Cubes.enlargeIter 3 X.1) J
        (ℓ.precedingDomains 𝒳 D σ) σ r
        fun t ↦ Φ (ℓ.pieceRegions 𝒳 D σ) ((ℓ.pieceRegions 𝒳 D σ).parameters t)

variable (ℓ 𝒳 X σ) in
/-- **The piece `T_{X;σ}` of a function on the body of `X` is local** (Core `def:wilson-part`, the
last paragraph, `lem:term-pieces`(ii), (iii)): as `Label.IsLocalPiece`, with the reading set `𝖻_X`
and the inner cubes of the expansion of a body. -/
def IsLocalBodyPiece (Φ : ℓ.ChainRegions → ℓ.ChainParameters → E) : Prop :=
  ∃ r > 1, ∃ J : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx,
    (∀ j, J j ⊆ univ.biUnion (ℓ.bodyInner 𝒳 X)) ∧
      Cubes.ReadsActiveComponents (univ.biUnion (ℓ.bodyInner 𝒳 X)) J
        (ℓ.precedingDomains 𝒳 (ℓ.bodyCubes X 0) σ) σ r
        fun t ↦ Φ (ℓ.bodyPieceRegions 𝒳 X σ) ((ℓ.bodyPieceRegions 𝒳 X σ).parameters t)

variable (ℓ 𝒳) in
/-- **A set of cubes of `π_n` has a cube in common with `𝒵^∼`** (Core `def:left-behind`), the
enlargement of the components by one layer of cubes of `𝗋_n`. -/
def MeetsEnlargement (Y : Finset (C.pi n ℓ.ord_le).Idx) : Prop :=
  ∃ c ∈ Y, ∃ X ∈ 𝒳, (C.pi n ℓ.ord_le).centre c ∈ ℓ.componentNbhd X 1

theorem MeetsEnlargement.mono {Y Y' : Finset (C.pi n ℓ.ord_le).Idx}
    (h : ℓ.MeetsEnlargement 𝒳 Y) (hY : Y ⊆ Y') : ℓ.MeetsEnlargement 𝒳 Y' :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hY hc, h⟩

/-- A set which contains a component meets `𝒵^∼`. -/
theorem AreSmallOld.meetsEnlargement_of_subset (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : X ⊆ Y) : ℓ.MeetsEnlargement 𝒳 Y := by
  obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents (h𝒳 X hX).mem_largeComponents
  refine ⟨c, hY hc, X, hX, unionSites_subset_componentNbhd ℓ X ?_⟩
  rwa [CubeGrid.mem_unionSites, CubeGrid.cubeOf_centre]

/-- **The index domain of a piece which does not vanish is connected after bridging small gaps**
(Core `lem:term-pieces`(iv)): any two of its cubes are joined by a chain of its cubes with at most
two layers of cubes between consecutive ones. -/
theorem AreSmallOld.connected_pieceIndex (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 4 < C.R n)
    (hD : Cubes.IsConn D) {Φ : ℓ.ChainRegions → ℓ.ChainParameters → E}
    (hf : ℓ.IsLocalPiece 𝒳 D σ Φ) (h : ℓ.pieceOf 𝒳 D σ Φ ≠ 0) :
    ((Cubes.nearGraph _ 3).induce (ℓ.pieceIndex 𝒳 D σ : Set (C.pi n ℓ.ord_le).Idx)).Connected := by
  obtain ⟨r, hr, J, hJ, hf⟩ := hf
  refine Cubes.connected_nearGraph_indexDomain (r := 3) (h𝒳.pairwise_disjoint_enlarge hR) hD
    (fun X ↦ (h𝒳 _ X.2).isConn) fun i hi ↦ ?_
  obtain ⟨T, hT, hσ⟩ := hf.exists_of_ne_zero hr h ⟨i, hi⟩
  rw [show outerCubes σ i = σ ⟨i, hi⟩ from outerCubes_apply σ ⟨i, hi⟩]
  exact ⟨T ∪ J ⟨i, hi⟩, union_subset hT (hJ _), fun c hc ↦ (hσ c hc).1⟩

/-- The index domain of the piece without outer cubes is connected after bridging small gaps. -/
theorem AreSmallOld.connected_pieceIndex_empty (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 4 < C.R n)
    (hD : Cubes.IsConn D) : ((Cubes.nearGraph _ 3).induce
      (ℓ.pieceIndex 𝒳 D (fun _ ↦ ∅) : Set (C.pi n ℓ.ord_le).Idx)).Connected := by
  refine Cubes.connected_nearGraph_indexDomain (r := 3) (h𝒳.pairwise_disjoint_enlarge hR) hD
    (fun X ↦ (h𝒳 _ X.2).isConn) fun i _ ↦ ?_
  exact ⟨∅, empty_subset _, fun c hc ↦ by simp at hc⟩

/-- **The index domain of a piece with outer cubes which does not vanish has a cube in common with
`𝒵^∼`** (Core `def:left-behind`, `prop:r-local-terms`(i)), the enlargement of the components by one
layer of cubes of `𝗋_n`. -/
theorem AreSmallOld.meetsEnlargement_pieceIndex (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 4 < C.R n)
    {Φ : ℓ.ChainRegions → ℓ.ChainParameters → E} (hf : ℓ.IsLocalPiece 𝒳 D σ Φ)
    (h : ℓ.pieceOf 𝒳 D σ Φ ≠ 0) (hσ : σ ≠ fun _ ↦ ∅) :
    ℓ.MeetsEnlargement 𝒳 (ℓ.pieceIndex 𝒳 D σ) := by
  obtain ⟨r, hr, J, hJ, hf⟩ := hf
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hσ
  obtain ⟨c, hc, hcN⟩ := hf.exists_mem_enlarge hr hJ h (nonempty_iff_ne_empty.2 hj)
  refine ⟨c, Cubes.subset_indexDomain_of_lt j.2 (outerCubes_apply σ j ▸ hc), ?_⟩
  obtain ⟨d, hd, hdc⟩ := Cubes.mem_enlarge.1 hcN
  obtain ⟨X, -, hdX⟩ := mem_biUnion.1 hd
  refine ⟨X.1, X.2, (h𝒳 _ X.2).centre_mem_componentNbhd (k := 4) (by omega) ?_⟩
  rw [Cubes.enlargeIter_succ]
  exact Cubes.mem_enlarge.2 ⟨d, hdX, hdc⟩

/-- **The index domain of the piece without outer cubes has a cube in common with `𝒵`**, if its
domains meet a component (Core `def:left-behind`(K1)). -/
theorem MeetsComponent.exists_subset_pieceIndex (h : ℓ.MeetsComponent 𝒳 D) :
    ∃ X ∈ 𝒳, X ⊆ ℓ.pieceIndex 𝒳 D fun _ ↦ ∅ := by
  obtain ⟨X, hX, h⟩ := h
  rw [pieceRegions_pair] at h
  exact ⟨X, hX, (Cubes.subset_enlargeIter 3 X).trans
    (Cubes.enlargeIter_three_subset_indexDomain (X := fun X : 𝒳 ↦ X.1) (k := ⟨X, hX⟩) h)⟩

/-! ### The pieces of a function on a body -/

/-- The body of a component is connected. -/
theorem IsSmallOld.isConn_bodyCubes (hX : ℓ.IsSmallOld P X) : Cubes.IsConn (ℓ.bodyCubes X k) := by
  refine Cubes.IsConn.enlargeIter ?_ k
  have hg := C.pi_side_dvd_r ℓ.ord_le
  rw [componentNbhd, ← hX.unionSites_cover, CubeGrid.enlargeSites_unionSites,
    ← CubeGrid.unionSites_refine hg, CubeGrid.meeting_unionSites]
  exact CubeGrid.IsConn.refine hg ((CubeGrid.IsConn.cover hg hX.isConn).enlargeIter 2)

/-- The body of `X` admits no other component. -/
theorem AreSmallOld.pieceBase_bodyCubes (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hR : 2 ≤ C.R n) :
    Cubes.pieceBase (fun Y : 𝒳 ↦ Y.1) (ℓ.bodyCubes X 0) = ℓ.bodyCubes X 0 := by
  refine union_eq_left.2 fun c hc ↦ ?_
  obtain ⟨Y, hne, hcY⟩ := Cubes.mem_meetingUnion.1 hc
  by_cases h : Y.1 = X
  · exact enlargeIter_three_subset_bodyCubes (h𝒳 X hX) hR (Cubes.subset_enlargeIter 3 _ (h ▸ hcY))
  · rw [← bodyCubes_succ] at hne
    exact absurd (h𝒳.disjoint_bodyCubes_enlargeIter hX Y.2 h (k := 1) (l := 0) (by norm_num)
      (by norm_num)).symm (not_disjoint_iff_nonempty_inter.2 hne)

/-- **The last domain of a piece on a body** is that of a piece of a term with the reading set
`𝖻_X`. -/
theorem AreSmallOld.bodyPieceRegions_pair (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hR : 2 ≤ C.R n) : (ℓ.bodyPieceRegions 𝒳 X σ).pair =
      Cubes.pieceDomain (fun Y : 𝒳 ↦ Y.1) (ℓ.bodyCubes X 0) (outerCubes σ) 3 := by
  rw [Cubes.pieceDomain_eq_expansionDomain, h𝒳.pieceBase_bodyCubes hX hR]
  exact h𝒳.expansionDomain_bodyInner hR _ 3

/-- **The index domain of a piece on a body** is that of a piece of a term with the reading set
`𝖻_X`. -/
theorem AreSmallOld.bodyPieceIndex_eq (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hR : 2 ≤ C.R n) :
    ℓ.bodyPieceIndex 𝒳 X σ = ℓ.pieceIndex 𝒳 (ℓ.bodyCubes X 0) σ := by
  ext c
  rw [bodyPieceIndex, h𝒳.bodyPieceRegions_pair hX hR, pieceIndex, Cubes.mem_indexDomain, mem_union,
    mem_union, or_assoc, Cubes.mem_meetingUnion]
  have hσ : c ∈ univ.biUnion σ ↔ ∃ i < 3, c ∈ outerCubes σ i := by
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.2, outerCubes_apply σ j ▸ hj⟩,
      fun ⟨i, hi, hc⟩ ↦ ⟨⟨i, hi⟩, outerCubes_apply σ ⟨i, hi⟩ ▸ hc⟩⟩
  rw [hσ]
  by_cases hc : c ∈ ℓ.bodyCubes X 0
  · simp [hc]
  refine or_congr_right (or_congr_right (exists_congr fun Y ↦ and_congr_right fun _ ↦ ?_))
  by_cases h : Y.1 = X
  · rw [bodyInner, ite_eq_left h]
    exact iff_of_false hc fun h' ↦
      hc (enlargeIter_three_subset_bodyCubes (h𝒳 X hX) hR (h ▸ h'))
  · rw [bodyInner_of_ne h]

/-- **The index domain of a piece on a body which does not vanish is connected after bridging small
gaps** (Core `lem:term-pieces`(iv), `lem:wilson-part`). -/
theorem AreSmallOld.connected_bodyPieceIndex (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hR : 4 < C.R n) {Φ : ℓ.ChainRegions → ℓ.ChainParameters → E}
    (hf : ℓ.IsLocalBodyPiece 𝒳 X σ Φ)
    (h : ℓ.bodyPieceOf 𝒳 X σ Φ ≠ 0) :
    ((Cubes.nearGraph _ 3).induce
      (ℓ.bodyPieceIndex 𝒳 X σ : Set (C.pi n ℓ.ord_le).Idx)).Connected := by
  obtain ⟨r, hr, J, hJ, hf⟩ := hf
  rw [h𝒳.bodyPieceIndex_eq hX (by omega)]
  refine Cubes.connected_nearGraph_indexDomain (r := 3) (h𝒳.pairwise_disjoint_enlarge hR)
    (h𝒳 X hX).isConn_bodyCubes
    (fun X ↦ (h𝒳 _ X.2).isConn) fun i hi ↦ ?_
  obtain ⟨T, hT, hσ⟩ := hf.exists_of_ne_zero hr h ⟨i, hi⟩
  rw [show outerCubes σ i = σ ⟨i, hi⟩ from outerCubes_apply σ ⟨i, hi⟩]
  -- the inner cubes in the body belong to every domain, so that a chain may stop before them
  refine ⟨(T ∪ J ⟨i, hi⟩) ∩ Cubes.innerCubes fun Y : 𝒳 ↦ Y.1, inter_subset_right, fun c hc ↦ ?_⟩
  obtain ⟨d, hd, hcd⟩ := (hσ c hc).1
  have hsub : σ ⟨i, hi⟩ ∪ (T ∪ J ⟨i, hi⟩) ⊆ (σ ⟨i, hi⟩ ∪ (T ∪ J ⟨i, hi⟩) ∩
      Cubes.innerCubes fun Y : 𝒳 ↦ Y.1) ∪ ℓ.bodyCubes X 0 := by
    refine union_subset (subset_union_left.trans subset_union_left) fun v hv ↦ ?_
    obtain ⟨Y, -, hvY⟩ := mem_biUnion.1 (union_subset hT (hJ _) hv)
    by_cases h : Y.1 = X
    · rw [bodyInner, ite_eq_left h] at hvY
      exact mem_union_right _ hvY
    · rw [bodyInner_of_ne h] at hvY
      exact mem_union_left _ (mem_union_right _
        (mem_inter.2 ⟨hv, Cubes.mem_innerCubes.2 ⟨Y, hvY⟩⟩))
  obtain ⟨a, ha, hca⟩ := Cubes.exists_reachableIn_of_union
    (hcd.mono le_rfl (coe_subset.2 hsub)) (mem_union_left _ hc) hd
  refine ⟨a, (mem_union.1 ha).elim id fun ha ↦ Cubes.enlarge_mono ?_ ha, hca⟩
  exact Cubes.subset_pieceBase.trans (Cubes.pieceDomain_mono (Nat.zero_le i))

/-! ### The terms which the components leave behind -/

namespace LeftBehindValues

variable {ι : Type*} {𝔳 : ℓ.LeftBehindValues ι} {Y : Finset (C.pi n ℓ.ord_le).Idx}

variable (𝔳 𝒳) in
/-- **The terms have connected sets and local pieces** (Core `def:left-behind`,
`lem:term-pieces`(ii)): the reading sets of the old terms and the sets in `π_n` of the new ones are
connected, the terms which belong to one of the two actions only are near the components, and all
the pieces which are left behind are local. -/
structure HasLocalPieces : Prop where
  /-- The reading set of an old term in no body is connected. -/
  isConn_reading : ∀ i, i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly → 𝔳.bodiesOf 𝒳 i = ∅ → Cubes.IsConn (𝔳.reading i)
  /-- A term of the old action only is near a component. -/
  meets_of_mem_oldOnly : ∀ i ∈ 𝔳.oldOnly, 𝔳.bodiesOf 𝒳 i = ∅ →
    ℓ.MeetsEnlargement 𝒳 (ℓ.pieceIndex 𝒳 (𝔳.reading i) fun _ ↦ ∅)
  /-- The set in `π_n` of a term of the new action only is connected. -/
  isConn_newDomain : ∀ i ∈ 𝔳.newOnly, Cubes.IsConn (𝔳.newDomain i)
  /-- A term of the new action only is near a component. -/
  meets_of_mem_newOnly : ∀ i ∈ 𝔳.newOnly, ℓ.MeetsEnlargement 𝒳 (𝔳.newDomain i)
  /-- The pieces of the old terms are local. -/
  atChain : ∀ i, i ∈ 𝔳.both ∨ i ∈ 𝔳.oldOnly → 𝔳.bodiesOf 𝒳 i = ∅ → ∀ σ ∈ ℓ.pieceTriples 𝒳,
    ℓ.IsLocalPiece 𝒳 (𝔳.reading i) σ (𝔳.atChain i)
  /-- The pieces of the functions `T_X` are local. -/
  bodyFunction : ∀ X ∈ 𝒳, ∀ σ ∈ ℓ.bodyPieceTriples 𝒳 X,
    ℓ.IsLocalBodyPiece 𝒳 X σ (𝔳.bodyFunction X)
  /-- The pieces of the functions `T_Δ` are local. -/
  cubeAction : ∀ Δ ∈ 𝔳.outer, ∀ σ ∈ ℓ.pieceTriples 𝒳,
    ℓ.IsLocalPiece 𝒳 (Cubes.enlarge {Δ}) σ (𝔳.cubeAction Δ)

/-- **The index domains of the terms which the components leave behind** (Core `def:left-behind`,
`prop:r-local-terms`(i)): if `𝖥(Y)` does not vanish, then `Y` is connected after bridging small gaps
and has a cube in common with `𝒵^∼`. -/
theorem HasLocalPieces.connected_and_meetsEnlargement (h : 𝔳.HasLocalPieces 𝒳)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hR : 4 < C.R n) (hY : 𝔳.term 𝒳 Y ≠ 0) :
    ((Cubes.nearGraph _ 3).induce (Y : Set (C.pi n ℓ.ord_le).Idx)).Connected ∧
      ℓ.MeetsEnlargement 𝒳 Y := by
  classical
  by_contra hP
  have hconn {Z : Finset (C.pi n ℓ.ord_le).Idx} (hZ : Cubes.IsConn Z) :
      ((Cubes.nearGraph _ 3).induce (Z : Set (C.pi n ℓ.ord_le).Idx)).Connected :=
    hZ.mono (SimpleGraph.comap_monotone _ (Cubes.wallGraph_le_nearGraph (by norm_num)))
  -- `Y` is no body
  have hsub {X} (hX : X ∈ 𝒳) : X ⊆ ℓ.bodyCubes X 0 :=
    (Cubes.subset_enlargeIter 3 X).trans (enlargeIter_three_subset_bodyCubes (h𝒳 X hX) (by omega))
  have hbody : ∀ X ∈ 𝒳, ℓ.bodyCubes X 0 ≠ Y := by
    rintro X hX rfl
    exact hP ⟨hconn (h𝒳 X hX).isConn_bodyCubes, h𝒳.meetsEnlargement_of_subset hX (hsub hX)⟩
  have hbodies (i : ι) : (𝔳.bodiesOf 𝒳 i).filter (fun X ↦ ℓ.bodyCubes X 0 = Y) = ∅ :=
    filter_eq_empty_iff.2 fun X hX ↦ hbody X (mem_filter.1 hX).1
  have hbodies' : 𝒳.filter (fun X ↦ ℓ.bodyCubes X 0 = Y) = ∅ := filter_eq_empty_iff.2 hbody
  -- the pieces with the index domain `Y` vanish
  have hpiece {D : Finset (C.pi n ℓ.ord_le).Idx} (hD : Cubes.IsConn D)
      {σ : Fin 3 → Finset (C.pi n ℓ.ord_le).Idx} {Φ : ℓ.ChainRegions → ℓ.ChainParameters → ℂ}
      (hf : ℓ.IsLocalPiece 𝒳 D σ Φ) (hσY : ℓ.pieceIndex 𝒳 D σ = Y)
      (hσ : (σ = fun _ ↦ ∅) → ℓ.MeetsEnlargement 𝒳 (ℓ.pieceIndex 𝒳 D fun _ ↦ ∅)) :
      ℓ.pieceOf 𝒳 D σ Φ = 0 := by
    by_contra h0
    subst hσY
    refine hP ⟨h𝒳.connected_pieceIndex hR hD hf h0, ?_⟩
    by_cases hσ0 : σ = fun _ ↦ ∅
    · subst hσ0
      exact hσ rfl
    · exact h𝒳.meetsEnlargement_pieceIndex hR hf h0 hσ0
  have hmeets {D : Finset (C.pi n ℓ.ord_le).Idx} (hD : ℓ.MeetsComponent 𝒳 D) :
      ℓ.MeetsEnlargement 𝒳 (ℓ.pieceIndex 𝒳 D fun _ ↦ ∅) :=
    let ⟨_, hX, hXD⟩ := hD.exists_subset_pieceIndex
    h𝒳.meetsEnlargement_of_subset hX hXD
  have hcommon : 𝔳.common 𝒳 Y = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    split_ifs with hb hm
    · have := h𝒳.connected_pieceIndex_empty hR (h.isConn_reading i (.inl hi) hb)
      exact absurd (hm.2 ▸ ⟨this, hmeets hm.1⟩) hP
    · rw [sub_zero]
      refine sum_eq_zero fun σ hσ ↦ ?_
      obtain ⟨hσ, hσY, hσ0⟩ := mem_filter.1 hσ
      exact hpiece (h.isConn_reading i (.inl hi) hb) (h.atChain i (.inl hi) hb σ hσ) hσY
        fun h0 ↦ hmeets (hσ0 h0)
    · rw [hbodies, sum_empty]
  have hold : 𝔳.old 𝒳 Y = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    split_ifs with hb
    · refine sum_eq_zero fun σ hσ ↦ ?_
      obtain ⟨hσ, hσY⟩ := mem_filter.1 hσ
      exact hpiece (h.isConn_reading i (.inr hi) hb) (h.atChain i (.inr hi) hb σ hσ) hσY
        fun _ ↦ h.meets_of_mem_oldOnly i hi hb
    · rw [hbodies, sum_empty]
  have hnew : 𝔳.new 𝒳 Y = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi', hiY⟩ := mem_filter.1 hi
    subst hiY
    refine absurd ⟨hconn ((h.isConn_newDomain i hi').union_biUnion (fun X _ ↦
      (h𝒳 _ X.2).isConn) fun X hX ↦ ?_),
      (h.meets_of_mem_newOnly i hi').mono subset_union_left⟩ hP
    rw [inter_comm]
    exact (mem_filter.1 hX).2
  have hwilson : 𝔳.wilsonTerm 𝒳 Y = 0 := by
    rw [wilsonTerm, hbodies', sum_empty, zero_add]
    have hX : ∑ X ∈ 𝒳, ∑ σ ∈ (ℓ.bodyPieceTriples 𝒳 X).filter (fun σ ↦
        ℓ.bodyPieceIndex 𝒳 X σ = Y ∧ σ ≠ fun _ ↦ ∅),
        ℓ.bodyPieceOf 𝒳 X σ (𝔳.bodyFunction X) = 0 := by
      refine sum_eq_zero fun X hX ↦ sum_eq_zero fun σ hσ ↦ ?_
      obtain ⟨hσ, hσY, -⟩ := mem_filter.1 hσ
      by_contra h0
      have := h𝒳.connected_bodyPieceIndex hX hR (h.bodyFunction X hX σ hσ) h0
      refine hP (hσY ▸ ⟨this, h𝒳.meetsEnlargement_of_subset hX ((hsub hX).trans ?_)⟩)
      exact subset_union_left.trans subset_union_left
    have hΔ : ∑ Δ ∈ 𝔳.outer, ∑ σ ∈ (ℓ.pieceTriples 𝒳).filter (fun σ ↦
        ℓ.pieceIndex 𝒳 (Cubes.enlarge {Δ}) σ = Y ∧ σ ≠ fun _ ↦ ∅),
        ℓ.pieceOf 𝒳 (Cubes.enlarge {Δ}) σ (𝔳.cubeAction Δ) = 0 := by
      refine sum_eq_zero fun Δ hΔ ↦ sum_eq_zero fun σ hσ ↦ ?_
      obtain ⟨hσ, hσY, hσ0⟩ := mem_filter.1 hσ
      exact hpiece ((Cubes.isConn_singleton Δ).enlarge) (h.cubeAction Δ hΔ σ hσ) hσY
        fun h0 ↦ absurd h0 hσ0
    exact (congrArg₂ (· + ·) hX hΔ).trans (add_zero 0)
  refine hY ?_
  rw [term, hcommon, hold, hnew, hwilson, hbodies', sum_empty]
  simp only [add_zero]

end LeftBehindValues

end Label

end CoreLean.WilsonLoop

end

module

public import CoreLean.WilsonLoop.Core.ChainSecondEntry
public import CoreLean.WilsonLoop.Core.FieldReachedComponents
public import CoreLean.WilsonLoop.Core.ParameterFamilySourceEntry

/-!
# The fields of a chain on the components which are reached, for two descriptions of a pair

In the proof of `lem:term-pieces`(i) of the Core a field is formed on a domain, and once more on a
larger one, with another centre, other parameters and another frame of the pair.  The two fields
agree on the components of the cubes of the parameters which are reached from the domain on which
they are read, if these lie in the smaller domain and the pairs agree there.  The comparison is
needed at real parameters, at which the transformations between the two frames have values in `G`.

`DomainSeq.paramCubeField_apply_eq_of_reached` compares frames whose divergence forms are transforms
of each other.  The frames of `(c, J(c))` on two domains are not of this kind, since the cut-offs in
their forms belong to the domains.  Here the frames are only frames of one pair
(`ParameterFamilies.SamePairOn`).

## Main statements

* `DomainSeq.paramCubeSourceField_eq_of_samePairOn`: the function with a source reads the pair on
  its cubes, and not its frame.
* `DomainSeq.paramCubeField_apply_eq_of_samePairOn_reached`,
  `DomainSeq.paramCubeSourceField_apply_eq_of_samePairOn_reached`: two fields with different centres
  and frames of one pair on the components which are reached.

## References

* Core `lem:term-pieces`(i), (ii), `lem:second-entry`(i), `prop:parameter-field`(iv), (vii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceAverages SequenceIndex WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {ΩD} {E : ParameterFamilies D.toSeqDom hG C.eM n κ ΩD}
  {A₀ A₀' A B B' J T W Y : Finset (C.pi n hn).Idx} {s s' : (C.pi n hn).Idx → ℂ}
  {F F' : PairFrame N C.size} {𝔧 𝔧' : Form1 N C.size}
  {𝔟 𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The function `𝓗_𝔧(s; 𝔟)` reads the pair on its cubes, and not its frame** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv), (vii)): as `paramCubeField_eq_of_samePairOn`, for
two sources which agree on the cubes. -/
theorem paramCubeSourceField_eq_of_samePairOn (hE : E.IsPairFunction)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s' F' B')
    (hs : ∀ i ∉ A₀, s i = s' i)
    (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ)
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) F F')
    (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      F'.config b.1 b.2 ∈ G.complexified)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀ s' F' 1 𝔧' 𝔟') :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 = D.paramCubeSourceField E A₀ s' F' 𝔧' 𝔟' := by
  have hc := CubeSystem.parameterCubes_congr hs
  have h₁ := h'.isDefinedAt
  unfold IsSmallCubeSource at h𝔟 h𝔟'
  rw [← hc] at h₁ h𝔟'
  rw [paramCubeSourceField, paramCubeSourceField, ← hc]
  refine congrArg _ (hE.framedSourceSolution_eq h.isDefinedAt h₁ ?_ ?_ ?_
    (fun c hc ↦ hs _ (gridIndex_notMem_of_mem_torusCubes hc)) ?_
    (fun c hc ↦ hbb c (centre_mem_of_mem_region hc)) h𝔟 h𝔟')
  · rw [ySigma_torusRegion]
    exact hF.gauge_toQuad D
  · rw [ySigma_torusRegion]
    exact fun x hx ↦ hF.transition _ hx
  · rw [ySigma_torusRegion]
    intro μ x hx hx'
    rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    change F'.config.cast _ μ x ∈ _
    rw [Config.cast_apply_eq]
    exact hU (μ, _) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · intro μ x hx
    have hx' : x ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s)) := hx
    rw [ySigma_torusRegion] at hx'
    rw [Form1.cast_apply_eq, Form1.cast_apply_eq]
    exact hj μ _ hx'

section Component

variable (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀' s' F' B')
  (hκ : 0 < κ) (hWs : W ⊆ CubeSystem.fieldCubes A₀ s) (hWs' : W ⊆ CubeSystem.fieldCubes A₀' s')
  (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
  (hW' : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀' s', (wallGraph (ZMod _)).Adj i j → j ∈ W)
  (hs : ∀ i ∈ W, A₀.piecewise 1 s i = A₀'.piecewise 1 s' i)
  (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites W) F F')
  (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites W), F'.config b.1 b.2 ∈ G.complexified)
  (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
    (C.pi n hn).unionSites W → 𝔟 c = 𝔟' c)

include h h' hκ hWs hWs' hW hW' hs hF hU hbb

/-- **Two fields on a common component of their cubes**, for frames of one pair there: as
`paramCubeField_apply_eq_of_component`. -/
theorem paramCubeField_apply_eq_of_component_of_samePairOn (hE : E.IsPairFunction)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀' s' F' 1 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x = D.paramCubeField E A₀' s' F' 𝔟' μ x := by
  have hr := CubeSystem.restrictParameters_congr hs
  have hd' := h'.restrictParameters hκ hWs'
  have hsm' := h𝔟'.restrictParameters zero_le_one hWs'
  rw [← hr] at hd' hsm'
  rw [paramCubeField_apply_eq_restrictParameters h hκ (h𝔟.anti (by norm_num)) hWs hW hx μ,
    paramCubeField_apply_eq_restrictParameters h' hκ h𝔟' hWs' hW' hx μ, ← hr]
  refine congrFun₂ (paramCubeField_eq_of_samePairOn hE (h.restrictParameters hκ hWs) hd'
    (fun _ _ ↦ rfl) ?_ ?_ ?_ (h𝔟.restrictParameters (by norm_num) hWs) hsm') μ x <;>
    rw [CubeSystem.fieldCubes_restrictParameters hWs]
  exacts [hF, hU, hbb]

/-- **Two functions with a source on a common component of their cubes**, for frames of one pair
there: as `paramCubeSourceField_apply_eq_of_component`. -/
theorem paramCubeSourceField_apply_eq_of_component_of_samePairOn (hE : E.IsPairFunction)
    (hE' : E.HasLocalSources) (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites W, 𝔧 μ x = 𝔧' μ x)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀' s' F' 1 𝔧' 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = D.paramCubeSourceField E A₀' s' F' 𝔧' 𝔟' μ x := by
  have hr := CubeSystem.restrictParameters_congr hs
  have hd' := h'.restrictParameters hκ hWs'
  have hsm' := h𝔟'.restrictParameters hE' zero_le_one h' hκ hWs' hW'
  rw [← hr] at hd' hsm'
  rw [paramCubeSourceField_apply_eq_restrictParameters hE' h hκ (h𝔟.anti (by norm_num)) hWs hW hx
      μ, paramCubeSourceField_apply_eq_restrictParameters hE' h' hκ h𝔟' hWs' hW' hx μ, ← hr]
  refine congrFun₂ (paramCubeSourceField_eq_of_samePairOn hE (h.restrictParameters hκ hWs) hd'
    (fun _ _ ↦ rfl) ?_ ?_ ?_ ?_ (h𝔟.restrictParameters hE' (by norm_num) h hκ hWs hW) hsm') μ x <;>
    rw [CubeSystem.fieldCubes_restrictParameters hWs]
  exacts [hF, hU, hj, hbb]

end Component

section Reached

variable (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀' s' F' B')
  (hκ : 0 < κ) (hA₀ : A₀ ⊆ J) (hA₀' : A₀' ⊆ J) (hJT : J ⊆ T) (hT : ∀ i ∉ T, s i = 0)
  (hT' : ∀ i ∉ T, s' i = 0)
  (hs : ∀ i ∈ Cubes.reachedPart T J A, A₀.piecewise 1 s i = A₀'.piecewise 1 s' i)
  (hY : Cubes.reachedPart T J A ⊆ Y)
  (hF : PairFrame.SamePairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites Y) F F')
  (hU : ∀ b ∈ bondsIn ((C.pi n hn).unionSites Y), F'.config b.1 b.2 ∈ G.complexified)
  (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
    (C.pi n hn).unionSites Y → 𝔟 c = 𝔟' c)
  (h0 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∉
    (C.pi n hn).unionSites J → 𝔟 c = 0)
  (h0' : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∉
    (C.pi n hn).unionSites J → 𝔟' c = 0)

include h h' hκ hA₀ hA₀' hJT hT hT' hs hY hF hU hbb h0 h0'

/-- **Two fields of one pair agree where they are reached** (Core, the proof of
`lem:term-pieces`(i)): the fields have the centres `A₀`, `A₀'` in `J` and data which vanish off `J`;
their parameters vanish off `T`, and agree on the components of `T` which meet `J` and `A`.  If
these components lie in `Y`, and the frames are frames of one pair on `Y` and the data agree there,
the fields agree on the cubes of `A`. -/
theorem paramCubeField_apply_eq_of_samePairOn_reached (hE : E.IsPairFunction)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀' s' F' 16 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites A) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x = D.paramCubeField E A₀' s' F' 𝔟' μ x := by
  have hJ {Q : Finset (C.pi n hn).Idx} {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites (Q \ J)) :
      y ∉ (C.pi n hn).unionSites J := fun hy' ↦
    (mem_sdiff.1 (CubeGrid.mem_unionSites.1 hy)).2 (CubeGrid.mem_unionSites.1 hy')
  refine paramCubeField_apply_eq_of_near h h' hκ hA₀ hA₀' hJT hT hT' hs (fun c hc ↦ h0 c (hJ hc))
    (fun c hc ↦ h0' c (hJ hc)) h𝔟 h𝔟' hx μ fun W hWQ hWQ' hW hW' hWr hxW ↦ ?_
  have hWY := CubeGrid.unionSites_mono (g := C.pi n hn) (hWr.trans hY)
  exact paramCubeField_apply_eq_of_component_of_samePairOn h h' hκ hWQ hWQ' hW hW'
    (fun i hi ↦ hs i (hWr hi)) (hF.mono hWY) (fun b hb ↦ hU b (bondsIn_mono hWY hb))
    (fun c hc ↦ hbb c (hWY hc)) hE h𝔟 (h𝔟'.anti (by norm_num)) hxW μ

/-- **Two functions with a source at one pair agree where they are reached** (Core, the proof of
`lem:term-pieces`(i)): as `paramCubeField_apply_eq_of_samePairOn_reached`, for families with local
sources and for sources which agree on `Y` and vanish off `J`. -/
theorem paramCubeSourceField_apply_eq_of_samePairOn_reached (hE : E.IsPairFunction)
    (hE' : E.HasLocalSources) (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites Y, 𝔧 μ x = 𝔧' μ x)
    (hj0 : ∀ μ, ∀ x ∉ (C.pi n hn).unionSites J, 𝔧 μ x = 0)
    (hj0' : ∀ μ, ∀ x ∉ (C.pi n hn).unionSites J, 𝔧' μ x = 0)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀' s' F' 16 𝔧' 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites A) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = D.paramCubeSourceField E A₀' s' F' 𝔧' 𝔟' μ x := by
  have hJ {Q : Finset (C.pi n hn).Idx} {y : Site C.size} (hy : y ∈ (C.pi n hn).unionSites (Q \ J)) :
      y ∉ (C.pi n hn).unionSites J := fun hy' ↦
    (mem_sdiff.1 (CubeGrid.mem_unionSites.1 hy)).2 (CubeGrid.mem_unionSites.1 hy')
  refine paramCubeSourceField_apply_eq_of_near hE' h h' hκ hA₀ hA₀' hJT hT hT' hs
    (fun ν y hy ↦ hj0 ν y (hJ hy)) (fun ν y hy ↦ hj0' ν y (hJ hy)) (fun c hc ↦ h0 c (hJ hc))
    (fun c hc ↦ h0' c (hJ hc)) h𝔟 h𝔟' hx μ fun W hWQ hWQ' hW hW' hWr hxW ↦ ?_
  have hWY := CubeGrid.unionSites_mono (g := C.pi n hn) (hWr.trans hY)
  exact paramCubeSourceField_apply_eq_of_component_of_samePairOn h h' hκ hWQ hWQ' hW hW'
    (fun i hi ↦ hs i (hWr hi)) (hF.mono hWY) (fun b hb ↦ hU b (bondsIn_mono hWY hb))
    (fun c hc ↦ hbb c (hWY hc)) hE hE' (fun ν y hy ↦ hj ν y (hWY hy)) h𝔟 (h𝔟'.anti (by norm_num))
      hxW μ

end Reached

end CoreLean.WilsonLoop.DomainSeq

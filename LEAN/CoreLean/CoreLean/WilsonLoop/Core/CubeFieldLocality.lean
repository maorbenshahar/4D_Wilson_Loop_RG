module

public import CoreLean.WilsonLoop.Core.ParameterFieldLocality
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes

/-!
# The fields on the components of their cubes

The fields `𝐇` of a chain are formed from parameters on cubes of `π_n`, with the value one on a
centre (`Core/ParameterFieldOnCubes.lean`).  This file shows that on a union `W` of components of
its cubes, for the relation of a common wall, such a field reads its parameters, its frame and its
data on `W` only (Core `prop:parameter-field`(iv)).  This is the locality on which
`lem:term-pieces`(ii) rests.

## Main definitions

* `CubeSystem.restrictParameters`: the parameters of a field on the cubes of `W`, one on the cubes
  of the centre and zero off `W`.

## Main statements

* `DomainSeq.splitBy_torusCubes`: a union of components of a set of cubes splits it for the walks.
* `DomainSeq.paramCubeField_apply_eq_restrictParameters`,
  `DomainSeq.paramCubeSourceField_apply_eq_restrictParameters`: on `W` the field is that formed with
  the cubes of `W` alone.
* `DomainSeq.paramCubeField_apply_eq_of_component`,
  `DomainSeq.paramCubeSourceField_apply_eq_of_component`: **two fields with the same parameters,
  frames and data on a common union of components agree there**; their centres, their other
  parameters and their pairs elsewhere may be different.

## References

* Core `prop:parameter-field`(iv), (vi), (vii), `lem:term-pieces`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {ΩD} {E : ParameterFamilies D.toSeqDom hG C.eM n κ ΩD} {A₀ A₀' B B' W : Finset (C.pi n hn).Idx}
  {s s' : (C.pi n hn).Idx → ℂ} {F F' : PairFrame N C.size} {𝔧 𝔧' : Form1 N C.size}
  {𝔟 𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-! ### Sets of cubes on the torus -/

theorem mem_torusCubes {A : Finset (C.pi n hn).Idx} {i : (C.pi n hn).Idx} :
    C.emb ((C.pi n hn).centre i) ∈ D.torusCubes A ↔ i ∈ A :=
  (C.emb_injective.comp CubeGrid.centre_injective).mem_finset_image

theorem torusCubes_subset_lat (A : Finset (C.pi n hn).Idx) :
    (D.torusCubes A : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) ⊆
      Lat _ (piSide (S := D.toSeqDom) C.eM n) := by
  intro c hc
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hc)
  exact piSide_eq_sp (T := D.toSeqDom) C.eM n ▸
    (C.mem_lat_iff_exists_centre (CubeSystem.le_of_le_k hn le_rfl)).2 ⟨i, rfl⟩

theorem torusRegion_eq_region (A : Finset (C.pi n hn).Idx) :
    D.torusRegion A = ParameterFamilies.region D.toSeqDom C.eM n ∅ (D.torusCubes A) := by
  rw [ParameterFamilies.region, Set.empty_union, torusCubes, piSide_eq_sp]
  refine (C.toTorus_unionSites (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) A).trans ?_
  exact (set_biUnion_finset_image (s := A) (f := fun i ↦ C.emb ((C.pi n hn).centre i))
    (g := fun c ↦ cell (sp C.L C.k (C.eM + n)) c)).symm

/-- **A union of components of a set of cubes splits it** for the walks: a set of cubes which
contains with a cube also the neighbours through its walls which belong to `A`. -/
theorem splitBy_torusCubes {hM : 12 ≤ D.toSeqDom.L ^ D.toSeqDom.mM}
    {hR : 12 * D.toSeqDom.L ≤ D.toSeqDom.R} {Ω : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {hD : GridDirichlet D.toSeqDom hM hR Ω} {RW : ℕ} {A : Finset (C.pi n hn).Idx} (hWA : W ⊆ A)
    (hW : ∀ i ∈ W, ∀ j ∈ A, (wallGraph (ZMod _)).Adj i j → j ∈ W) :
    SplitBy (hD := hD) (RW := RW) (YSigma (S := D.toSeqDom) C.eM n ∅ (D.torusCubes A))
      (YSigma (S := D.toSeqDom) C.eM n ∅ (D.torusCubes W)) := by
  have hL := torusCubes_subset_lat (D := D) A
  have hsub : (D.torusCubes W : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))) ⊆
      (D.torusCubes A) := coe_subset.2 (image_subset_image hWA)
  have hr : reachCells (S := D.toSeqDom) C.eM n (D.torusCubes W) (∅ ∪ D.torusCubes A) =
      (D.torusCubes W) := by
    refine Set.Subset.antisymm ?_ fun c hc ↦ ⟨c, hc, .refl⟩
    rintro c ⟨c₀, hc₀, hc⟩
    rw [Set.empty_union, Set.union_eq_self_of_subset_left hsub] at hc
    induction hc with
    | refl => exact hc₀
    | @tail u v _ huv ih =>
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 ih)
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 huv.2.1)
      rw [piSide_eq_sp] at huv hL
      have h := Scales.gridIndex_stepIn (S := C.toScales)
        (he := (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k)) hL huv
      have hg (k : (C.pi n hn).Idx) : Scales.gridIndex (S := C.toScales)
          (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k)
          (C.emb ((C.pi n hn).centre k)) = k := Scales.gridIndex_emb_centre _ k
      rw [hg, hg] at h
      obtain rfl | h := h
      · exact ih
      · exact mem_coe.2 (mem_torusCubes.2 (hW i hi j hj h))
  have h := splitBy_reach_from (hD := hD) (RW := RW) (S := D.toSeqDom) (m := C.eM) (n := n)
    (Ycells := ∅) (σ := D.torusCubes A) (R := D.torusCubes W)
    (CubeSystem.le_of_le_k hn le_rfl) (Set.empty_subset _) hL (hsub.trans Set.subset_union_right)
  rw [Y0Set, hr] at h
  simpa [YSigma] using h

/-! ### The restriction of a field to a part of its cubes -/

/-- **The parameters of a field on the cubes of `W`**, zero elsewhere, with the value one on the
centre: the cubes of the centre "carry no parameter" (Core `def:parameter-operators`(i)), which
is the same as the parameter one. -/
def _root_.CoreLean.WilsonLoop.CubeSystem.restrictParameters (A₀ W : Finset (C.pi n hn).Idx)
    (s : (C.pi n hn).Idx → ℂ) : (C.pi n hn).Idx → ℂ :=
  W.piecewise (A₀.piecewise 1 s) 0

theorem _root_.CoreLean.WilsonLoop.CubeSystem.parameterCubes_restrictParameters
    (hW : W ⊆ CubeSystem.fieldCubes A₀ s) :
    CubeSystem.parameterCubes ∅ (CubeSystem.restrictParameters A₀ W s) = W := by
  ext i
  simp only [CubeSystem.mem_parameterCubes, notMem_empty, not_false_eq_true, true_and,
    CubeSystem.restrictParameters]
  by_cases hi : i ∈ W
  · by_cases h : i ∈ A₀
    · simp [hi, h]
    · simpa [hi, h, CubeSystem.fieldCubes] using hW hi
  · simp [hi]

private theorem torusCubes_fieldCubes : D.torusCubes (CubeSystem.fieldCubes A₀ s) =
    D.torusCubes A₀ ∪ D.torusCubes (CubeSystem.parameterCubes A₀ s) := image_union _ _

theorem _root_.CoreLean.WilsonLoop.CubeSystem.fieldCubes_restrictParameters
    (hW : W ⊆ CubeSystem.fieldCubes A₀ s) :
    CubeSystem.fieldCubes ∅ (CubeSystem.restrictParameters A₀ W s) = W := by
  rw [CubeSystem.fieldCubes, CubeSystem.parameterCubes_restrictParameters hW, empty_union]

theorem _root_.CoreLean.WilsonLoop.CubeSystem.restrictParameters_congr
    (hs : ∀ i ∈ W, A₀.piecewise 1 s i = A₀'.piecewise 1 s' i) :
    CubeSystem.restrictParameters A₀ W s = CubeSystem.restrictParameters A₀' W s' := by
  funext i
  by_cases hi : i ∈ W
  · exact (piecewise_eq_of_mem _ _ _ hi).trans
      ((hs i hi).trans (piecewise_eq_of_mem _ _ _ hi).symm)
  · exact (piecewise_eq_of_notMem _ _ _ hi).trans (piecewise_eq_of_notMem _ _ _ hi).symm

private theorem torusParameters_centre (t : (C.pi n hn).Idx → ℂ) (i : (C.pi n hn).Idx) :
    D.torusParameters t (C.emb ((C.pi n hn).centre i)) = t i :=
  congrArg t (Scales.gridIndex_emb_centre (S := C.toScales) _ i)

private theorem region_fieldCubes : ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s)) =
    ParameterFamilies.region D.toSeqDom C.eM n ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s)) := by
  rw [torusRegion_eq_region, ParameterFamilies.region_region, torusCubes_fieldCubes]

/-- **The cubes of the centre are cubes with the parameter one** (Core
`def:parameter-operators`(i)), for parameters on the cubes of `π_n`. -/
private theorem walkParam_torusRegion {hM : 12 ≤ D.toSeqDom.L ^ D.toSeqDom.mM}
    {hR : 12 * D.toSeqDom.L ≤ D.toSeqDom.R} {Ω : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {hD : GridDirichlet D.toSeqDom hM hR Ω} {RW : ℕ} :
    walkParam (hD := hD) (RW := RW) C.eM n (D.torusRegion A₀)
      (extendParam (D.torusCubes (CubeSystem.parameterCubes A₀ s)) fun c ↦ D.torusParameters s c) =
    walkParam C.eM n ∅ (extendParam (D.torusCubes (CubeSystem.fieldCubes A₀ s))
      fun c ↦ D.torusParameters (A₀.piecewise 1 s) c) := by
  funext ω
  rw [torusRegion_eq_region, ParameterFamilies.walkParam_biUnion_cell
    (CubeSystem.le_of_le_k hn le_rfl) (torusCubes_subset_lat A₀), ← torusCubes_fieldCubes]
  refine congrArg (fun t ↦ walkParam C.eM n ∅ t ω)
    (ParameterFamilies.extendParam_congr fun c hc ↦ ?_)
  obtain ⟨i, -, rfl⟩ := mem_image.1 hc
  refine Eq.trans ?_ (torusParameters_centre (D := D) _ i).symm
  by_cases hi : i ∈ A₀
  · rw [piecewise_eq_of_mem _ _ _ hi]
    exact piecewise_eq_of_mem _ _ _ (mem_torusCubes.2 hi)
  · rw [piecewise_eq_of_notMem _ _ _ hi]
    refine (piecewise_eq_of_notMem (D.torusCubes A₀) 1 (D.torusParameters s) ?_).trans
      (torusParameters_centre (D := D) _ i)
    exact fun h ↦ hi ((mem_torusCubes (D := D)).1 h)

private theorem sourceSolution_torusRegion {Φ : Quad D.toSeqDom N}
    {𝔤 : Form1 N (SequenceAverages.N0 D.toSeqDom)} :
    (E.sourceSolution (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
      (D.torusParameters s) Φ 𝔤 𝔟).val =
    (E.sourceSolution ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s))
      (D.torusParameters (A₀.piecewise 1 s)) Φ 𝔤 𝔟).val :=
  ParameterFamilies.sourceSolution_val_congr region_fieldCubes walkParam_torusRegion

private theorem torusParameters_restrictParameters {i : (C.pi n hn).Idx} (hi : i ∈ W) :
    D.torusParameters (A₀.piecewise 1 s) (C.emb ((C.pi n hn).centre i)) =
      D.torusParameters (piecewise ∅ 1 (CubeSystem.restrictParameters A₀ W s))
        (C.emb ((C.pi n hn).centre i)) := by
  refine (torusParameters_centre (D := D) _ i).trans
    (Eq.trans ?_ (torusParameters_centre (D := D) _ i).symm)
  rw [piecewise_empty]
  exact (piecewise_eq_of_mem _ _ _ hi).symm

/-- The function on the cubes `W` alone, formed on the torus. -/
private theorem sourceSolution_restrictParameters {Φ : Quad D.toSeqDom N}
    {𝔤 : Form1 N (SequenceAverages.N0 D.toSeqDom)} (hW : W ⊆ CubeSystem.fieldCubes A₀ s) :
    (E.sourceSolution (D.torusRegion (∅ : Finset (C.pi n hn).Idx))
      (D.torusCubes (CubeSystem.parameterCubes ∅
        (CubeSystem.restrictParameters A₀ W s)))
      (D.torusParameters (CubeSystem.restrictParameters A₀ W s)) Φ 𝔤 𝔟).val =
    (E.sourceSolution ∅ (D.torusCubes W) (D.torusParameters (A₀.piecewise 1 s)) Φ 𝔤 𝔟).val := by
  rw [sourceSolution_torusRegion, CubeSystem.fieldCubes_restrictParameters hW]
  refine ParameterFamilies.sourceSolution_val_congr rfl (congrArg _ ?_)
  refine ParameterFamilies.extendParam_congr fun c hc ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
  exact (torusParameters_restrictParameters hi).symm

private theorem ySigma_fieldCubes : YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s)) =
    YSigma (S := D.toSeqDom) C.eM n ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s)) := by
  rw [ParameterFamilies.ySigma_eq, ParameterFamilies.ySigma_eq, region_fieldCubes]

private theorem zSigma_fieldCubes {hM : 12 ≤ D.toSeqDom.L ^ D.toSeqDom.mM}
    {hR : 12 * D.toSeqDom.L ≤ D.toSeqDom.R} {Ω : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
    {hD : GridDirichlet D.toSeqDom hM hR Ω} :
    ZSigma hD C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) =
      ZSigma hD C.eM n ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s)) := by
  simp only [ZSigma, ySigma_fieldCubes]

/-- The parameters and the frame of a field, as those of a function without a centre. -/
private theorem IsCubeFieldDefined.isDefinedAt_empty (h : D.IsCubeFieldDefined E A₀ s F B)
    (hκ : 0 < κ) : E.IsDefinedAt ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s))
      (D.torusParameters (A₀.piecewise 1 s)) (F.toQuad D) where
  cells c hc := by
    rw [paramCubes_empty]
    exact piSide_eq_sp (T := D.toSeqDom) C.eM n ▸ torusCubes_subset_lat _ hc
  norm_lt c hc := by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hc
    refine (congrArg norm (torusParameters_centre (D := D) _ i)).trans_lt ?_
    by_cases hi : i ∈ A₀
    · simpa [hi] using hκ
    · simpa [hi] using h.parameters.norm_lt i hi
  lie := h.isDefinedAt.lie
  skew := h.isDefinedAt.skew
  adm := ySigma_fieldCubes (D := D) ▸ h.isDefinedAt.adm

private theorem ef_mem_region {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) :
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈
      ParameterFamilies.region D.toSeqDom C.eM n ∅ (D.torusCubes W) := by
  rw [← torusRegion_eq_region, D.ef_mem_torusRegion]
  simpa using hx

private theorem isSmallCubeData_iff {a : ℝ} : D.IsSmallCubeData E A₀ s F a 𝔟 ↔
    E.IsSmallData ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s)) a
      (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟) := by
  constructor <;> intro h <;> refine ⟨fun c hc ↦ h.mem c ?_, ?_⟩
  · exact zSigma_fieldCubes (D := D) ▸ hc
  · have := h.le
    rwa [zSigma_fieldCubes] at this
  · exact zSigma_fieldCubes (D := D) ▸ hc
  · have := h.le
    rwa [← zSigma_fieldCubes] at this

/-- The restriction of a field to a part of its cubes is defined. -/
theorem IsCubeFieldDefined.restrictParameters (h : D.IsCubeFieldDefined E A₀ s F B) (hκ : 0 < κ)
    (hWs : W ⊆ CubeSystem.fieldCubes A₀ s) :
    D.IsCubeFieldDefined E ∅ (CubeSystem.restrictParameters A₀ W s) F W where
  parameters := by
    refine ⟨fun i hi _ ↦ piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    by_cases hi : i ∈ W
    · by_cases h₀ : i ∈ A₀
      · simpa [CubeSystem.restrictParameters, hi, h₀] using hκ
      · simpa [CubeSystem.restrictParameters, hi, h₀] using h.parameters.norm_lt i h₀
    · simpa [CubeSystem.restrictParameters, hi] using Real.exp_pos κ
  K_mem := h.K_mem
  ψ_mem := h.ψ_mem
  p_mem := h.p_mem
  skew := h.skew
  adm := by
    rw [CubeSystem.fieldCubes_restrictParameters hWs]
    exact h.adm.mono fun x hx ↦ CubeGrid.unionSites_mono hWs hx

/-- Small data are small for the restriction of a field to a part of its cubes. -/
theorem IsSmallCubeData.restrictParameters {a : ℝ} (ha : 0 ≤ a)
    (h : D.IsSmallCubeData E A₀ s F a 𝔟) (hWs : W ⊆ CubeSystem.fieldCubes A₀ s) :
    D.IsSmallCubeData E ∅ (CubeSystem.restrictParameters A₀ W s) F a 𝔟 := by
  rw [isSmallCubeData_iff, CubeSystem.fieldCubes_restrictParameters hWs]
  exact (isSmallCubeData_iff.1 h).mono ha (image_subset_image hWs)

/-- **The field on a component of its cubes** (Core `prop:parameter-field`(iv)): on a set `W` of its
cubes which contains the neighbours of its cubes, the field is that whose parameters are zero off
`W`. -/
theorem paramCubeField_apply_eq_restrictParameters (h : D.IsCubeFieldDefined E A₀ s F B)
    (hκ : 0 < κ) (h𝔟 : D.IsSmallCubeData E A₀ s F 1 𝔟) (hWs : W ⊆ CubeSystem.fieldCubes A₀ s)
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x =
      D.paramCubeField E ∅ (CubeSystem.restrictParameters A₀ W s) F 𝔟 μ x := by
  have h𝔟' := isSmallCubeData_iff.1 h𝔟
  have key {𝔠 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
      (h𝔠 : E.IsSmallData ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s)) 1 𝔠) :=
    (congrFun (congrFun sourceSolution_torusRegion μ) _).trans
      ((ParameterFamilies.solution_apply_eq_of_splitBy (h.isDefinedAt_empty hκ) h𝔠
        (image_subset_image hWs) (splitBy_torusCubes hWs hW) (ef_mem_region hx) μ).trans
        (congrFun (congrFun (sourceSolution_restrictParameters hWs) μ) _).symm)
  rw [paramCubeField, paramCubeField, Form1.cast_apply_eq, Form1.cast_apply_eq]
  exact congrArg (Ad _) (congrArg₂ (· - ·) (key h𝔟') (key (h𝔟'.zero zero_le_one)))

/-- **The function with a source on a component of its cubes** (Core `prop:parameter-field`(iv),
(vii)): as `paramCubeField_apply_eq_restrictParameters`, for families with local sources. -/
theorem paramCubeSourceField_apply_eq_restrictParameters (hE : E.HasLocalSources)
    (h : D.IsCubeFieldDefined E A₀ s F B) (hκ : 0 < κ) (h𝔟 : D.IsSmallCubeSource E A₀ s F 1 𝔧 𝔟)
    (hWs : W ⊆ CubeSystem.fieldCubes A₀ s)
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x =
      D.paramCubeSourceField E ∅ (CubeSystem.restrictParameters A₀ W s) F 𝔧 𝔟 μ x := by
  have h𝔟' : E.IsSmallSource ∅ (D.torusCubes (CubeSystem.fieldCubes A₀ s))
      (D.torusParameters (A₀.piecewise 1 s)) (F.toQuad D) 1
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧))
      (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟) :=
    h𝔟.congr region_fieldCubes walkParam_torusRegion
  rw [paramCubeSourceField, paramCubeSourceField, Form1.cast_apply_eq, Form1.cast_apply_eq]
  exact congrArg (Ad _) ((congrFun (congrFun sourceSolution_torusRegion μ) _).trans
    ((hE.apply_eq (h.isDefinedAt_empty hκ) (image_subset_image hWs) (splitBy_torusCubes hWs hW) h𝔟'
      (ef_mem_region hx) μ).trans
      (congrFun (congrFun (sourceSolution_restrictParameters hWs) μ) _).symm))

/-- Small data and a small source are small for the restriction of a function to a component of its
cubes. -/
theorem IsSmallCubeSource.restrictParameters (hE : E.HasLocalSources) {a : ℝ} (ha : 0 ≤ a)
    (h : D.IsCubeFieldDefined E A₀ s F B) (hκ : 0 < κ) (h𝔟 : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟)
    (hWs : W ⊆ CubeSystem.fieldCubes A₀ s)
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W) :
    D.IsSmallCubeSource E ∅ (CubeSystem.restrictParameters A₀ W s) F a 𝔧 𝔟 := by
  have h₁ := hE.isSmallSource (h.isDefinedAt_empty hκ) (image_subset_image hWs)
    (splitBy_torusCubes hWs hW) ha (h𝔟.congr region_fieldCubes walkParam_torusRegion)
  refine h₁.congr ?_ ?_
  · rw [region_fieldCubes, CubeSystem.fieldCubes_restrictParameters hWs]
    rfl
  · rw [walkParam_torusRegion, CubeSystem.fieldCubes_restrictParameters hWs]
    refine congrArg _ (ParameterFamilies.extendParam_congr fun c hc ↦ ?_)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    exact torusParameters_restrictParameters hi

/-! ### Two fields with a common component -/

/-- **Two fields with the same parameters on a component** (Core `prop:parameter-field`(iv), (vi)):
on a set `W` which is a union of components of the cubes of both fields, they agree if their
parameters agree on `W`, with the value one on the centres, and if their frames are frames of one
pair and their data agree there.  The centres, the other parameters and the pairs off `W` may be
different. -/
theorem paramCubeField_apply_eq_of_component (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀' s' F' B') (hκ : 0 < κ)
    (hWs : W ⊆ CubeSystem.fieldCubes A₀ s) (hWs' : W ⊆ CubeSystem.fieldCubes A₀' s')
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
    (hW' : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀' s', (wallGraph (ZMod _)).Adj i j → j ∈ W)
    (hs : ∀ i ∈ W, A₀.piecewise 1 s i = A₀'.piecewise 1 s' i)
    (hF : PairFrame.AgreeOn G ((C.pi n hn).unionSites W) F F')
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites W → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟)
    (h𝔟' : D.IsSmallCubeData E A₀' s' F' 1 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x = D.paramCubeField E A₀' s' F' 𝔟' μ x := by
  have hr : CubeSystem.restrictParameters A₀ W s = CubeSystem.restrictParameters A₀' W s' :=
    CubeSystem.restrictParameters_congr hs
  rw [paramCubeField_apply_eq_restrictParameters h hκ (h𝔟.anti (by norm_num)) hWs hW hx,
    paramCubeField_apply_eq_restrictParameters h' hκ h𝔟' hWs' hW' hx]
  refine congrFun (congrFun (paramCubeField_eq (h.restrictParameters hκ hWs)
    (h'.restrictParameters hκ hWs') (fun i _ ↦ congrFun hr i) ?_ ?_
    (h𝔟.restrictParameters (by norm_num) hWs) (h𝔟'.restrictParameters zero_le_one hWs')) μ) x
  · rwa [CubeSystem.fieldCubes_restrictParameters hWs]
  · rwa [CubeSystem.fieldCubes_restrictParameters hWs]

/-- **Two functions with a source and the same parameters on a component** (Core
`prop:parameter-field`(iv), (vi), (vii)): as `paramCubeField_apply_eq_of_component`, for families
with local sources and for sources which agree on `W`. -/
theorem paramCubeSourceField_apply_eq_of_component (hE : E.HasLocalSources)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀' s' F' B') (hκ : 0 < κ)
    (hWs : W ⊆ CubeSystem.fieldCubes A₀ s) (hWs' : W ⊆ CubeSystem.fieldCubes A₀' s')
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
    (hW' : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀' s', (wallGraph (ZMod _)).Adj i j → j ∈ W)
    (hs : ∀ i ∈ W, A₀.piecewise 1 s i = A₀'.piecewise 1 s' i)
    (hF : PairFrame.AgreeOn G ((C.pi n hn).unionSites W) F F')
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites W, 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites W → 𝔟 c = 𝔟' c)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀' s' F' 1 𝔧' 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = D.paramCubeSourceField E A₀' s' F' 𝔧' 𝔟' μ x := by
  have hr : CubeSystem.restrictParameters A₀ W s = CubeSystem.restrictParameters A₀' W s' :=
    CubeSystem.restrictParameters_congr hs
  rw [paramCubeSourceField_apply_eq_restrictParameters hE h hκ (h𝔟.anti (by norm_num)) hWs hW hx,
    paramCubeSourceField_apply_eq_restrictParameters hE h' hκ h𝔟' hWs' hW' hx]
  refine congrFun (congrFun (paramCubeSourceField_eq (h.restrictParameters hκ hWs)
    (h'.restrictParameters hκ hWs') (fun i _ ↦ congrFun hr i) ?_ ?_ ?_
    (h𝔟.restrictParameters hE (by norm_num) h hκ hWs hW)
    (h𝔟'.restrictParameters hE zero_le_one h' hκ hWs' hW')) μ) x
  · rwa [CubeSystem.fieldCubes_restrictParameters hWs]
  · rwa [CubeSystem.fieldCubes_restrictParameters hWs]
  · rwa [CubeSystem.fieldCubes_restrictParameters hWs]

end CoreLean.WilsonLoop.DomainSeq

end

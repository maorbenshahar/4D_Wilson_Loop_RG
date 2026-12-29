module

public import CoreLean.WilsonLoop.Core.ThirdConfigClosedRows
public import CoreLean.WilsonLoop.Core.WilsonTailNear
public import CoreLean.WilsonLoop.Core.StageFrameInductionSources

/-!
# The third configuration on layers of the label

The data of `def:chain-pair` (v) on common layers come from the recursion
of `def:label-data`. We read it at arbitrary pair arguments, including the
real pair with the three forms set to zero.

## Main statements

* `hasThirdBoxData_pairArguments` identifies the last stage of the recursion.
* `IsSecondConfig.thirdConfig_average_plain` compares the unchanged layers.
* `thirdConfig_average_stage` reads the averages of stage zero.

## References

Core `prop:third-configuration`, “Bonds of the same layer of the sequence of the label”.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
  {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {Wp : Finset (Site C.size)}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "old" => chainOldSeq h𝒳 hL
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "args" => pairArguments h𝒳 hL 𝔫 R s 𝒵 U f H₁ H₂ H₃
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "lab" => Label.toDomainSeq ℓ
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ Wp
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

variable {ϑ δ a : ℝ}

/-- The box input of `prop:third-configuration` (ii) from `def:label-data` (i)
and the box chart of `prop:box-pair`. The component fields are real even
at a complex pair. -/
theorem hasThirdBoxData_pairArguments
    (hprop : (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n) ϑ)
    (hmem : ∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), C.complexAverages U n c.1 c.2 ∈
        G.complexified ⊔ G.carrier)
    (hf : ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δ) :
    HasThirdBoxData h𝒳 hL 𝔫 args R s 𝒵.box X ϑ δ hX := by
  refine ⟨hprop, hmem, 𝒵.label X, (f X).starForms ℓ X, (f X).box, (f X).old.toComplex,
    ?_, fun i hi hin b hb ↦ (hf i hi hin b hb).imp_left G.lie_subset_lieC⟩
  simp only [pairArguments, dite_eq_left hX]

omit [NeZero N] [CompactSpace G.carrier] in
private theorem outside_old_field (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 D₁) 1) := by
  have key {x} (hx : x ∈ (𝔖₁).Y) :
      x ∉ ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 D₁) 1 := by
    intro h
    obtain ⟨X, hX, h⟩ := mem_chainNbhd.1 h
    exact (mem_sdiff.1 hx).2 (mem_chainNbhd.2
      ⟨X, (mem_componentsIn.1 hX).1, oldNbhd_mono one_le_two h⟩)
  obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hy
  exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (key hl) (key hr)

/-- On a layer common to the refinement and the label the third average is
the inner datum of `def:chain-pair` (v). -/
theorem thirdConfig_average_of_label
    (hc : (loc).HasCollar supp) (ha : 0 ≤ a) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc a rad)
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp a Z₁ V)
    (hs : (𝔖₁).Y ⊆ supp)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) :
    C.complexAverages c₁ i b.1 b.2 =
      Z.pairLabelData P.toOperationParams 𝒳 A D₁ i b.1 b.2 := by
  have hloc : b ∈ (loc).layerBonds i hi := by
    have h := (DomainSeq.mem_layerBonds _).1 hl
    have sub : (loc).Ω (i + 1) ⊆ (lab).Ω (i + 1) := inter_subset_left
    have sub' := (thirdSetting_Ω_subset_inter h𝒳 𝔫.toBoundaryParams hL D₁ i).trans inter_subset_left
    exact (DomainSeq.mem_layerBonds _).2
      ⟨((DomainSeq.mem_layerBonds _).1 hb).1.imp (@sub' _) (@sub' _),
        mt (@sub _) h.2.1, mt (@sub _) h.2.2⟩
  rw [thirdConfig_average hc ha hz hp hd hloc (Scales.bondsWithin_mono hs hy),
    DomainSeq.linkData_of_mem hi hl]

omit [NeZero N] [CompactSpace G.carrier] in
/-- In case (1) of `prop:third-configuration` neither end meets a box.
At the top scale use the distance from the box to `Ω_n`. -/
theorem notMem_box_of_common_layer
    (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) (ho : b ∈ (old).layerBonds i hi)
    (hbox : i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) :
    b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := by
  intro h
  rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at h
  obtain ⟨X, hX, h⟩ := h
  have hS := h𝒳 X hX
  have hin := DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
    (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hl
  rcases hin.eq_or_lt with rfl | hlt
  · have hd := hS.distGE_treatedBox_Ω
    have hM : 0 < C.M := pow_pos C.L_pos C.eM
    have hu : ℓ.treatedBox P.toOperationParams X ⊆ (ℓ.Ω i)ᶜ := fun x hx ↦ mem_compl.2 fun hΩ ↦
      disjoint_left.1 (hd.disjoint (by have := C.L_pos; positivity)) hx hΩ
    have hw := Scales.mem_bondsWithin.1 (Scales.bondsMeeting_subset_bondsWithin hi hu
      (by rwa [compl_compl]) ((Nat.le_mul_of_pos_left _ hM).trans
        (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 4))) h)
    exact ((DomainSeq.mem_layerBonds _).1 hl).1.elim (mem_compl.1 hw.1) (mem_compl.1 hw.2)
  have hw := Scales.mem_bondsWithin.1 (hS.bondsMeeting_treatedBox_subset_bondsWithin hi hlt.le h)
  have key {x} (hx : x ∈ (𝔖₁).Y) : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 :=
    fun h ↦ (mem_sdiff.1 hx).2 (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono one_le_two h⟩)
  obtain ⟨hl', hr'⟩ := Scales.mem_bondsWithin.1 hy
  apply hbox hlt X hX
  refine (hS.mem_boxBonds hL).2 ⟨?_, Scales.mem_bondsMeeting.2
    ((Scales.mem_bondsMeeting.1 h).imp (fun t ↦ mem_sdiff.2 ⟨t, key hl'⟩)
      (fun t ↦ mem_sdiff.2 ⟨t, key hr'⟩)), fun h ↦
        (Scales.mem_bondsMeeting.1 h).elim (key hl') (key hr')⟩
  refine (DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ h𝒳.mem_stageSeq_Ω_iff hX hL ?_).2 ho
  rcases hx with rfl | rfl
  exacts [hw.1, hw.2]

/-- The recursion on common layers off the boxes, case (1) of
`prop:third-configuration`. Inside a component such a bond has scale
`n`, so no stage can change its value. -/
theorem pairLabelData_of_common_layer
    (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) (ho : b ∈ (old).layerBonds i hi)
    (hn : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    Z.pairLabelData P.toOperationParams 𝒳 args D₁ i b.1 b.2 =
      C.complexAverages U i b.1 b.2 := by
  have hf := outside_old_field hy
  refine h𝒳.gluedLabelData_eq (b := b) (hi := hi) (fun h ↦ (hf h).elim) ?_ (fun _ ↦ rfl)
  intro X hX hI
  obtain ⟨hX, hsub⟩ := mem_componentsIn.1 hX
  have hU := Scales.bondsWithin_mono (componentInterior_subset X) hI
  have htop : i = n := by
    refine (DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
      (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hl).eq_or_lt.resolve_right fun h ↦ ?_
    have hx : (C.cells i hi).centre b.2 ∈ (old).Ω n :=
      h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2
        ⟨mem_treatedRegion.2 ⟨X, hX, (Scales.mem_bondsWithin.1 hU).1⟩,
          fun h ↦ hn (Scales.mem_bondsMeeting.2 (.inl h))⟩)
    exact ((DomainSeq.mem_layerBonds _).1 ho).2.1 ((old).Ω_anti h hx)
  subst i
  have hS := h𝒳 X hX
  have hW := mt (h𝒳.mem_bondsMeeting_chainNbhd_componentsIn_iff hX hsub hU).2 hf
  have hB : b ∉ hS.boxBonds hL n hi := fun h ↦ hn (Scales.bondsMeeting_mono
    (fun _ hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, (mem_sdiff.1 hx).1⟩)
    ((hS.mem_boxBonds hL).1 h).2.1)
  simp only [pairArguments, dite_eq_left hX]
  obtain ⟨hb, he⟩ := hS.pairLabelData_apply_of_forall_notMem hL 𝔫 (𝒵.label X)
    (hS.lastStageData hL 𝔫 (C.complexAverages U n)
      (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
      (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) (Nat.zero_le _) hi
    (hS.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hl hI) (fun _ h e ↦ (h.ne e.symm).elim)
  rw [he, hS.lastStageData_apply_of_notMem hL 𝔫 (mem_inter.2 ⟨hb, hU⟩) hB hW,
    Scales.complexStraightData_self]

variable {ν : FlowNumbers} {Cfl Cl e : ℝ} {𝔄 y₂ : Form1 N C.size}
  {J₂ : LinkArgument N C.toScales} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- At the unchanged rows the third and second averages agree
(`prop:third-configuration`, case (1)). This also covers rows on which
a cut-off happens to be nonzero. -/
theorem IsSecondConfig.thirdConfig_average_plain
    (out : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 args J₂ y₂ k₂)
    (hsub : D₁ ⊆ D₂) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hc : (loc).HasCollar supp) (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v rad)
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 args D₁) H₁
        (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp D₂ D₃ Z args)))
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) (ho : b ∈ (old).layerBonds i hi)
    (hbox : i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) :
    C.complexAverages (h𝒳.thirdConfig 𝔫.toBoundaryParams hL Wp D₁ D₂ D₃ Z args) i b.1 b.2 =
      C.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp D₂ D₃ Z args) i b.1 b.2 := by
  have hn := notMem_box_of_common_layer hy hl ho hbox
  have hys : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff hsub Subset.rfl
  have hs : (𝔖₁).Y ⊆ supp := fun x hx ↦
    mem_inter.2 ⟨(mem_sdiff.1 hx).1, hWp (hys hx)⟩
  rw [thirdConfig_average_of_label (A := args) hc ha hz hp hd hs hb hy hl,
    pairLabelData_of_common_layer hy hl ho hn]
  have sub := thirdSetting_Ω_subset_secondSetting (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hsub i
  have hboth := ((DomainSeq.mem_layerBonds _).1 hb).1.imp (@sub _) (@sub _)
  have hold := (DomainSeq.mem_layerBonds _).1 ho
  have hloc (j) : (𝔖₂).D'.Ω j ⊆ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j := inter_subset_left
  have hcut : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (i + 1) ⊆ (old).Ω (i + 1) := cutΩ_subset _
  have he : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi :=
    (DomainSeq.mem_layerBonds _).2 ⟨hboth.imp (@hloc _ _) (@hloc _ _),
      mt (@hcut _) hold.2.1, mt (@hcut _) hold.2.2⟩
  have hm := (DomainSeq.mem_layerBonds _).1 he
  have hd' : b ∈ (𝔖₂).D'.layerBonds i hi :=
    (DomainSeq.mem_layerBonds _).2 ⟨hboth, mt (@hloc _ _) hm.2.1, mt (@hloc _ _) hm.2.2⟩
  have hcell := hc₂.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc
    i hi b hd' (hys (Scales.mem_bondsWithin.1 hy).1) (hys (Scales.mem_bondsWithin.1 hy).2)
  have hsupp := inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) (T := D₂) hWp
  have hdef := out.isDefined
  rw [hsupp] at hdef
  have hv := (DomainSeq.exists_complexAverages_minimiserAt_eq
    𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L).choose_spec.2 rfl C.two_le_mT (𝔖₂).D'
    𝔫.two_mul_L_le_mul_pow_eMc _ hc₂ ν.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
    ha hp.a₀v_le hz hp.radius_le hp.bound_mul_radius_le _ hdef i hi b hd' hcell
  rw [DomainSeq.linkData_of_mem hi he, pairCutData,
    ComplexData.piecewise_apply_of_notMem hi (fun h ↦ hn (mem_chainBoxBonds.1 h).2),
    ComplexData.piecewise_apply_of_notMem hi (fun h ↦ hn
      (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (mem_chainCutTrivialBonds.1 h).2.1))] at hv
  rw [secondConfig, hsupp, DomainSeq.linkMinimiser_eq_minimiserAt]
  exact hv.symm

include h𝒳 hL in
/-- On every label bond meeting the support of a stage cut-off, both
blocks lie in the range of `lem:stage-frame` (ii). A prescribed bond of
another stage can only meet this support in the same component. -/
theorem third_stage_cells (hX : X ∈ 𝒳)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hs : ∀ y, χ X y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (ht : ∃ y ∈ C.bondCells hi b, χ X y ≠ 0)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
    (∀ w ∈ hole, chainWidth C n P.toOperationParams ≤ 2 * dinf x w) ∧
    x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨y, hy, hχ⟩ := ht
  obtain ⟨z, hz, hd⟩ := hs y hχ
  by_cases h : ∀ hin : i < n, P.oldOrder n ≤ i → ∀ T ∈ 𝒳,
      b ∉ ℓ.stageFineBonds P.toOperationParams T i hin
  · have he : h𝒳.IsThirdExponentBond hL χ i hi b :=
      ⟨hl, h, .inr ⟨X, hX, y, hy, hχ⟩⟩
    exact he.stage_cells hX hz hd hy hx
  push Not at h
  obtain ⟨hin, -, T, hT, hb⟩ := h
  have key {u : Site C.size} (hu : u ∈ C.bondCells hi b) :
      u ∈ siteNbhd (ℓ.componentInterior T 2) (3 * C.L ^ n) ∧
      (∀ w ∈ hole, chainWidth C n P.toOperationParams ≤ 2 * dinf u w) ∧
      u ∈ (C.pi n ℓ.ord_le).unionSites T := by
    obtain ⟨z', hz', hd'⟩ := stage_plateau hl hin hb hu
    exact stage_stencil (h𝒳 := h𝒳) (hL := hL) hT hz'
      (hd'.trans (Nat.le_mul_of_pos_left _ (by norm_num))) (by simp)
  obtain rfl : X = T := by
    by_contra hne
    exact disjoint_left.1 ((h𝒳 X hX).disjoint_unionSites (h𝒳 T hT) hne)
      (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hd (x := y) (by simp)).2.2 (key hy).2.2
  exact key hx

variable {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ ε : ℝ} {Vn : GField G (C.cellNum n)}

local notation "DX" => Label.componentSupport ℓ X
local notation "cX" => labelConfig h𝒳 hL 𝔫 R s hX 𝒵 U f
local notation "last" => IsSmallOld.lastStageData (h𝒳 X hX) hL 𝔫
  (Scales.complexAverages (CubeSystem.toScales C) U n)
  (boxPairReferenceAt ℓ P X 𝔫 (R X) s (BodyCentre.box 𝒵 X)
    (Scales.complexAverages (CubeSystem.toScales C) U n))
  (ComponentFields.box (f X)) (Data.toComplex (ComponentFields.old (f X)))

/-- The complex minimiser of stage zero has its prescribed averages on
the label layers in the supported interior of `X` (`def:label-data` (ii)). -/
theorem IsLabelCentreAt.labelConfig_average
    (hZ : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε Vn)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ rad)
    (hρ : Kd.Cd * (2 * P.aStar) ≤ rad) (hρ' : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad)
    (hd : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X) last ((f X).starForms ℓ X))
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X ∩ ℓ.supportPlus)) :
    C.complexAverages cX i b.1 b.2 = (args).labelData X i b.1 b.2 := by
  have hS := h𝒳 X hX
  have hb := hS.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hl
    (Scales.bondsWithin_mono inter_subset_left hI)
  have hc := (h𝔫.minimiserHyp_stageLocalSeq hS hL 0).hasCollar
  have hu := Scales.mem_bondsWithin.1
    (Scales.bondsWithin_mono (inter_subset_inter_right (componentInterior_subset X)) hI)
  have hcell := hc.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc i hi b hb hu.1 hu.2
  have hdata := hZ.data_eq
  rw [IsSmallOld.lastStageDataAt_eq] at hdata
  have hdef : (hS.stageLocalSeq hL 𝔫 0).IsMinimiserAtDefined 𝔫.cubeTest.hG DX 𝔫.cubeTest.a₀v
      (hS.stageCentre hL 𝔫 (𝒵.label X) 0) ((args).labelData X) := by
    simp only [DomainSeq.IsMinimiserAtDefined, pairArguments, dite_eq_left hX,
      IsSmallOld.stageCentre]
    rw [hS.piecewise_pairLabelData_toLayer hL 𝔫 hdata]
    exact hd.config 0 (P.oldOrder_le n)
  rw [hZ.labelConfig_eq_centredMinimiser (H₁ := H₁) (H₂ := H₂) (H₃ := H₃),
    ← hS.stageLocalSeq_zero hL 𝔫]
  have hr' := hZ.isRegularCentre.radius_eq
  have hb' := hZ.isRegularCentre.bound_eq
  exact (DomainSeq.exists_complexAverages_minimiserAt_eq
    𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L).choose_spec.2 rfl C.two_le_mT _
      𝔫.two_mul_L_le_mul_pow_eMc _ hc _ (hS.stageCentre hL 𝔫 (𝒵.label X) 0) ha ha'
      (Kd.B₆_nonneg.trans_eq hb'.symm) (hr'.trans_le hρ)
      ((congrArg₂ (· * ·) hb' hr').trans_le hρ') _ hdef i hi b hb hcell

local notation "pair₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫)
  hL Wp D₁ D₂ D₃ Z args
local notation "pair₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫)
  hL Wp D₂ D₃ Z args

/-- Cases (3) and (4) of `prop:third-configuration`. On the whole cut-off
support the third datum is the average of the actual `c_X^{(0)}[𝐔]`.
The same proof applies at `𝐔 = U` and `H₁ = H₂ = H₃ = 0`. -/
theorem thirdConfig_average_stage
    (hZ : h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε Vn)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ rad)
    (hρ : Kd.Cd * (2 * P.aStar) ≤ rad) (hρ' : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad)
    (hx : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X) last ((f X).starForms ℓ X))
    (hc : (loc).HasCollar supp) (ha₀ : 0 ≤ a) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc a rad)
    (hd : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp a Z₁
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 args D₁) H₁ pair₂))
    (hs : (𝔖₁).Y ⊆ supp) (hXY : X ⊆ Y₁)
    (hχ : ∀ y, χ X y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi) (ht : ∃ y ∈ C.bondCells hi b, χ X y ≠ 0) :
    C.complexAverages pair₁ i b.1 b.2 = C.complexAverages cX i b.1 b.2 := by
  have key {x} (hx : x ∈ C.bondCells hi b) : x ∈ ℓ.componentInterior X := by
    obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1
      (third_stage_cells (h𝒳 := h𝒳) (hL := hL) hX hl hχ ht hx).1
    refine mem_componentInterior_of_dinf_le hy ?_
    rw [dinf_comm]
    have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    exact hd.trans (Nat.mul_le_mul_right _ ((le_trans (by omega : 3 ≤ C.L) hM).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))))
  have hI := Scales.mem_bondsWithin.2
    ⟨key (C.centre_mem_bondCells_left hi b), key (C.centre_mem_bondCells_right hi b)⟩
  rw [thirdConfig_average_of_label (A := args) hc ha₀ hz hp hd hs hb hy hl,
    ChainCentre.pairLabelData, h𝒳.gluedLabelData_of_mem_componentInterior
      (mem_componentsIn.2 ⟨hX, unionSites_mono hXY⟩) (outside_old_field hy) hI]
  have hs' {x} (hi : x ∈ ℓ.componentInterior X) (hy : x ∈ (𝔖₁).Y) :
      x ∈ ℓ.componentInterior X ∩ ℓ.supportPlus :=
    mem_inter.2 ⟨hi, ℓ.componentSupport_subset_supportPlus X
      ((h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd (componentInterior_subset X hi)
        (k := 2) fun h ↦ (mem_sdiff.1 hy).2 (mem_chainNbhd.2 ⟨_, hX, h⟩))⟩
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hI
  obtain ⟨hy₁, hy₂⟩ := Scales.mem_bondsWithin.1 hy
  exact (hZ.labelConfig_average h𝔫 ha ha' hρ hρ' hx hl
    (Scales.mem_bondsWithin.2 ⟨hs' h₁ hy₁, hs' h₂ hy₂⟩)).symm

/-- The stage comparison of `prop:third-configuration` only reads the
frame on `Y'_0`, including when just one cell meets the cut-off. -/
theorem third_stageFrameSupport (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (hX : X ∈ 𝒳) (hm : P.depth + 2 ≤ C.R n)
    (hl : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hs : ∀ y, χ X y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (ht : ∃ y ∈ C.bondCells hi b, χ X y ≠ 0) :
    C.bondCells hi b ⊆ ℓ.stageFrameSupport P.toOperationParams 𝒳 X 0 := by
  intro x hx
  obtain ⟨hi, hf, -⟩ := third_stage_cells (h𝒳 := h𝒳) (hL := hL) hX hl hs ht hx
  exact mem_stageFrameSupport_of_far (hL := hL) hm hi hf 0

/-- The first output already supplies the box chart and the membership
of the outer averages needed for `prop:third-configuration` (ii). -/
theorem IsFirstOutput.hasThirdBoxData {Zr : MinimiserCentre G C.toScales}
    {K₁ τ₀ ς : ℝ} {B : FlowBase N C.toScales}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (out : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ 𝒵.box Zr Z Wp Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 args h₀ y₃ k₃)
    (hXY : X ⊆ Y₃)
    (hf : ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δ) :
    HasThirdBoxData h𝒳 hL 𝔫 args R s 𝒵.box X ϑ δ hX := by
  refine hasThirdBoxData_pairArguments (out.boxPair X hX hXY) ?_ hf
  intro c hc
  rw [sup_comm]
  exact out.areBoxFieldsDefined.average_mem X hX hXY c (Scales.mem_outerBonds.1 hc).1

end CoreLean.WilsonLoop.Label.AreSmallOld

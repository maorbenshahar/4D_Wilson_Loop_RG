module

public import CoreLean.WilsonLoop.Core.StageFrameCellsCutoff
public import CoreLean.WilsonLoop.Core.StageFrameCellsStars
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.AxialTransformUnique

/-!
# The average identities for two consecutive stages

## Main statements

* `IsLabelDataDefined.stage_average` recovers the data of every stage.
* `IsStageFramePair.stage_averages` gives the two identities used in the common rows.
* `IsStageFramePair.block_gauge` identifies the constant left factor of the gauged move.
* `StageCutoffGauges.linkData_of_parent` uses the configuration of the parent link.

## References

Core `lem:stage-frame` (b),(c), `def:label-data`, `prop:second-configuration`,
`eq:link-data`, `def:axial-gauge`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo LocalisedSetting SupportField SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hL : 28 ≤ C.L} {m : ℕ}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : Label.StageForms N C n P} {s : ℝ}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L eMc : ℕ} {K : MinimiserConstants G r L}

local notation "ord" => OperationParams.oldOrder P n
local notation "avgChart" => DomainSeq.exists_complexAverages_complexAxialMinimiser_eq
  𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "ρ" => Exists.choose avgChart

namespace Label.IsSmallOld

variable {hX : ℓ.IsSmallOld P X}

/-- Core `lem:stage-frame` (b). The average of the actual complex minimiser
is the prescribed datum on every layer bond with both ends in `X ∩ W⁺`.
The radius is independent of the stage and of the coupling. -/
theorem IsLabelDataDefined.stage_average (h : hX.IsLabelDataDefined hL 𝔫 Z W A)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ)
    (hm : ord + m ≤ n) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.stageDataBonds hL 𝔫 m i hi)
    (hs : b ∈ C.bondsWithin i hi (ℓ.componentSupport X)) :
    hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 =
      C.complexAverage i hi (hX.pairLabelConfig hL 𝔫 Z W A m) b.1 b.2 := by
  have hb := (mem_inter.1 hb).1
  obtain ⟨hx, hz⟩ := Scales.mem_bondsWithin.1 hs
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have hc := H.hasCollar.containsLayerBlocks H.two_mul_L_le i hi b hb hx hz
  have he := (Exists.choose_spec avgChart).2 rfl C.two_le_mT _ H.two_mul_L_le _ H.hasCollar _
    (hX.stageCentre hL 𝔫 Z m) ha ha' hB hr₀ hBρ (hX.pairLabelData hL 𝔫 Z W A m)
    (h.config m hm) i hi b hb hc
  rw [Scales.complexAverages_of_le _ hi] at he
  exact he.symm

/-- The simultaneous equalities in `lem:stage-frame` (b), with the same
smallness threshold at the current and the successor stage. -/
theorem IsStageFramePair.stage_averages (h : hX.IsStageFramePair hL 𝔫 Z W A m s)
    (hm : ord + m < n) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ) :
    ∀ l ∈ ({m, m + 1} : Finset ℕ), ∀ i hi, ∀ b ∈ hX.stageDataBonds hL 𝔫 l i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
      hX.pairLabelData hL 𝔫 Z W A l i b.1 b.2 =
        C.complexAverage i hi (hX.pairLabelConfig hL 𝔫 Z W A l) b.1 b.2 := by
  intro l hl i hi b hb
  have hl' : ord + l ≤ n := by
    simp only [mem_insert, mem_singleton] at hl
    omega
  exact h.current.stage_average h𝔫 ha ha' hB hr₀ hBρ hl' hb

end Label.IsSmallOld

namespace Label.AreSmallOld

open IsSmallOld StageFrameData

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hX : X ∈ 𝒳} {ν : FlowNumbers}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : StageFrameData G C.toScales E}
  {U : GField G C.size} {Q Qℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {c : E → Config N C.size} {p : E} {B : FlowBase N C.toScales}
  {θ : Site C.size → ℝ} {f : Form1 N C.size} {z g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ P X
local notation "current" => pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A m
local notation "nextCfg" => pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A (m + 1)
local notation "k₊" => StageFrameData.gauge T (Rₘ (m + 1)) p
local notation "src" => fun proof ↦ Label.stageFrameExponent ℓ P X 𝔫.cubeTest.r (ord + m) proof
  nextCfg (A m proof) k₊
local notation "corrected" => fun proof ↦ stageCutoffExponent h𝒳 hX hL 𝔫 m B θ f k₊ (src proof)
local notation "chart" => exists_stageTransition 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "ε" => Exists.choose chart
local notation "K₀" => Exists.choose (And.right (Exists.choose_spec chart))

/-- Core `lem:stage-frame` (b),(c). Use the true average maps of the two
minimisers, the successor's frame and the relative move on the component.
Only the two endpoint tests of each row enter from `StageCutoffGauges`.
The smallness test on the inner field is confined to the child support. -/
theorem StageCutoffGauges.linkData_of_parent
    (hg : h𝒳.StageCutoffGauges hX hL 𝔫 m B f z k₊ g)
    (h : (h𝒳 X hX).IsStageFramePair hL 𝔫 Z W A m s)
    (hm : ord + m < n) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hZ : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ)
    (hp : p ∈ Q) (hT : T.Ready (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ (m + 1))
      Q Qℝ Cl Cfl cg Cβ c) (hc : c p = nextCfg) (he : B.config = T.config p)
    (hrel : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord (ℓ.chainNbhd P 𝒳 2) θ)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y) {α β τ t : ℝ}
    (hU : restrict (Rₘ m).X U ∈ regularFields (Rₘ m).D (Rₘ m).X 𝔫.cubeTest.hG α)
    (hα : 0 ≤ α) (hα' : α ≤ ε)
    (hB : IsBaseRep (Rₘ m) 𝔫.cubeTest.hG β τ U.toConfig B.form B.config)
    (hτ : τ ≤ ε) (ht : 0 ≤ t) (ht' : t ≤ ε)
    (hmem : ∀ d ∈ bondsIn (Rₘ m).Y, stageInnerForm θ k₊ f d.1 d.2 ∈ G.lieC)
    (hsize : ∀ x ∈ (Rₘ m).Y, unitNorm U.toConfig (stageInnerForm θ k₊ f)
      ((Rₘ m).D.spacingAt x) x ≤ t) :
    h𝒳.StageCutoffCells hX hL 𝔫 m Z W A B θ f z k₊ g (corrected hm) (4 * K₀ * t) hm ∧
    (Rₘ m).IsStageLinkData n (Yₘ m) (stageLinkArgument B (stageInnerForm θ k₊ f)
      (stageOuterForm k₊ f) (corrected hm)) g (C.complexAverages current) := by
  have hcells := hg.stageCutoffCells (Z := Z) (W := W) (A := A) hm hθ hcol hU hα hα'
    hB hτ ht ht' hmem hsize
  have hh := hT.state.config p hp
  rw [hc, ← he] at hh
  exact ⟨hcells, hcells.isStageLinkData (h.stage_averages hm h𝔫 ha ha' hZ hr₀ hBρ) hrel
    (hh.mono (stageFrameSupport_mono (Nat.le_succ m)))
    (hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc)⟩

end Label.AreSmallOld

namespace DomainSeq

open Lattices SeqDom SequenceAverages RetainedGauge RetainedAdmissiblePair

/-- The two transport tests for the change of axial gauge in
`lem:stage-frame` (c), with a common threshold independent of the block. -/
theorem exists_stageBlockTransport (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ t > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (F : Form1 N S.size)
      (x : Site S.size),
      (∀ q ∈ plaquettesIn (D.blockSites (D.blockPoint x)),
        (plaqDev U q : ℝ) ≤ t * (S.spacing 0 / D.spacingAt x) ^ 2) →
      (∀ b ∈ bondsIn (D.blockSites (D.blockPoint x)), F b.1 b.2 ∈ G.lieC ∧
        D.spacingAt x * ‖F b.1 b.2‖ ≤ t) →
      (∀ j < (D.blockPoint x).val.1, BlockTransportChart D.toSeqDom .mean (D.blockPoint x) j
        (averaged D.toSeqDom
          ((moveC U.toConfig ((S.spacing 0 : ℂ) • F)).cast D.size_eq_N0) j)) ∧
      ∀ y ∈ D.blockSites (D.blockPoint x), ∀ X, ‖Ad (D.moveGauge F U.toConfig y) X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨a, ha, H⟩ := exists_moveChartAt G L
  obtain ⟨b, c, hb, hc, H'⟩ := exists_norm_moveGauge_sub_one_le G L
  let t := min a (min b (1 / 4 / c))
  have ht : 0 < t := by unfold t; positivity
  have hta : t ≤ a := min_le_left ..
  have htb : t ≤ b := (min_le_right ..).trans (min_le_left ..)
  refine ⟨t, ht, ?_⟩
  intro S hS e he R _ D U F x hU hF
  let p := D.blockPoint x
  have hx : x ∈ D.blockSites p := D.mem_blockSites_blockPoint x
  have hs := sc_eq_of_mem_blockSites hx
  rw [spacingAt, hs] at hU hF
  constructor
  · have h := H hS D U F 0 p.val.1 p.2.1 (D.bptSite p) x hx hs
      (fun q hq ↦ (hU q hq).trans (by gcongr))
      (fun l hl ↦ ⟨(hF l hl).1, (hF l hl).2.trans hta⟩) (fun _ _ ↦ by simpa using ha.le)
    exact fun j hj ↦ (h j hj).2.2.2.1
  intro y hy X
  have hm := H' hS D U F t t ht.le htb ht.le htb p.val.1 p.2.1 (D.bptSite p)
    y hy (sc_eq_of_mem_blockSites hy) hU hF
  have hsm : c * t ≤ 1 / 4 := (le_div_iff₀' hc).1 ((min_le_right ..).trans (min_le_right ..))
  simpa using (norm_Ad_mul_le_two (hm.trans hsm) G.carrier.one_mem X).1

end DomainSeq

namespace Label.IsSmallOld

open Lattices DomainSeq RetainedGaugedBound

variable {hX : ℓ.IsSmallOld P X}
private theorem block_subset_or_eq {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {T : Finset (Site S.size)}
    (hT : D.Ω 1 ⊆ T) {x y} (hy : y ∈ D.blockSites (D.blockPoint x)) :
    D.blockSites (D.blockPoint x) ⊆ T ∨ y = x := by
  have sub (i) (hi : i ≤ S.k) (e : i = (D.blockPoint x).val.1) :
      (S.cells i hi).sites ((S.cells i hi).cubeOf x) = D.blockSites (D.blockPoint x) := by
    subst i
    rw [CubeGrid.mem_sites.1 (D.mem_blockSites_blockPoint x)]
    rfl
  have eq := sub _ (D.toDomSeq.sc_le x) (sc_eq_of_mem_blockSites (D.mem_blockSites_blockPoint x))
  rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h₀ | hpos
  · right
    rw [← eq] at hy
    have key : ∀ i (hi : i ≤ S.k), i = 0 →
        y ∈ (S.cells i hi).sites ((S.cells i hi).cubeOf x) → y = x := by
      rintro i hi rfl h
      rw [← S.centre_cubeOf_zero y, ← S.centre_cubeOf_zero x, CubeGrid.mem_sites.1 h]
    exact key _ _ h₀ hy
  · left
    rw [← eq]
    exact isBlockUnion_of_Ω_one_subset hT x (hT (D.Ω_anti hpos (D.toDomSeq.mem_sc x)))

local notation "D" => IsSmallOld.stageLocalSeq hX hL 𝔫 m
local notation "Y" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "c₊" => pairLabelConfig hX hL 𝔫 Z W A (m + 1)
local notation "rows" => fun a ↦ hX.stageRows hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W a m)
local notation "U" => Z.field m
local notation "V" => hX.realLabelData hL 𝔫 Z.data Z.coord m
local notation "H" => DomainSeq.backgroundForm D 𝔫.cubeTest.hG
  (Label.componentSupport ℓ X) V U Z.radius Z.bound
local notation "field₀" => DomainSeq.linkDifferenceForm D (GField.toConfig U)
  (H ((rows) A)) (H ((rows) (omitStage A m)))
local notation "gauge₀" => DomainSeq.linkGauge D (GField.toConfig U)
  (H ((rows) A)) (H ((rows) (omitStage A m)))
local notation "zₘ" => (gauge₀) * (DomainSeq.moveGauge D field₀ c₊)⁻¹
local notation "t₀" => Exists.choose (exists_stageBlockTransport G C.L)

/-- In `lem:stage-frame` (c) the gauge of the *raw* exponential move
is the ratio of the two old gauging transformations. Removing the gauge
of the new move gives the block constant. This applies to the current
and omitted chart on the block of every site of the component. -/
theorem IsStageFramePair.block_gauge (h : hX.IsStageFramePair hL 𝔫 Z W A m s)
    (hm : ord + m < n) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hZ : (D).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG (ℓ.componentSupport X)
      𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (hX.stageCentre hL 𝔫 Z m))
    (ha : 0 ≤ 𝔫.cubeTest.a₀v) (ha' : 𝔫.cubeTest.a₀v ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hpl : 𝔫.cubeTest.a₀v ≤ t₀) (hb : 0 ≤ Z.bound)
    (hsm : Z.bound * Z.radius ≤ min t₀ (1 / 256)) :
    EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
      ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) ∧
    EqOnBondsIn Y (hX.pairLabelConfig hL 𝔫 Z W A m)
      (((D).gaugedMove field₀ c₊).gauge zₘ) ∧
    ∀ x ∈ Y,
      ∀ y ∈ (D).blockSites ((D).blockPoint x), (zₘ) y = (zₘ) x := by
  let F := H ((rows) A)
  let J := H ((rows) (omitStage A m))
  have hsmall {a} (ha : hX.IsLabelDataDefined hL 𝔫 Z W a) (μ) (x) :
      H ((rows) a) μ x ∈ G.lieC ∧
      (D).spacingAt x * ‖H ((rows) a) μ x‖ ≤ Z.bound * Z.radius := by
    have hdef := ha.config m hm.le
    have hr := hdef.layerRows_mem
    have hsc := (D).mem_toDomSeq_Ω.1 ((D).toDomSeq.mem_sc x)
    exact ⟨hdef.isSupportBackgroundBase.complexAxialForm_mem_lieC hr _ _,
      hdef.isSupportBackgroundBase.mul_norm_complexAxialForm_le hr
        (mul_le_mul_of_nonneg_left hr.2 hb)
        ((D).spacing_le_vectorBlockSpacing ((D).toDomSeq.sc_le x) (by simpa using hsc)) μ⟩
  have hfine {a} (ha : hX.IsLabelDataDefined hL 𝔫 Z W a) (μ x) :
      C.spacing 0 * ‖H ((rows) a) μ x‖ ≤ 1 / 256 :=
    (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      ((hsmall ha μ x).2.trans (le_min_iff.mp hsm).2)
  have he : EqOnBondsIn Y ((D).gaugedMove F (U).toConfig)
      ((expMul (C.spacing 0 : ℂ) field₀ c₊).gauge gauge₀) := by
    rw [(D).gaugedMove_eq_gauge_linkDifferenceForm (hfine h.current) (hfine h.omitted)]
    intro b hby
    have e : (D).gaugedMove (H ((rows) (omitStage A m))) (U).toConfig b.1 b.2 =
        c₊ b.1 b.2 := h.succ b hby
    simp only [Config.gauge, expMul, e, DomainSeq.linkGauge]
  have hraw : moveC c₊ ((C.spacing 0 : ℂ) • field₀) = expMul (C.spacing 0 : ℂ) field₀ c₊ := by
    funext μ y
    simp only [moveC, expMul, Pi.smul_apply, mul_smul]
  refine ⟨he, ?_, ?_⟩
  · rw [gaugedMove_eq_gauge, hraw, Config.gauge_gauge, inv_mul_cancel_right]
    exact he
  intro x _ y hy
  let p := (D).blockPoint x
  have hx := (D).mem_blockSites_blockPoint x
  have hsc := sc_eq_of_mem_blockSites hx
  have hM := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  rcases block_subset_or_eq hM.hasCollar.Ω_one_subset hy with hsub | rfl
  swap
  · rfl
  have hreg := (hM.toMinimiserUniquenessHyp.isMinimal_axialMinimiser
    (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) hZ.isRegularData).1.1
  rw [← hZ.restrict_field] at hreg
  have hdev := hM.hasCollar.plaqDev_le_of_mem_regularFields hreg p.2.1 hx hsc
  have ht {a} (ha : hX.IsLabelDataDefined hL 𝔫 Z W a) :=
    (exists_stageBlockTransport G C.L).choose_spec.2 rfl (D) U (H ((rows) a)) x
      (fun q hq ↦ (hdev q hq).trans (by rw [spacingAt, hsc]; gcongr))
      (fun b hb ↦ ⟨(hsmall ha b.1 b.2).1, by
        have hsc' := sc_eq_of_mem_blockSites (mem_bondsIn.1 hb).1
        have hs := (hsmall ha b.1 b.2).2.trans (le_min_iff.mp hsm).1
        rwa [spacingAt, hsc', ← hsc] at hs⟩)
  have hax : AxialOnBlock (D).toSeqDom p ((U).toConfig.cast (D).size_eq_N0) :=
    hZ.axialOnBlock hM.toMinimiserUniquenessHyp hM.hasCollar.Ω_one_subset ha ha' hsub
  have hfollow (B : Form1 N C.size) : (D).FollowsChains p
      (moveC (U).toConfig ((C.spacing 0 : ℂ) • B)) ((D).moveGauge B (U).toConfig) := by
    rw [moveGauge_eq_relativeGauge]
    exact followsChains_relativeGauge hax
  have haxNext : AxialOnBlock (D).toSeqDom p ((c₊).cast (D).size_eq_N0) := by
    have h₁ := (axialOnBlock_gauge_iff (ht h.omitted).1 (ht h.omitted).2).2 (hfollow J)
    rw [← gaugedMove_eq_gauge] at h₁
    exact axialOnBlock_congr h₁
      (agreesOnDeterminingBlock_cast (h.succ.mono (hsub.trans inter_subset_left)))
  have h₂ := (hfollow F).gauge (ht h.current).1 (ht h.omitted).2
  have he' : EqOnBondsIn ((D).blockSites p)
      ((moveC (U).toConfig ((C.spacing 0 : ℂ) • F)).gauge ((D).moveGauge J (U).toConfig))
      (moveC c₊ ((C.spacing 0 : ℂ) • field₀)) := by
    have h' := he.gauge (u := (gauge₀)⁻¹) (v := (gauge₀)⁻¹) (fun _ _ ↦ rfl)
    rw [gaugedMove_eq_gauge, Config.gauge_gauge, Config.gauge_gauge, inv_mul_cancel,
      Config.gauge_one, DomainSeq.linkGauge, mul_inv_rev, inv_inv, inv_mul_cancel_right] at h'
    rw [hraw]
    exact h'.mono (hsub.trans inter_subset_left)
  have h₃ := h₂.congr_config he'
  have h₄ : (D).FollowsChains p (moveC c₊ ((C.spacing 0 : ℂ) • field₀))
      ((D).moveGauge field₀ c₊) := by
    rw [moveGauge_eq_relativeGauge]
    exact followsChains_relativeGauge haxNext
  exact h₃.mul_inv_eq h₄ hy hx

end Label.IsSmallOld

end CoreLean.WilsonLoop

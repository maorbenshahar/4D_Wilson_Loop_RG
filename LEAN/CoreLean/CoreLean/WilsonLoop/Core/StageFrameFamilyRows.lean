module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyNumbers

/-!
# The source and the corrected rows of one stage

## Main statements

`StageFrameCharges.rows_of_parent` supplies the source, the two endpoint
factors and the shared cell equation with the charges of the actual family.
It uses analyticity of the parent gauge and of the cutoff on their respective
domains. The child is not yet assumed ready.

## References

Core `lem:stage-frame` (b)–(d), `lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StageFrameCharges

open Label Label.IsSmallOld Label.AreSmallOld Blocks LocalisedSetting SmallFieldBlocks
  StageFrameData SupportField RetainedVariational SequenceIndex AverageHolo DomainSeq RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ν : FlowNumbers} {Cl Cfl cg d ρ : ℝ} {Kd : BackgroundFieldNumbers}
  {M : ℕ → StageLinkPlan G C.toScales} {D : StageFrameData G C.toScales E}
  {s b δ : ℕ → ℝ} {Q Qℝ : Set E} {Cβ : ℝ → ℝ} {U : GField G C.size} {σ : ℝ}
  {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → Label.StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {m : ℕ}

local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "charges" => StageFrameCharges 𝔫.cubeTest.hr 𝔫.cubeTest.hG Kd ord
  (OperationParams.depth (ROperationParams.toOperationParams P)) n M D s b (fun i ↦ δ i + ρ)
  ν Cl Cfl cg d
local notation "budget" => stageBudget P.depth s (StageFrameData.τ D)
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s (StageFrameData.τ D) D
local notation "flowAt" => fun i ↦ stageFlowSize Cl
  (StageFrameData.a (T i) + StageFrameData.b (T i))
local notation "δ₂" => BackgroundFieldNumbers.δ₂ Kd
local notation "err" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "out" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.M * C.R n : ℝ))

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "sites" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫
local notation "cfg" => fun i q ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W q) (A q) i
local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun q ↦ omitStage (A q) i) i
local notation "f" => fun i q ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "z" => fun i q ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "κ" => fun i q ↦ StageFrameData.gauge (T i) (Rₘ i) q
local notation "width" => 6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "paste" => fun i p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) p) (f i p) (z i p) (κ (i + 1) p)
local notation "src" => fun i p h ↦ Label.stageFrameExponent ℓ P.toOperationParams X
  𝔫.cubeTest.r (ord + i) h (cfg (i + 1) p) (A p i h) (κ (i + 1) p)
local notation "ready" => fun i (L : StageFrameData G C.toScales E) ↦
  StageFrameData.Ready (Rₘ i) L 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (cfg i)
local notation "keeps" => fun i p ↦ StageHoleFrame h𝒳 hL 𝔫 hX i U
  (cfg i p) (κ i p) (budget i) (6 * budget i)
local notation "strip" => fun i p y j ↦
  unitNorm (cfg (i + 1) p) (f i p) (DomainSeq.spacingAt (seq i) y) y +
  ChainFar.gaugeError (z i p y) ≤ b i * Real.exp (-(δ₂ / 4) * j)

/-- All the row tests at a single ordinary step of `lem:stage-frame`. -/
theorem rows_of_parent (H : charges) (hm : m < P.depth)
    (h : ready (m + 1) (T (m + 1)))
    (hh : ∀ p ∈ Q, keeps (m + 1) p)
    (hres : ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧
      (Rₘ (m + 1)).HasStageRestriction n (Yₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν u v
        ((T (m + 1)).a + (T (m + 1)).b) U ((T (m + 1)).argument p) (cfg (m + 1) p)
          ((T (m + 1)).transform p))
    (hpair : ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (hrows : ∀ p ∈ Qℝ,
      ∀ F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P.toOperationParams)),
        (h𝒳 X hX).stageRows hL 𝔫 Z m ((h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) F m) ∈
          rowPolydisc G _ Z.radius)
    (hW : ∀ i hi, ∀ d ∈ (seq P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ j hj, AnalyticOnNhd ℂ (fun p ↦ A p j hj) Q)
    (hδ : ∀ j : ord + m < n, ‖Z.coord.toForms m j‖ ≤ δ m)
    (hρ : ∀ p ∈ Q, ∀ j : ord + m < n, ‖A p m j - Z.coord.toForms m j‖ ≤ ρ)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : IsReferenceField (Rₘ m) 𝔫.cubeTest.hG (T m).maps.refConst (restrict (Rₘ m).X U))
    (hbase : ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hlink : ∀ p ∈ Q, ∃ g F ϑ, (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑ
      (restrict (Rₘ m).X U) g F ∧
        ∀ x ∈ (Rₘ m).Y, (paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified)
    (hf : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ j,
      StageStrip ℓ P.toOperationParams X m y j → strip m p y j)
    (hk : ∀ x, AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p x ∈ G.carrier)
    (hana : ∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie)
    (hpaste : ∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (paste m p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, paste m p x ∈ G.carrier) :
    (∀ p ∈ Q, ∀ j : ord + m < n, (Rₘ m).IsLinkExponent G (src m p j) (M m).source) ∧
    (∀ p ∈ Q, ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x →
      IsThirdRowFactor G (M m).correction ((paste m p x)⁻¹ * κ (m + 1) p x)) ∧
    (∀ i hi, ∀ c ∈ (Rₘ m).D'.layerBonds i hi, c ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i c.1 c.2) Q ∧
      ∀ p ∈ Qℝ, (T m).exponent p i c.1 c.2 ∈ G.lie) ∧
    ∀ p ∈ Q, ∀ j : ord + m < n,
      h𝒳.StageSharedCells hX hL 𝔫 m ((T m).base p) θ (f m p) (κ (m + 1) p) (paste m p)
        (src m p j) ((T m).exponent p) (68 * (M m).correction) := by
  have hj := stage_order_lt hm (h𝒳 X hX)
  obtain ⟨_, _, _, _, he, hr⟩ := H.ordinary (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Z := Z)
    (W := W) (A := A) (θ := θ) hm
  obtain ⟨_, _, _, hfl, _⟩ := H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL) (Z := Z)
    (W := W) (A := A) (θ := θ) h.link_nonneg (show m + 1 ≤ P.depth from hm)
  have hflow := hfl.trans (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16)
  have hinner (p) (hp : p ∈ Q) := H.inner hm h hp (hres p hp).choose_spec.choose_spec.2
    (hres p hp).choose_spec.choose_spec.1 (hh p hp) hθ (hf p hp)
  have hcost := hr.cost
  have hends := hr.ends
  rw [← he] at hcost hends
  obtain ⟨hs, hs'⟩ := stageFrameFamily_source (M := M) hj h hpair hrows hW hA
    (hδ hj) (fun p hp ↦ hρ p hp hj) hr.source.1 hr.source.2 hres hflow (fun x _ ↦ hk x)
  obtain ⟨hx, hy, hz, hw⟩ := hends
  obtain ⟨ha, han⟩ := stageFrameFamily_rows (M := M) hm h H.clearance hθ hcol href hbase
    hcost hinner hres hflow hlink hf (le_add_of_nonneg_left hr.strips.2.1)
    (le_add_of_nonneg_right hr.strips.2.2.1) hx hy hz hw (fun x _ ↦ hk x) hana hpaste hs'
  refine ⟨fun p hp _ ↦ hs p hp, ha, han, ?_⟩
  intro p hp j
  obtain ⟨t, ht, ht', _, hKt, hunit⟩ := hinner p hp
  obtain ⟨hα, hα', _, hτ, hη, hlog, _⟩ := hcost
  have hrep := (hbase p hp).isBaseRep.congr
    (eqOnBondsIn_toConfig_extend_restrict (Rₘ m).X U 1) (.refl _ _)
  have hcells := stageSharedCells (Z := Z) (W := W p) (A := A p) («f» := f m p)
    («z» := z m p) (k := κ (m + 1) p) j H.clearance hθ hcol href.mem_regularFields
    hα hα' hrep hτ ht ht' hKt hη hlog (fun d hd ↦ by
      obtain ⟨hk', hf', hre⟩ := hana d (bondsIn_mono (Rₘ m).Y_subset_X hd)
      exact ((stageForms_analytic_real h.inputs.toHasRealPoints 𝔫.cubeTest.hG θ hk' hf' hre).2.2
        p hp).1) hunit (fun _ _ _ _ _ _ x _ hx ↦ ha p hp x hx)
  dsimp only at hcells ⊢
  rw [stageFrameFamily_step hm] at hcells ⊢
  exact hcells

end CoreLean.WilsonLoop.StageFrameCharges

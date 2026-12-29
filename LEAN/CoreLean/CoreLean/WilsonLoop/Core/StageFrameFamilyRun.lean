module

public import CoreLean.WilsonLoop.Core.StageFrameSharedRun
public import CoreLean.WilsonLoop.Core.StageFrameReadyStage

/-!
# Recursion for the stage frame

## Main statements

* `stageFrameFamily` computes the ordinary links down from the last link.
* `stageFrameFamily_run_of_linkMomentBound` uses the two-move bound on the support.
* `stageFrameFamily_run_of_form_control` uses the full collar estimate
  through the downward induction from the initial link.
* `stageFrameFamily_run` validates this recursion for the given local estimates.

## Implementation notes

Use one chart twice, omitting the current field the second time. The base
gauge is the normalisation of the preceding flow gauge. Off the support
solve the link formula for the input transformation, so the output gauge
is the product of the relative gauge and the preceding output gauge.

## References

Core `lem:stage-frame` (a)–(d), `eq:link`, `eq:link-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting SmallFieldBlocks StageFrameData SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {E : Type} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P.toOperationParams} {m : ℕ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "cfg" => fun i p ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W p) (A p) i
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫

/-- The maps of the link and four scalar allowances. These are specified
before the recursion, independently of the point of the analytic family. -/
structure StageLinkPlan (G : GaugeGroup N) (S : Scales) where
  maps : LinkMaps N S G
  γ : ℝ
  a : ℝ
  source : ℝ
  correction : ℝ

variable [NeZero N] [CompactSpace G.carrier]

variable (h𝒳 hX hL 𝔫 Z W A m) in
/-- The background field in the real chart of stage `m`. -/
def stagePairForm (p : E) : Form1 N C.size :=
  (seq m).backgroundForm 𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites X)
    ((h𝒳 X hX).realLabelData hL 𝔫 Z.data Z.coord m) (Z.field m) Z.radius Z.bound
    ((h𝒳 X hX).stageRows hL 𝔫 Z m ((h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) (A p) m))

local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun p ↦ omitStage (A p) i) i
local notation "f" => fun i p ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i p) (omitAt i p)
local notation "z" => fun i p ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i p) (omitAt i p)

variable {θ : Site C.size → ℝ} {M : ℕ → StageLinkPlan G C.toScales}
  {s : ℕ → ℝ} {τ : ℝ} {D L : StageFrameData G C.toScales E}

variable (h𝒳 hX hL 𝔫 m D) in
/-- The candidate in (a), with the gauge of `lem:frame-base` normalised
at the child determining points. -/
def stageChildBase (p : E) : FlowBase N C.toScales :=
  ⟨D.config p, movedForm (C.spacing 0) (D.field p) (D.base p).form,
    (Rₘ m).D'.centreGauge (D.maps.eval D.τ (D.a + D.b) (D.argument p)).gauge⁻¹⟩

/-- The ordinary stage has a source field at order strictly below the label. -/
theorem stage_order_lt (hm : m < P.depth) (h : ℓ.IsSmallOld P.toOperationParams X) :
    ord + m < n := by
  have := h.isActive.depth_lt
  unfold OperationParams.oldOrder
  omega

local notation "budget" => stageBudget P.depth s τ
local notation "src" => fun i p h k ↦ Label.stageFrameExponent ℓ P.toOperationParams X
  𝔫.cubeTest.r (ord + i) h (cfg (i + 1) p) (A p i h) k

variable (h𝒳 hX hL 𝔫 Z W A θ M s τ) in
/-- A single ordinary stage of (b)–(d). The continuation is the formula of
`Ready.exists_gauge_extension`, here used before verifying readiness. -/
def stageChild (m : ℕ) (hm : m < P.depth) (D : StageFrameData G C.toScales E) :
    StageFrameData G C.toScales E :=
  let k := D.gauge (Rₘ (m + 1))
  let B := stageChildBase h𝒳 hX hL 𝔫 m D
  let g := fun p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 m (B p) (f m p) (z m p) (k p)
  let T : StageFrameData G C.toScales E := {
    maps := (M m).maps
    base := B
    inner := fun p ↦ stageInnerForm θ (k p) (f m p)
    outer := fun p ↦ stageOuterForm (k p) (f m p)
    exponent := fun p ↦ stageSharedExponent h𝒳 hX hL 𝔫 m (B p) θ (f m p) (k p) (g p)
      (src m p (stage_order_lt hm (h𝒳 X hX)) (k p))
    transform := g
    τ := budget (m + 1)
    γ := (M m).γ
    a := (M m).a
    b := max (M m).source (68 * (M m).correction) }
  {T with transform := fun p x ↦ if x ∈ (Rₘ m).Y then g p x else
    (z m p x * k p x) * (T.maps.eval T.τ (T.a + T.b) (T.argument p)).gauge x *
      (T.maps.factor (T.argument p) x)⁻¹}

local notation "child" => stageChild h𝒳 hX hL 𝔫 Z W A θ M s τ

variable (h𝒳 hX hL 𝔫 Z W A θ M s τ L) in
/-- The recursion of Core `lem:stage-frame`, starting at the special
link at depth. Values above depth are unused. -/
def stageFrameFamily (m : ℕ) : StageFrameData G C.toScales E :=
  if h : m ≤ P.depth then
    Nat.decreasingInduction (motive := fun _ _ ↦ StageFrameData G C.toScales E) child L h
  else L

local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s τ L
local notation "κ" => fun i p ↦ StageFrameData.gauge (T i) (Rₘ i) p

/-- Initial condition for the downward recursion. -/
theorem stageFrameFamily_depth : T P.depth = L := by
  rw [stageFrameFamily, dite_eq_left le_rfl, Nat.decreasingInduction_self]

/-- Ordinary step of the downward recursion. -/
theorem stageFrameFamily_step (hm : m < P.depth) :
    T m = child m hm (T (m + 1)) := by
  rw [stageFrameFamily, dite_eq_left hm.le,
    stageFrameFamily, dite_eq_left (show m + 1 ≤ P.depth from hm)]
  exact Nat.decreasingInduction_succ_left _ _ hm hm.le


local notation "paste" => fun i p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) p) (f i p) (z i p) (κ (i + 1) p)

/-- On the support the transformation is the cutoff gauge, including
at the shared endpoints. -/
theorem stageFrameFamily_transform (hm : m < P.depth) (p : E) {x : Site C.size}
    (hx : x ∈ (Rₘ m).Y) : (T m).transform p x = paste m p x := by
  dsimp only
  rw [stageFrameFamily_step hm]
  exact ite_eq_left hx

/-- On the deleted side the output, rather than the transformation
of the data, has the prescribed value of (c). -/
theorem stageFrameFamily_gauge (hm : m < P.depth) (hc : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (p : E) {x : Site C.size} (hx : x ∉ (Rₘ m).Y) :
    κ m p x = z m p x * κ (m + 1) p x := by
  have hsc := Nat.le_zero.1 (DomainSeq.sc_le_of_notMem (D := (Rₘ m).D') (x := x)
    fun ho ↦ hx (hc.Ω_one_subset ho))
  have hbc := (mem_detB_iff_bc_eq (Rₘ m).D'.toDomSeq x).1
    (mem_detB_of_sc_eq_zero _ hsc)
  dsimp only
  rw [stageFrameFamily_step hm]
  simp only [StageFrameData.gauge, linkGauge, hbc]
  let B := child m hm (T (m + 1))
  have he : B.transform p x = (z m p x * κ (m + 1) p x) *
      (B.maps.eval B.τ (B.a + B.b) (B.argument p)).gauge x *
      (B.maps.factor (B.argument p) x)⁻¹ := ite_eq_right hx
  rw [he, inv_mul_cancel_right]
  exact mul_inv_cancel_right _ _


open RetainedVariational SequenceIndex AverageHolo DomainSeq RetainedGauge

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : FlowNumbers}
  {Cl Cfl cg ϑ : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {W₂ : E → Config N C.size} {b : ℕ → ℝ}
  {r a σ ε : ℝ} {l eMc : ℕ} {K : MinimiserConstants G r l} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

local notation "δ₂" => BackgroundFieldNumbers.δ₂ Kd
local notation "ρ" => Exists.choose (DomainSeq.exists_complexAverages_complexAxialMinimiser_eq
  𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
local notation "realRows" => fun i ↦ realLabelData (h𝒳 X hX) hL 𝔫 Z.data Z.coord i
local notation "sites" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "centre" => fun i ↦ MinimiserCentre.restrictedCentre
  (stageCentre (h𝒳 X hX) hL 𝔫 Z i) 𝔫.cubeTest.hr sites Kd ε
local notation "flow" => fun i ↦ stageFlowSize Cl (StageFrameData.a (T i) + StageFrameData.b (T i))
local notation "edge" => fun i ↦ Real.exp (ν.rate * (4 * C.L)) * (flow i)

local notation "err" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "out" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.M * C.R n : ℝ))
local notation "isReady" => fun i (D : StageFrameData G C.toScales E) ↦
  D.Ready (Rₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (cfg i)
local notation "keeps" => fun i p ↦
  StageHoleFrame h𝒳 hL 𝔫 hX i U (cfg i p) (κ i p) (budget i) (6 * budget i)

local notation "chart" => IsThirdRowComparison.exists_stage_average 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "cut" => Exists.choose chart
local notation "rowConst" => Exists.choose (And.right (Exists.choose_spec chart))
local notation "restriction" => HasSupportMovedMinimiser.exists_stageFrameRestriction

local notation "width" => 6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n

/-- The moment hypothesis of `stageFrameFamily_run_of_linkMomentBound` for all ordinary
links at once. The restriction budget in `lem:stage-frame` (b) pays for regularity
at the original support in (c). The comparison constants are supplied by
`MinimiserConstants.eventually_exists_hasSupportFieldDifferenceDecay`. -/
theorem stageFrameFamily_linkMomentBound
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : 0 ≤ a) (haε : (restriction hS hK hMc).choose_spec.choose * a ≤ ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hd : HasSupportFieldDifferenceDecay K hr hG Kd Kd.B₆) :
    ∀ i < P.depth, (seq i).HasLinkMomentBound 𝔫.cubeTest.hG sites
      (realRows i) (Z.field i) Z.radius Kd := by
  have hA := (restriction hS hK hMc).choose_spec.choose_spec.2.1
  have hle := (le_mul_of_one_le_left ha hA).trans haε
  exact fun i hi ↦ hd.hasLinkMomentBound_stage le_rfl hS hMc h𝔫 ha
    ((mul_le_mul_of_nonneg_left hle Kd.Cd'_pos.le).trans hε) hZ i
    (stage_order_lt hi (h𝒳 X hX)).le

/-- The recursion of `lem:stage-frame` (a)–(d), with the fine bond
bounds obtained from the initial link. The second option uses the same
affine budget as on the one-site thickening.
Use `stageFrameFamily_linkMomentBound`
for the moment test when only the smaller inner chart is available. -/
theorem stageFrameFamily_run_of_linkMomentBound
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (hac : a ≤ (restriction hS hK hMc).choose) (haK : a ≤ K.a₁v)
    (hσ : 0 ≤ σ) (hσc : σ ≤ (restriction hS hK hMc).choose) (hσr : σ ≤ Z.radius)
    (haε : (restriction hS hK hMc).choose_spec.choose * a ≤ ε)
    (hσε : (restriction hS hK hMc).choose_spec.choose * σ ≤ Kd.Cd * ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hpair : ∀ m < P.depth, ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v) (ha₀' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ)
    (hσ' : σ ≤ 1 / 9)
    (hpl : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hR₁ : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hmoment : ∀ i < P.depth, (seq i).HasLinkMomentBound 𝔫.cubeTest.hG sites
      (realRows i) (Z.field i) Z.radius Kd)
    (hcoord : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n, ∃ d : ℝ,
      2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A p m h‖ ≤ d ∧ d ≤ 1 / 16 ∧
      32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
        (8 * summationC1 C.L (1 / 2) δ₂ * Real.exp δ₂) * (48 * d) ≤ b m)
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hR : P.depth + 2 ≤ C.R n)
    (hN : isReady P.depth L) (hinit : ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U
      (cfg P.depth p) (L.gauge (Rₘ P.depth) p) (budget P.depth) (6 * budget P.depth))
    (hlast : ∀ p ∈ Q, (L.base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        (L.a + L.b) U (L.argument p)
        (cfg P.depth p) (L.transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (ht : 0 ≤ τ) (hs : ∀ i ≤ P.depth, 0 ≤ s i)
    (hsum : ∑ i ∈ range (P.depth + 1), s i ≤ 1)
    (hτ : L.τ = budget (P.depth + 1))
    (hpay : ∀ i ≤ P.depth, Cfl * flow i ≤ s i ∧ 192 * edge i ≤ s i)
    (hflow : ∀ i ≤ P.depth, 2 * (|cg| * flow i) + (T i).γ ≤ 1 / 16)
    (hb : ∀ m < P.depth, 0 ≤ b m ∧ err m ≤ s m ∧ 6 * err m + 3 * out m ≤ (T m).a)
    (hcontrol : (∀ m < P.depth, ∀ p ∈ Q,
        (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p)) ∨
      (∀ p ∈ Q, h𝒳.StageBondBounds hX hL 𝔫 P.depth L p (budget P.depth)) ∧
      Real.exp 1 * (τ + ∑ i ∈ range (P.depth + 1), s i) ≤ 1 / 2048 ∧
      (∀ i ≤ P.depth, (Rₘ i).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ i) (T i).maps.cutoff))
    (hana : ∀ m < P.depth, ∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie)
    (hsource : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n,
      (Rₘ m).IsLinkExponent G (src m p h (κ (m + 1) p)) (M m).source)
    (hcost : ∀ m < P.depth, (T m).maps.refConst ≤ cut ∧ (T m).τ ≤ cut ∧
      (M m).correction ≤ 1 / 32 ∧ 34 * (M m).correction ≤ (exists_bondRows_mem_lieC G).choose)
    (hinner : ∀ m < P.depth, ∀ p ∈ Q, ∃ t, 0 ≤ t ∧ t ≤ cut ∧ rowConst * t ≤ (M m).correction ∧
      ∀ x ∈ (Rₘ m).Y, unitNorm U.toConfig (stageInnerForm θ (κ (m + 1) p) (f m p))
        ((Rₘ m).D.spacingAt x) x ≤ t)
    (hadded : ∀ m < P.depth, ∀ p ∈ Q, ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x →
      IsThirdRowFactor G (M m).correction ((paste m p x)⁻¹ * κ (m + 1) p x))
    (hanRows : ∀ m < P.depth, ∀ i hi, ∀ d ∈ (Rₘ m).D'.layerBonds i hi,
      d ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, (T m).exponent p i d.1 d.2 ∈ G.lie)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hform : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ (m + 1)).Y,
      unitNorm U.toConfig ((T m).base p).form ((Rₘ (m + 1)).D.spacingAt x) x ≤
        (T (m + 1)).nextForm Cl Cfl)
    (hgauge : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y,
      ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ)
    (hreal : ∀ m < P.depth, ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, ((T m).base p).gauge x ∈ G.carrier)
    (hcol : ∀ m < P.depth, (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : ∀ m < P.depth, IsReferenceField (Rₘ m) 𝔫.cubeTest.hG
      (T m).maps.refConst (restrict (Rₘ m).X U))
    (hcentre : ∀ m < P.depth, 0 ≤ (T m).maps.centre.bound ∧
      (T m).maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L ∧
      (T m).maps.centre.bound * (T m).maps.centre.radius ≤
        stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    {δ : ℝ}
    (hδ : δ = (Ready.exists_ready_step 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L hl hfl hϑ).choose)
    (hsmall : Real.exp 1 * (τ + ∑ i ∈ range (P.depth + 1), s i) ≤ min δ (1 / 192))
    (hsizes : ∀ m < P.depth, (T m).a + (T m).b ≤ δ ∧ (T m).γ ≤ 1 ∧ 0 ≤ (T m).b ∧
        0 ≤ (T m).maps.refConst ∧ (T m).maps.refConst ≤ δ)
    (hlink : ∀ m < P.depth, ∃ ϑcol ϑf, (Rₘ m).AreLinkMaps n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
        ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict (Rₘ m).X U) (T m).maps ∧
        ∀ p ∈ Q, ∃ (g : Site C.size → GLN) (η : ℝ),
          (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g (centre m) ∧
          (∀ x ∈ (Rₘ m).Y, (paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
            ‖((paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
          0 ≤ η ∧ δ + η ≤ ϑ) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, isReady m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 := by
  have hdepth : T P.depth = L := stageFrameFamily_depth
  have hstep (i) (hi : i < P.depth) : T i = child i hi (T (i + 1)) := stageFrameFamily_step hi
  have hrel (i) (hi : i < P.depth) (p) (hp : p ∈ Q) :
      EqOnBondsIn sites (cfg i p)
        ((expMul (C.spacing 0 : ℂ) (f i p) (cfg (i + 1) p)).gauge (z i p)) ∧
      ∀ y ∈ siteNbhd (Yₘ i) width, ∀ j, StageStrip ℓ P.toOperationParams X i y j →
        unitNorm (cfg (i + 1) p) (f i p) ((seq i).spacingAt y) y +
          ChainFar.gaugeError (z i p y) ≤ b i * Real.exp (-(δ₂ / 4) * j) := by
    have ho := stage_order_lt hi (h𝒳 X hX)
    obtain ⟨d, hd, hd', hdb⟩ := hcoord i hi p hp ho
    have hh := (hpair i hi p hp).relative_move_on_collar_of_linkMomentBound hL hZ h𝔫
      ha haK hpl hsize ho hσ' hd hd' (hmoment i hi) hR₁ hsm
    exact And.intro hh.1 (fun y hy j hj ↦ (hh.2 y hy j hj).trans
      (mul_le_mul_of_nonneg_right hdb (Real.exp_pos _).le))
  have hw : 1 ≤ width := by
    have := C.L_pos
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ready_run_of_shared_data_of_form_control («T» := T) («f» := f) («z» := z)
    (b := b) («δ₂» := δ₂)
    hl hfl hϑ hϑ' hR (hdepth.symm ▸ hN) ?_ ?_ ?_ hθ ht hs hsum ?_ hpay hflow hb
    (fun i hi p hp ↦ (hrel i hi p hp).1)
    (fun i hi p hp x hx ↦ (hrel i hi p hp).2 x (siteNbhd_mono Subset.rfl hw hx))
    (fun i hi p _ _ hx ↦ stageFrameFamily_transform hi p hx)
    (fun i hi p _ _ hx _ ↦ stageFrameFamily_gauge hi (hcol i hi) p hx)
    ?_ ?_ hana ?_ ?_ hanRows ?_ hbase hform ?_ hgauge hreal hcol href hcentre hδ hsmall hsizes
    ?_
  · dsimp only
    rw [hdepth]
    exact hinit
  · rwa [hdepth]
  · rwa [hdepth]
  · intro i hi
    rcases hi.eq_or_lt with rfl | hi'
    · rwa [hdepth]
    rw [hstep i hi']
    rfl
  · intro i hi p
    rw [hstep i hi]
    exact ⟨rfl, rfl⟩
  · refine hcontrol.imp_right ?_
    rintro ⟨hfirst, htot, hχ⟩
    refine ⟨?_, htot, hχ, fun i hi p hp ↦ (hrel i hi p hp).2, ?_⟩
    · dsimp only
      rwa [hdepth]
    intro i hi p _ d _ _
    rw [hstep i hi]
    rfl
  · intro i hi p hp j hj d hd
    have ho : ord + i ≤ n := by
      have := (h𝒳 X hX).isActive.depth_lt
      unfold OperationParams.oldOrder
      omega
    exact (hpair 0 P.one_le_depth p hp).current.stage_average h𝔫 ha₀ ha₀' hB hr₀ hBρ ho hd
  · intro i hi p hp ho
    obtain ⟨href', hτ', hη, hlog⟩ := hcost i hi
    obtain ⟨t, ht₀, ht', hKt, hunit⟩ := hinner i hi p hp
    have hB' := (hbase i hi p hp).isBaseRep.congr
      (eqOnBondsIn_toConfig_extend_restrict (Rₘ i).X U 1) (.refl _ _)
    have hcells := stageSharedCells (Z := Z) (W := W p) (A := A p) («f» := f i p)
      («z» := z i p) (k := κ (i + 1) p) ho hR hθ (hcol i hi)
      (href i hi).mem_regularFields (hsizes i hi).2.2.2.1 href' hB' hτ' ht₀ ht' hKt hη hlog
      (fun d hd ↦ by
        obtain ⟨hk, hf, hre⟩ := hana i hi d (bondsIn_mono (Rₘ i).Y_subset_X hd)
        exact ((stageForms_analytic_real hN.inputs.toHasRealPoints 𝔫.cubeTest.hG θ hk hf hre).2.2
          p hp).1) hunit (fun _ _ _ _ _ _ x _ hx ↦ hadded i hi p hp x hx)
    refine ⟨_, 68 * (M i).correction, ?_, hsource i hi p hp ho, ?_⟩
    · rw [hstep i hi]
      rfl
    dsimp only at hcells ⊢
    rw [hstep i hi] at hcells ⊢
    exact hcells
  · intro i hi p
    rw [hstep i hi]
    rfl
  · intro i hi p _ x _ _ μ y _
    rw [hstep i hi]
    rfl
  intro i hi
  obtain ⟨u, v, hM, hg⟩ := hlink i hi
  refine ⟨u, v, hM, ?_⟩
  intro p hp
  obtain ⟨g, η, hc, hw, hη, hsmall'⟩ := hg p hp
  obtain ⟨B, rfl, _, _, hmin⟩ := (restriction hS hK hMc).choose_spec.choose_spec.2.2
    h𝔫 htp h𝒳 hX (stage_order_lt hi (h𝒳 X hX)) ha hac hσ hσc hσr haε hσε hε hZ
    (hpair i hi p hp)
  refine ⟨_, g, (T i).transform p * g⁻¹, η, ?_, hc, ?_, hη, hsmall', hmin⟩
  · funext x
    simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
  intro x hx
  have he : (T i).transform p (bc (Rₘ i).D'.toDomSeq x) =
      paste i p (bc (Rₘ i).D'.toDomSeq x) :=
    stageFrameFamily_transform hi p ((Rₘ i).D'.bc_mem_of_Ω_one_subset
      (hcol i hi).Ω_one_subset hx)
  simpa only [Pi.mul_apply, he] using hw x hx

/-- The recursion of `lem:stage-frame` (a)–(d) for charts on the entire support.
The fine bond bounds may be propagated from the initial link. -/
theorem stageFrameFamily_run_of_form_control
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (hac : a ≤ (restriction hS hK hMc).choose) (haK : a ≤ K.a₁v)
    (hσ : 0 ≤ σ) (hσc : σ ≤ (restriction hS hK hMc).choose) (hσr : σ ≤ Z.radius)
    (haε : (restriction hS hK hMc).choose_spec.choose * a ≤ ε)
    (hσε : (restriction hS hK hMc).choose_spec.choose * σ ≤ Kd.Cd * ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hpair : ∀ m < P.depth, ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v) (ha₀' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ)
    (hσ' : σ ≤ 1 / 9)
    (hpl : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hR₁ : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hchart : ∀ i < P.depth, ∃ F F₀ r₀ a₅ βb,
      IsInnerLandauChart 𝔫.cubeTest.hG a₅ (seq i).toSeqDom (C.toTorus sites)
        ((Z.field i).toConfig.cast (seq i).size_eq_N0) ((realRows i).toLayer (seq i)) F F₀ r₀ ∧
      RetainedSupportedInnerBackgroundAt (S := (seq i).toSeqDom) 𝔫.cubeTest.hG (C.toTorus sites)
        ((Z.field i).toConfig.cast (seq i).size_eq_N0) ((realRows i).toLayer (seq i))
        F F₀ r₀ δ₂ βb Kd.B₆ Kd.B₆' ∧ Z.radius < r₀ ∧ Kd.B₆ * Z.radius ≤ a₅)
    (hcoord : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n, ∃ d : ℝ,
      2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A p m h‖ ≤ d ∧ d ≤ 1 / 16 ∧
      32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
        (8 * summationC1 C.L (1 / 2) δ₂ * Real.exp δ₂) * (48 * d) ≤ b m)
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hR : P.depth + 2 ≤ C.R n)
    (hN : isReady P.depth L) (hinit : ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U
      (cfg P.depth p) (L.gauge (Rₘ P.depth) p) (budget P.depth) (6 * budget P.depth))
    (hlast : ∀ p ∈ Q, (L.base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        (L.a + L.b) U (L.argument p)
        (cfg P.depth p) (L.transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (ht : 0 ≤ τ) (hs : ∀ i ≤ P.depth, 0 ≤ s i)
    (hsum : ∑ i ∈ range (P.depth + 1), s i ≤ 1)
    (hτ : L.τ = budget (P.depth + 1))
    (hpay : ∀ i ≤ P.depth, Cfl * flow i ≤ s i ∧ 192 * edge i ≤ s i)
    (hflow : ∀ i ≤ P.depth, 2 * (|cg| * flow i) + (T i).γ ≤ 1 / 16)
    (hb : ∀ m < P.depth, 0 ≤ b m ∧ err m ≤ s m ∧ 6 * err m + 3 * out m ≤ (T m).a)
    (hcontrol : (∀ m < P.depth, ∀ p ∈ Q,
        (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p)) ∨
      (∀ p ∈ Q, h𝒳.StageBondBounds hX hL 𝔫 P.depth L p (budget P.depth)) ∧
      Real.exp 1 * (τ + ∑ i ∈ range (P.depth + 1), s i) ≤ 1 / 2048 ∧
      (∀ i ≤ P.depth, (Rₘ i).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ i) (T i).maps.cutoff))
    (hana : ∀ m < P.depth, ∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie)
    (hsource : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n,
      (Rₘ m).IsLinkExponent G (src m p h (κ (m + 1) p)) (M m).source)
    (hcost : ∀ m < P.depth, (T m).maps.refConst ≤ cut ∧ (T m).τ ≤ cut ∧
      (M m).correction ≤ 1 / 32 ∧ 34 * (M m).correction ≤ (exists_bondRows_mem_lieC G).choose)
    (hinner : ∀ m < P.depth, ∀ p ∈ Q, ∃ t, 0 ≤ t ∧ t ≤ cut ∧ rowConst * t ≤ (M m).correction ∧
      ∀ x ∈ (Rₘ m).Y, unitNorm U.toConfig (stageInnerForm θ (κ (m + 1) p) (f m p))
        ((Rₘ m).D.spacingAt x) x ≤ t)
    (hadded : ∀ m < P.depth, ∀ p ∈ Q, ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x →
      IsThirdRowFactor G (M m).correction ((paste m p x)⁻¹ * κ (m + 1) p x))
    (hanRows : ∀ m < P.depth, ∀ i hi, ∀ d ∈ (Rₘ m).D'.layerBonds i hi,
      d ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, (T m).exponent p i d.1 d.2 ∈ G.lie)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hform : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ (m + 1)).Y,
      unitNorm U.toConfig ((T m).base p).form ((Rₘ (m + 1)).D.spacingAt x) x ≤
        (T (m + 1)).nextForm Cl Cfl)
    (hgauge : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y,
      ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ)
    (hreal : ∀ m < P.depth, ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, ((T m).base p).gauge x ∈ G.carrier)
    (hcol : ∀ m < P.depth, (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : ∀ m < P.depth, IsReferenceField (Rₘ m) 𝔫.cubeTest.hG
      (T m).maps.refConst (restrict (Rₘ m).X U))
    (hcentre : ∀ m < P.depth, 0 ≤ (T m).maps.centre.bound ∧
      (T m).maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L ∧
      (T m).maps.centre.bound * (T m).maps.centre.radius ≤
        stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    {δ : ℝ}
    (hδ : δ = (Ready.exists_ready_step 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L hl hfl hϑ).choose)
    (hsmall : Real.exp 1 * (τ + ∑ i ∈ range (P.depth + 1), s i) ≤ min δ (1 / 192))
    (hsizes : ∀ m < P.depth, (T m).a + (T m).b ≤ δ ∧ (T m).γ ≤ 1 ∧ 0 ≤ (T m).b ∧
        0 ≤ (T m).maps.refConst ∧ (T m).maps.refConst ≤ δ)
    (hlink : ∀ m < P.depth, ∃ ϑcol ϑf, (Rₘ m).AreLinkMaps n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
        ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict (Rₘ m).X U) (T m).maps ∧
        ∀ p ∈ Q, ∃ (g : Site C.size → GLN) (η : ℝ),
          (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g (centre m) ∧
          (∀ x ∈ (Rₘ m).Y, (paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
            ‖((paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
          0 ≤ η ∧ δ + η ≤ ϑ) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, isReady m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 := by
  refine stageFrameFamily_run_of_linkMomentBound («M» := M) («s» := s) («τ» := τ) («L» := L)
    (b := b) hS hK hMc h𝔫 htp ha hac haK hσ hσc hσr haε hσε hε hZ hpair
    ha₀ ha₀' hB hr₀ hBρ hσ' hpl hsize hsm hR₁ ?_ hcoord hl hfl hϑ hϑ' hR hN hinit
    hlast hresN hθ ht hs hsum hτ hpay hflow hb hcontrol hana hsource hcost hinner
    hadded hanRows hbase hform hgauge hreal hcol href hcentre hδ hsmall hsizes hlink
  intro i hi
  obtain ⟨_, _, _, _, _, hc, hbg, hr', ha'⟩ := hchart i hi
  exact DomainSeq.hasLinkMomentBound_of_inner hc hbg hr' ha'

/-- Downward induction for the recursively specified family of (a)–(d).
The chart tests give both strip bounds with the same relative gauge.
Restriction to the actual centre of the smaller support supplies the
minimiser identity. The remaining tests concern the computed expressions,
including analyticity, the base, the endpoint estimates and the proximity
to a real link centre. -/
theorem stageFrameFamily_run
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (hac : a ≤ (restriction hS hK hMc).choose) (haK : a ≤ K.a₁v)
    (hσ : 0 ≤ σ) (hσc : σ ≤ (restriction hS hK hMc).choose) (hσr : σ ≤ Z.radius)
    (haε : (restriction hS hK hMc).choose_spec.choose * a ≤ ε)
    (hσε : (restriction hS hK hMc).choose_spec.choose * σ ≤ Kd.Cd * ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hpair : ∀ m < P.depth, ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v) (ha₀' : 𝔫.cubeTest.a₀v ≤ ρ)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ ρ) (hBρ : Z.bound * Z.radius ≤ ρ)
    (hσ' : σ ≤ 1 / 9)
    (hpl : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hR₁ : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hchart : ∀ i < P.depth, ∃ F F₀ r₀ a₅ βb,
      IsInnerLandauChart 𝔫.cubeTest.hG a₅ (seq i).toSeqDom (C.toTorus sites)
        ((Z.field i).toConfig.cast (seq i).size_eq_N0) ((realRows i).toLayer (seq i)) F F₀ r₀ ∧
      RetainedSupportedInnerBackgroundAt (S := (seq i).toSeqDom) 𝔫.cubeTest.hG (C.toTorus sites)
        ((Z.field i).toConfig.cast (seq i).size_eq_N0) ((realRows i).toLayer (seq i))
        F F₀ r₀ δ₂ βb Kd.B₆ Kd.B₆' ∧ Z.radius < r₀ ∧ Kd.B₆ * Z.radius ≤ a₅)
    (hcoord : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n, ∃ d : ℝ,
      2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖A p m h‖ ≤ d ∧ d ≤ 1 / 16 ∧
      32 * (1 + 16 * (stageGaugeConstants 𝔫.cubeTest.hG C.L).2) * Kd.B₆ *
        (8 * summationC1 C.L (1 / 2) δ₂ * Real.exp δ₂) * (48 * d) ≤ b m)
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hR : P.depth + 2 ≤ C.R n)
    (hN : isReady P.depth L) (hinit : ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U
      (cfg P.depth p) (L.gauge (Rₘ P.depth) p) (budget P.depth) (6 * budget P.depth))
    (hlast : ∀ p ∈ Q, (L.base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        (L.a + L.b) U (L.argument p)
        (cfg P.depth p) (L.transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (ht : 0 ≤ τ) (hs : ∀ i ≤ P.depth, 0 ≤ s i)
    (hsum : ∑ i ∈ range (P.depth + 1), s i ≤ 1)
    (hτ : L.τ = budget (P.depth + 1))
    (hpay : ∀ i ≤ P.depth, Cfl * flow i ≤ s i ∧ 192 * edge i ≤ s i)
    (hflow : ∀ i ≤ P.depth, 2 * (|cg| * flow i) + (T i).γ ≤ 1 / 16)
    (hb : ∀ m < P.depth, 0 ≤ b m ∧ err m ≤ s m ∧ 6 * err m + 3 * out m ≤ (T m).a)
    (hforms : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p))
    (hana : ∀ m < P.depth, ∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie)
    (hsource : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n,
      (Rₘ m).IsLinkExponent G (src m p h (κ (m + 1) p)) (M m).source)
    (hcost : ∀ m < P.depth, (T m).maps.refConst ≤ cut ∧ (T m).τ ≤ cut ∧
      (M m).correction ≤ 1 / 32 ∧ 34 * (M m).correction ≤ (exists_bondRows_mem_lieC G).choose)
    (hinner : ∀ m < P.depth, ∀ p ∈ Q, ∃ t, 0 ≤ t ∧ t ≤ cut ∧ rowConst * t ≤ (M m).correction ∧
      ∀ x ∈ (Rₘ m).Y, unitNorm U.toConfig (stageInnerForm θ (κ (m + 1) p) (f m p))
        ((Rₘ m).D.spacingAt x) x ≤ t)
    (hadded : ∀ m < P.depth, ∀ p ∈ Q, ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x →
      IsThirdRowFactor G (M m).correction ((paste m p x)⁻¹ * κ (m + 1) p x))
    (hanRows : ∀ m < P.depth, ∀ i hi, ∀ d ∈ (Rₘ m).D'.layerBonds i hi,
      d ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, (T m).exponent p i d.1 d.2 ∈ G.lie)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hform : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ (m + 1)).Y,
      unitNorm U.toConfig ((T m).base p).form ((Rₘ (m + 1)).D.spacingAt x) x ≤
        (T (m + 1)).nextForm Cl Cfl)
    (hgauge : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y,
      ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ)
    (hreal : ∀ m < P.depth, ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, ((T m).base p).gauge x ∈ G.carrier)
    (hcol : ∀ m < P.depth, (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : ∀ m < P.depth, IsReferenceField (Rₘ m) 𝔫.cubeTest.hG
      (T m).maps.refConst (restrict (Rₘ m).X U))
    (hcentre : ∀ m < P.depth, 0 ≤ (T m).maps.centre.bound ∧
      (T m).maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L ∧
      (T m).maps.centre.bound * (T m).maps.centre.radius ≤
        stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    {δ : ℝ}
    (hδ : δ = (Ready.exists_ready_step 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L hl hfl hϑ).choose)
    (hsmall : Real.exp 1 * (τ + ∑ i ∈ range (P.depth + 1), s i) ≤ min δ (1 / 192))
    (hsizes : ∀ m < P.depth, (T m).a + (T m).b ≤ δ ∧ (T m).γ ≤ 1 ∧ 0 ≤ (T m).b ∧
        0 ≤ (T m).maps.refConst ∧ (T m).maps.refConst ≤ δ)
    (hlink : ∀ m < P.depth, ∃ ϑcol ϑf, (Rₘ m).AreLinkMaps n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
        ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict (Rₘ m).X U) (T m).maps ∧
        ∀ p ∈ Q, ∃ (g : Site C.size → GLN) (η : ℝ),
          (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g (centre m) ∧
          (∀ x ∈ (Rₘ m).Y, (paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
            ‖((paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
          0 ≤ η ∧ δ + η ≤ ϑ) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, isReady m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 :=
  stageFrameFamily_run_of_form_control («M» := M) («s» := s) («τ» := τ) («L» := L)
    (b := b) hS hK hMc h𝔫 htp ha hac haK hσ hσc hσr haε hσε hε hZ hpair
    ha₀ ha₀' hB hr₀ hBρ hσ' hpl hsize hsm hR₁ hchart hcoord hl hfl hϑ hϑ' hR hN hinit
    hlast hresN hθ ht hs hsum hτ hpay hflow hb (.inl hforms) hana hsource hcost hinner
    hadded hanRows hbase hform hgauge hreal hcol href hcentre hδ hsmall hsizes hlink

end CoreLean.WilsonLoop.Label.AreSmallOld

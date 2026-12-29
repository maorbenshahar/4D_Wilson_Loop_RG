module

public import CoreLean.WilsonLoop.Core.StageFrameRegularStep

/-!
# Passing the two strip estimates through the downward induction

## Main statements

* `holeStar_of_ready` uses only the vanishing clause of a link exponent.
* `ready_run_of_shared_data_of_form_control` carries the fine bond bounds
  through the downward induction from the initial link.
* `ready_run_of_shared_data` validates a family of stage data with the
  continued representatives and the two affine estimates.

## Implementation notes

The affine budget pays for the larger of the flow and the one-site
continuation costs. It bounds the first and third base tests. The
current bound is a separate part of the input on the nested base.

## References

Core `lem:stage-frame` (c),(d), `lem:chain-link`, `lem:collar-flow` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting StageFrameData SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {ν : FlowNumbers}
  {Cl Cfl cg ϑ : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {W₂ : E → Config N C.size} {m : ℕ} {p : E} {x : Site C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A returning bond at the hole is of order zero in the refinement and
is absent from the unrefined layers. This works also for the initial
link, independently of the prescription of the common rows. -/
theorem holeStar_of_ready {T : StageFrameData G C.toScales E} {c : E → Config N C.size}
    (hm : m < P.depth) (hx : x ∈ (Rₘ m).plusSites) (ho : x ∉ (Rₘ (m + 1)).Y)
    (h : T.Ready (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ (m + 1))
      Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q) :
    HoleStar (Rₘ (m + 1)) n (Yₘ (m + 1)) T p x := by
  refine holeStar_of_zero hm hx ?_
  intro μ y hd hy
  have hz : y ∉ (Rₘ (m + 1)).D'.Ω 1 := fun he ↦ ho (h.collar _ _ he (by omega))
  have hz' : y + unit _ μ ∉ (Rₘ (m + 1)).D'.Ω 1 := by
    intro he
    refine ho (h.collar _ _ he ?_)
    rw [dinf_comm]
    exact (dinf_triangle _ y _).trans ((add_le_add (dinf_add_unit y μ)
      ((dinf_comm y x).trans_le hd)).trans (by omega))
  have hb := DomainSeq.mem_layerBonds_zero_cast_iff (μ := μ) |>.2 ⟨hz, hz'⟩
  have hby : (μ, y.cast C.cellNum_zero.symm) ∈ C.bondsWithin 0 (Nat.zero_le _)
      (Rₘ (m + 1)).Y :=
    Scales.mem_bondsWithin.2 ⟨(C.centre_cells_zero_cast y).symm ▸ (mem_bondsIn.1 hy).1,
      (C.centre_cells_zero_cast_add_unit y μ).symm ▸ (mem_bondsIn.1 hy).2⟩
  exact (h.inputs.rows p hp).eq_zero _ _ _ hb hby (stageFrame_not_layer_zero hby)

private theorem budget_bounds {k : ℕ} {s : ℕ → ℝ} {τ d : ℝ}
    (ht : 0 ≤ τ) (hs : ∀ i ≤ k, 0 ≤ s i)
    (hsum : ∑ i ∈ range (k + 1), s i ≤ 1)
    (hd : Real.exp 1 * (τ + ∑ i ∈ range (k + 1), s i) ≤ d) (i : ℕ) :
    0 ≤ stageBudget k s τ i ∧ stageBudget k s τ i ≤ d := by
  refine ⟨?_, (stageBudget_le ht hs hsum i).2.trans hd⟩
  apply sub_nonneg.2
  exact one_le_mul_of_one_le_of_one_le
    (one_le_prod₀ fun j hj ↦ le_add_of_nonneg_right (hs j (Nat.le_of_lt_succ (mem_Ico.1 hj).2)))
    (le_add_of_nonneg_right ht)

private theorem budget_step {k : ℕ} {s : ℕ → ℝ} {τ u v : ℝ} (hm : m ≤ k)
    (hτ : 0 ≤ stageBudget k s τ (m + 1))
    (hsmall : stageBudget k s τ m ≤ 1 / 192)
    (hu : u ≤ s m) (hv : 192 * v ≤ s m) (hv₀ : 0 ≤ v) :
    v ≤ 1 / 8 ∧ (1 + u) * stageBudget k s τ (m + 1) + u ≤ stageBudget k s τ m ∧
      (1 + 192 * v) * stageBudget k s τ (m + 1) + v ≤ stageBudget k s τ m := by
  have hs := hv.trans ((le_add_of_nonneg_left
    (mul_nonneg (add_nonneg zero_le_one ((by positivity : 0 ≤ 192 * v).trans hv)) hτ)).trans
      ((stageBudget_step hm s τ).symm.le.trans hsmall))
  rw [stageBudget_step hm]
  exact ⟨by linarith only [hs], by gcongr, add_le_add
    (mul_le_mul_of_nonneg_right (by gcongr) hτ) (by linarith only [hv, hv₀])⟩

variable {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P.toOperationParams}
  {T : ℕ → StageFrameData G C.toScales E} {τ : ℝ} {s : ℕ → ℝ}

local notation "cfg" => fun i p ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W p) (A p) i
local notation "κ" => fun i p ↦ StageFrameData.gauge (T i) (Rₘ i) p
local notation "budget" => stageBudget P.depth s τ
local notation "flow" => fun i ↦ stageFlowSize Cl (StageFrameData.a (T i) + StageFrameData.b (T i))
local notation "edge" => fun i ↦ Real.exp (ν.rate * (4 * C.L)) * (flow i)

variable {θ : Site C.size → ℝ} {f : ℕ → E → Form1 N C.size}
  {z : ℕ → E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {b : ℕ → ℝ} {δ₂ : ℝ}

local notation "err" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "out" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.M * C.R n : ℝ))
local notation "isReady" => fun i (D : StageFrameData G C.toScales E) ↦
  D.Ready (Rₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (cfg i)
local notation "keeps" => fun i p ↦
  StageHoleFrame h𝒳 hL 𝔫 hX i U (cfg i p) (κ i p) (budget i) (6 * budget i)
local notation "strip" => fun i p y l ↦
  unitNorm (cfg (i + 1) p) (f i p)
    (DomainSeq.spacingAt (IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫 i) y) y +
    ChainFar.gaugeError (z i p y) ≤ b i * Real.exp (-(δ₂ / 4) * l)

/-- The continuation is part of the induction predicate. The choice off the
support is the one in `exists_ready_holeFrame`. -/
private theorem keep_hole (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (h : isReady m (T m)) (hprev : ∀ p ∈ Q, keeps (m + 1) p)
    (hs : 0 ≤ s m) (hpay : err m ≤ s m)
    (hτ : ∀ i, 0 ≤ budget i ∧ budget i ≤ 1 / 192)
    (hmove : ∀ p ∈ Q, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (cfg m p)
      ((expMul (C.spacing 0 : ℂ) (f m p) (cfg (m + 1) p)).gauge (z m p)))
    (hf : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l,
      StageStrip ℓ P.toOperationParams X m y l → strip m p y l)
    (hg : ∀ p ∈ Q, ∀ y ∈ (Rₘ m).Y, (T m).transform p y =
      h𝒳.stageCutoffGauge hX hL 𝔫 m ((T m).base p) (f m p) (z m p) (κ (m + 1) p) y)
    (he : ∀ p ∈ Q, ∀ y ∉ (Rₘ m).Y, y ∈ siteNbhd hole 1 →
      κ m p y = z m p y * κ (m + 1) p y) :
    ∀ p ∈ Q, keeps m p := by
  have hm' : m ≤ P.depth := by unfold OperationParams.oldOrder at hm; omega
  have hstep := stageBudget_step hm' s τ
  have hle := (le_add_of_nonneg_left (mul_nonneg (add_nonneg zero_le_one hs)
    (hτ (m + 1)).1)).trans (hstep.symm.le.trans (hτ m).2)
  intro p hp
  have hh := (hprev p hp).step hm ((hτ (m + 1)).2.trans (by norm_num))
    (by linarith only [(hτ (m + 1)).2]) (by linarith only [hle] : 2 * s m ≤ 1 / 8)
    (hmove p hp) (hf p hp) hpay (u := κ m p) (by
      intro y hy
      by_cases hx : y ∈ (Rₘ m).Y
      · exact gauge_eq_of_near_hole hm hR h hp (hg p hp) hx hy
      exact he p hp y hx hy)
  constructor
  · rw [hstep]
    exact hh.near
  intro y hy μ hw
  obtain ⟨D, hD, hd⟩ := hh.bond y hy μ hw
  refine ⟨D, hD, hd.trans ?_⟩
  rw [hstep]
  linarith only [mul_nonneg hs (hτ (m + 1)).1]

local notation "src" => fun i p h ↦ Label.stageFrameExponent ℓ P.toOperationParams X
  𝔫.cubeTest.r (ord + i) h (cfg (i + 1) p) (A p i h) (κ (i + 1) p)
local notation "paste" => fun i p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) p) (f i p) (z i p) (κ (i + 1) p)

local notation "bonds" => fun i p ↦
  StageBondBounds h𝒳 hX hL 𝔫 i (T i) p (budget i)

/-- Core `lem:stage-frame` (a)–(d). The direct form tests can instead
be discharged by the initial link, the affine budget and the formulas
for the collar and the product on deleted bonds. -/
theorem ready_run_of_shared_data_of_form_control
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hR : P.depth + 2 ≤ C.R n)
    (hN : isReady P.depth (T P.depth)) (hinit : ∀ p ∈ Q, keeps P.depth p)
    (hlast : ∀ p ∈ Q, ((T P.depth).base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        ((T P.depth).a + (T P.depth).b) U ((T P.depth).argument p)
        (cfg P.depth p) ((T P.depth).transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (ht : 0 ≤ τ) (hs : ∀ i ≤ P.depth, 0 ≤ s i)
    (hsum : ∑ i ∈ range (P.depth + 1), s i ≤ 1)
    (hτ : ∀ i ≤ P.depth, (T i).τ = budget (i + 1))
    (hpay : ∀ i ≤ P.depth, Cfl * flow i ≤ s i ∧ 192 * edge i ≤ s i)
    (hflow : ∀ i ≤ P.depth, 2 * (|cg| * flow i) + (T i).γ ≤ 1 / 16)
    (hb : ∀ m < P.depth, 0 ≤ b m ∧ err m ≤ s m ∧ 6 * err m + 3 * out m ≤ (T m).a)
    (hmove : ∀ m < P.depth, ∀ p ∈ Q, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      (cfg m p) ((expMul (C.spacing 0 : ℂ) (f m p) (cfg (m + 1) p)).gauge (z m p)))
    (hf : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l,
      StageStrip ℓ P.toOperationParams X m y l → strip m p y l)
    (hg : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∈ (Rₘ m).Y, (T m).transform p y =
      h𝒳.stageCutoffGauge hX hL 𝔫 m ((T m).base p) (f m p) (z m p) (κ (m + 1) p) y)
    (he : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∉ (Rₘ m).Y, y ∈ siteNbhd hole 1 →
      κ m p y = z m p y * κ (m + 1) p y)
    (hfields : ∀ m < P.depth, ∀ p, (T m).inner p = stageInnerForm θ (κ (m + 1) p) (f m p) ∧
      (T m).outer p = stageOuterForm (κ (m + 1) p) (f m p))
    (hcontrol : (∀ m < P.depth, ∀ p ∈ Q,
        (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p)) ∨
      (∀ p ∈ Q, bonds P.depth p) ∧
      Real.exp 1 * (τ + ∑ i ∈ range (P.depth + 1), s i) ≤ 1 / 2048 ∧
      (∀ i ≤ P.depth, (Rₘ i).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ i) (T i).maps.cutoff) ∧
      (∀ m < P.depth, ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) (6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n),
        ∀ l, StageStrip ℓ P.toOperationParams X m y l → strip m p y l) ∧
      (∀ m < P.depth, ∀ p ∈ Q, ∀ d ∈ bondsIn (Rₘ m).X, d.2 ∉ (Rₘ (m + 1)).Y →
        ((T m).base p).form d.1 d.2 = movedForm (C.spacing 0) ((T (m + 1)).field p)
          ((T (m + 1)).base p).form d.1 d.2))
    (hana : ∀ m < P.depth, ∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie)
    (havg : ∀ l ≤ P.depth, ∀ p ∈ Q, ∀ i hi, ∀ d ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      d ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
      (h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) (A p) l i d.1 d.2 =
        C.complexAverage i hi (cfg l p) d.1 d.2)
    (hrows : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n, ∃ u η, (T m).b = max u η ∧
      (Rₘ m).IsLinkExponent G (src m p h) u ∧
      h𝒳.StageSharedCells hX hL 𝔫 m ((T m).base p) θ (f m p) (κ (m + 1) p)
        (paste m p) (src m p h) ((T m).exponent p) η)
    (hanRows : ∀ m < P.depth, ∀ i hi, ∀ d ∈ (Rₘ m).D'.layerBonds i hi,
      d ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, (T m).exponent p i d.1 d.2 ∈ G.lie)
    (hparent : ∀ m < P.depth, ∀ p, ((T m).base p).config = (T (m + 1)).config p)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hform : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ (m + 1)).Y,
      unitNorm U.toConfig ((T m).base p).form ((Rₘ (m + 1)).D.spacingAt x) x ≤
        (T (m + 1)).nextForm Cl Cfl)
    (hprod : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).plusSites, x ∉ (Rₘ (m + 1)).Y →
      ∀ μ y, dinf x y ≤ 1 → ((T m).base p).form μ y =
        movedForm (C.spacing 0) ((T (m + 1)).field p) ((T (m + 1)).base p).form μ y)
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
        ∀ p ∈ Q, ∃ (B : MinimiserCentre G C.toScales) (g w : Site C.size → GLN) (η : ℝ),
          (T m).transform p = (fun y ↦ w y * g y) ∧
          (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g B ∧
          (∀ x ∈ (Rₘ m).Y, w (SmallFieldBlocks.bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
            ‖(w (SmallFieldBlocks.bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
          0 ≤ η ∧ δ + η ≤ ϑ ∧ EqOnBondsIn (Rₘ m).Y (cfg m p)
            ((Rₘ m).D'.minimiserAt 𝔫.cubeTest.hG (Rₘ m).Y B (C.complexAverages (cfg m p)))) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, isReady m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 := by
  obtain ⟨_, _, H⟩ :=
    (Ready.exists_ready_step 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L hl hfl hϑ).choose_spec
  rw [← hδ] at H
  have hbound := budget_bounds ht hs hsum (hsmall.trans (min_le_right ..))
  have hδb := budget_bounds ht hs hsum (hsmall.trans (min_le_left ..))
  have hready (i) (hi : i ≤ P.depth) : (isReady i (T i) ∧ (∀ p ∈ Q, keeps i p) ∧
      ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
        (Rₘ i).HasStageRestriction n (Yₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
          ((T i).a + (T i).b) U ((T i).argument p) (cfg i p) ((T i).transform p)) ∧
      ((∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p)) ∨
        ∀ p ∈ Q, bonds i p) := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨⟨hN, hinit, hresN⟩, hcontrol.imp_right And.left⟩
    | @of_succ m hm ih =>
      obtain ⟨⟨hr, hh, hp⟩, hprev⟩ := ih
      have hm' : m < P.depth := hm
      have hord : ord + m < n := by
        have := (h𝒳 X hX).isActive.depth_lt
        unfold OperationParams.oldOrder
        omega
      have hsp := (hbound (m + 1)).2
      have hstrip (p) (hq : p ∈ Q) :
          (∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
            unitNorm U.toConfig (stageOuterForm (κ (m + 1) p) (f m p))
              ((Rₘ m).D.spacingAt y) y ≤ 3 * out m) ∧
          ∀ y ∈ (Rₘ m).plusSites,
            unitNorm U.toConfig (stageInnerForm θ (κ (m + 1) p) (f m p))
              ((Rₘ m).D.spacingAt y) y ≤ 6 * err m := by
        obtain ⟨_, _, h₁, h₂⟩ := hp p hq
        obtain ⟨hg', he'⟩ := (hh p hq).tests hord (hsp.trans (by norm_num))
          (by linarith only [hsp])
        exact stageForms_of_parent hord hR hr hq rfl h₂ h₁ (hflow _ hm)
          (by
            unfold nextForm stageFormBound
            rw [hτ _ hm]
            exact (add_le_add (mul_le_mul_of_nonneg_right
              (add_le_add_right (hpay _ hm).1 _) (hbound _).1) (hpay _ hm).1).trans
                ((stageBudget_step hm s τ).symm.le.trans (hsp.trans (by norm_num))))
          (hb m hm').1 hθ (hf m hm' p hq) hg' he'
      have han (d) (hd : d ∈ bondsIn (Rₘ m).X) := stageForms_analytic_real
        hN.inputs.toHasRealPoints 𝔫.cubeTest.hG θ (hana m hm' d hd).1
        (hana m hm' d hd).2.1 (hana m hm' d hd).2.2
      have he₀ : 0 ≤ edge (m + 1) := mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (by positivity : 0 ≤ 2 + 2 * Cl) hr.size_nonneg)
      obtain ⟨hc, hi, ho⟩ := budget_step hm (hbound _).1 hsp
        (hpay _ hm).1 (hpay _ hm).2 he₀
      obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := hsizes m hm'
      have hforms : (∀ p ∈ Q, (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p)) ∧
          ((∀ i < P.depth, ∀ p ∈ Q, (Rₘ i).IsSmallLinkArgument n (Yₘ i) ((T i).argument p)) ∨
            ∀ p ∈ Q, bonds m p) := by
        rcases hcontrol with h | ⟨_, htotal, hχ, hwide, hlog⟩
        · exact ⟨h m hm', .inl h⟩
        rcases hprev with h | H
        · exact ⟨h m hm', .inl h⟩
        have hlimit := budget_bounds ht hs hsum htotal
        have hτm := (hτ m hm'.le).le.trans (hlimit _).2
        have hpos : 0 ≤ (T m).a + (T m).b := by
          have := (hb m hm').1
          exact add_nonneg (le_trans (by positivity) (hb m hm').2.2) hs₃
        have hsize := le_stageCharge hpos hl hr.rate C.L (hpay m hm'.le).2
        have hcost := (le_add_of_nonneg_left (mul_nonneg (add_nonneg zero_le_one
          (hs m hm'.le)) (hbound (m + 1)).1)).trans
            ((stageBudget_step hm'.le s τ).symm.le.trans (hlimit m).2)
        have hnew (p) (hq : p ∈ Q) : bonds m p := by
          obtain ⟨_, _, h₁, h₂⟩ := hp p hq
          have hB := H p hq
          dsimp only at hB
          rw [← hτ m hm'.le] at hB
          rw [stageBudget_step hm'.le, ← hτ m hm'.le]
          refine hB.step hord hR hr hq h₂ h₁ (hflow _ hm) (hχ _ hm)
            (hs _ hm) hτm ?_ (hpay _ hm).2 ?_ (hlog m hm' p hq) hθ (hb m hm').1
            ((hb m hm').2.2.trans (le_add_of_nonneg_right hs₃)) (hb m hm').2.1
            (hwide m hm' p hq) (hfields m hm' p) (he m hm' p hq)
          · rw [hτ _ hm, hτ m hm'.le, ← stageBudget_step hm]
          exact fun x hx ↦ (hform m hm' p hq x hx).trans (by
            rw [nextForm, stageFormBound, hτ m hm'.le, hτ _ hm]
            exact hi)
        exact ⟨fun p hq ↦ (hnew p hq).toBondBounds.isSmall hτm
          (by linarith only [hsize, hcost]), .inr hnew⟩
      have hfo : Follows 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Rₘ (m + 1)) (Rₘ m) n (Yₘ m)
          (Yₘ (m + 1)) ν U Q Qℝ Cl Cfl cg Cβ (cfg m) (T m) (T (m + 1)) δ ϑ := by
        refine {
          parent := hparent m hm'
          base := hbase m hm'
          form := fun p hq x _ hx ↦ hform m hm' p hq x hx
          star := fun p hq x hx hx' ↦ ⟨holeStar_of_ready hm' hx hx' hr hq,
            hprod m hm' p hq x hx hx'⟩
          units := fun x _ ↦ stageFrame_unit_le x
          tau := (hτ _ hm).le.trans ((hbound _).2.trans (by norm_num))
          cost := hc
          inside := by rw [nextForm, stageFormBound, hτ m hm'.le, hτ _ hm]; exact hi
          outside := by rw [hτ m hm'.le, hτ _ hm]; exact ho
          gauge := hgauge m hm'
          realGauge := hreal m hm'
          mem := ?_
          cutoff := ?_
          isSmall := hforms.1
          rows := ?_
          nonneg := hs₃
          fields := ?_
          analytic := ?_
          analyticRows := hanRows m hm'
          link := ?_
          small := by rw [hτ _ hm'.le]; exact ⟨(hbound _).1, (hδb _).2, hs₁, hs₂⟩
          collar := hcol m hm'
          reference := href m hm'
          refSize := hs₄
          centre := hcentre m hm' }
        · intro p hq d hd
          rw [(hfields m hm' p).1, (hfields m hm' p).2]
          exact (han d hd).2.2 p hq
        · intro p _ d _ hd
          rw [(hfields m hm' p).1]
          exact stageInnerForm_eq_zero_of_boundary hord hR hθ hd
        · intro p hq
          obtain ⟨_, _, he, he₁, he₂⟩ := hrows m hm' p hq hord
          rw [he]
          exact he₂.isLinkExponent he₁
        · have := (hb m hm').1
          refine ⟨6 * err m, 3 * out m, by positivity, by positivity, (hb m hm').2.2, ?_, ?_⟩
          · intro p hq
            rw [(hfields m hm' p).1]
            exact (hstrip p hq).2
          intro p hq y hy
          rw [(hfields m hm' p).2, unitNorm_congr (eqOnBondsIn_toConfig_extend_restrict _ U 1)
            (mem_inter.1 (mem_inter.1 hy).1).1]
          · exact (hstrip p hq).1 y hy
          intro μ
          have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
          refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
            (siteNbhd_mono Subset.rfl ?_ (siteNbhd_siteNbhd_subset _ 1 1
              (mem_siteNbhd.2 ⟨y, (mem_inter.1 (mem_inter.1 hy).1).2, dinf_add_unit y μ⟩)))
          rw [mul_one, CubeSystem.pi_side]
          exact (show 2 ≤ C.M by omega).trans
            (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
        · intro d hd
          simp_rw [fun p ↦ (hfields m hm' p).1, fun p ↦ (hfields m hm' p).2]
          exact ⟨(han d hd).1, (han d hd).2.1⟩
        obtain ⟨a, d, hmap, hrep⟩ := hlink m hm'
        refine ⟨a, d, hmap, ?_⟩
        intro p hq
        obtain ⟨B, g, w, η, hk, hZ, hw, hη, heη, hmin⟩ := hrep p hq
        refine ⟨B, g, w, C.complexAverages (cfg m p), η, hk, hZ, hw, hη, heη, ?_, hmin⟩
        obtain ⟨_, _, _, _, hcells⟩ := hrows m hm' p hq hord
        have hframe := hr.state.config p hq
        rw [← hparent m hm' p] at hframe
        have hd := hcells.isStageLinkData (Z := Z) (W := W p) (A := A p) (hm := hord)
          hR hθ (fun l hl ↦ havg l (by simp only [mem_insert, mem_singleton] at hl; omega) p hq)
          (hmove m hm' p hq) (hframe.mono (stageFrameSupport_mono (Nat.le_succ m)))
          ((hcol m hm').containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc)
        unfold argument
        rw [(hfields m hm' p).1, (hfields m hm' p).2]
        intro i hi d hd' hy
        obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
        rw [hg m hm' p hq _ hx, hg m hm' p hq _ hy']
        exact hd _ _ _ hd' hy
      have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm'.le
        (fun he ↦ (hm'.ne he).elim)
      rw [stageFrameParent_of_lt _ _ _ _ _ hm'] at hn
      obtain ⟨u, v, hu, hv, huv, h₁, h₂⟩ := hfo.fields
      obtain ⟨_, a, hM, hrp⟩ := hfo.link
      have hnew : isReady m (T m) := by
        refine H rfl hr hn hfo.parent hfo.base
          (fun p hp x hx hy ↦ (hfo.form p hp x hx hy).trans hfo.inside) ?_
          (fun x hx _ ↦ hfo.units x hx) hfo.gauge hfo.realGauge hfo.mem hfo.cutoff hfo.isSmall
          hfo.rows hfo.nonneg hu hv huv h₁ h₂ hfo.analytic hfo.analyticRows hM hrp
          hfo.small.1 hfo.small.2.1 hs₁ hs₂ hfo.collar hfo.reference hs₄.1 hs₄.2
          hfo.centre.1 hfo.centre.2.1 hfo.centre.2.2
        intro p hq x hx hx'
        obtain ⟨hstar, hprod'⟩ := hfo.star p hq x hx hx'
        rw [unitNorm_congr_form hprod']
        exact (hr.base_at_hole hq hn hx hx' hstar (hfo.units x hx)
          hfo.tau hfo.cost).trans hfo.outside
      refine ⟨⟨hnew, keep_hole hord hR hnew hh (hs m hm'.le) (hb m hm').2.1 hbound
        (hmove m hm') (hf m hm') (hg m hm') (he m hm'), ?_⟩, hforms.2⟩
      intro p hq
      obtain ⟨Z, g, w, V, η, hk, hZ, hw, hη, hη', hv, hc⟩ := (hrp p hq).exists_centre
      exact ⟨a, ϑ, hϑ', Z, g, w, V, η, hk, hZ, hw, hη,
        (add_le_add_left hs₁ η).trans hη', hv, hc⟩
  exact ⟨⟨fun i hi ↦ (hready i hi).1.1.state, fun i hi p _ ↦ hparent i hi p, hlast⟩,
    fun i hi ↦ (hready i hi).1, fun m ↦ (stageBudget_le ht hs hsum m).1⟩

/-- Downward induction for fixed maps and coordinates. The hypotheses on
the base, the centre and the analytic families are stated separately
from the bounds proved by induction. The charges `s i` include the
factor `Cfl` of (d) and must also cover the larger one-site estimate
of `Ready.base_at_hole`. The forms are assumed small on all bonds of the
enlarged domains, as `lem:chain-link` needs. No step or readiness
witnesses below the initial link are required. -/
theorem ready_run_of_shared_data
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hR : P.depth + 2 ≤ C.R n)
    (hN : isReady P.depth (T P.depth)) (hinit : ∀ p ∈ Q, keeps P.depth p)
    (hlast : ∀ p ∈ Q, ((T P.depth).base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        ((T P.depth).a + (T P.depth).b) U ((T P.depth).argument p)
        (cfg P.depth p) ((T P.depth).transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (ht : 0 ≤ τ) (hs : ∀ i ≤ P.depth, 0 ≤ s i)
    (hsum : ∑ i ∈ range (P.depth + 1), s i ≤ 1)
    (hτ : ∀ i ≤ P.depth, (T i).τ = budget (i + 1))
    (hpay : ∀ i ≤ P.depth, Cfl * flow i ≤ s i ∧ 192 * edge i ≤ s i)
    (hflow : ∀ i ≤ P.depth, 2 * (|cg| * flow i) + (T i).γ ≤ 1 / 16)
    (hb : ∀ m < P.depth, 0 ≤ b m ∧ err m ≤ s m ∧ 6 * err m + 3 * out m ≤ (T m).a)
    (hmove : ∀ m < P.depth, ∀ p ∈ Q, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      (cfg m p) ((expMul (C.spacing 0 : ℂ) (f m p) (cfg (m + 1) p)).gauge (z m p)))
    (hf : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l,
      StageStrip ℓ P.toOperationParams X m y l → strip m p y l)
    (hg : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∈ (Rₘ m).Y, (T m).transform p y =
      h𝒳.stageCutoffGauge hX hL 𝔫 m ((T m).base p) (f m p) (z m p) (κ (m + 1) p) y)
    (he : ∀ m < P.depth, ∀ p ∈ Q, ∀ y ∉ (Rₘ m).Y, y ∈ siteNbhd hole 1 →
      κ m p y = z m p y * κ (m + 1) p y)
    (hfields : ∀ m < P.depth, ∀ p, (T m).inner p = stageInnerForm θ (κ (m + 1) p) (f m p) ∧
      (T m).outer p = stageOuterForm (κ (m + 1) p) (f m p))
    (hsm : ∀ m < P.depth, ∀ p ∈ Q,
      (Rₘ m).IsSmallLinkArgument n (Yₘ m) ((T m).argument p))
    (hana : ∀ m < P.depth, ∀ d ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p d.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p d.2 ∈ G.carrier ∧ f m p d.1 d.2 ∈ G.lie)
    (havg : ∀ l ≤ P.depth, ∀ p ∈ Q, ∀ i hi, ∀ d ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      d ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
      (h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) (A p) l i d.1 d.2 =
        C.complexAverage i hi (cfg l p) d.1 d.2)
    (hrows : ∀ m < P.depth, ∀ p ∈ Q, ∀ h : ord + m < n, ∃ u η, (T m).b = max u η ∧
      (Rₘ m).IsLinkExponent G (src m p h) u ∧
      h𝒳.StageSharedCells hX hL 𝔫 m ((T m).base p) θ (f m p) (κ (m + 1) p)
        (paste m p) (src m p h) ((T m).exponent p) η)
    (hanRows : ∀ m < P.depth, ∀ i hi, ∀ d ∈ (Rₘ m).D'.layerBonds i hi,
      d ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i d.1 d.2) Q ∧
        ∀ p ∈ Qℝ, (T m).exponent p i d.1 d.2 ∈ G.lie)
    (hparent : ∀ m < P.depth, ∀ p, ((T m).base p).config = (T (m + 1)).config p)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hform : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ (m + 1)).Y,
      unitNorm U.toConfig ((T m).base p).form ((Rₘ (m + 1)).D.spacingAt x) x ≤
        (T (m + 1)).nextForm Cl Cfl)
    (hprod : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).plusSites, x ∉ (Rₘ (m + 1)).Y →
      ∀ μ y, dinf x y ≤ 1 → ((T m).base p).form μ y =
        movedForm (C.spacing 0) ((T (m + 1)).field p) ((T (m + 1)).base p).form μ y)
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
        ∀ p ∈ Q, ∃ (B : MinimiserCentre G C.toScales) (g w : Site C.size → GLN) (η : ℝ),
          (T m).transform p = (fun y ↦ w y * g y) ∧
          (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g B ∧
          (∀ x ∈ (Rₘ m).Y, w (SmallFieldBlocks.bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
            ‖(w (SmallFieldBlocks.bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
          0 ≤ η ∧ δ + η ≤ ϑ ∧ EqOnBondsIn (Rₘ m).Y (cfg m p)
            ((Rₘ m).D'.minimiserAt 𝔫.cubeTest.hG (Rₘ m).Y B (C.complexAverages (cfg m p)))) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, isReady m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 :=
  ready_run_of_shared_data_of_form_control («T» := T) («f» := f) («z» := z)
    (b := b) («δ₂» := δ₂) hl hfl hϑ hϑ' hR hN hinit hlast hresN hθ ht hs hsum hτ
    hpay hflow hb hmove hf hg he hfields (.inl hsm) hana havg hrows hanRows hparent hbase
    hform hprod hgauge hreal hcol href hcentre hδ hsmall hsizes hlink

end CoreLean.WilsonLoop.Label.AreSmallOld

module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsMaps
public import CoreLean.WilsonLoop.Core.LayerRowsFamily

/-!
# Holomorphic values of the stage frames for the third configuration

The frame in `lem:stage-frame` (ii) is read on its punctured support.
`IsAnalyticStageFrameValues` adds holomorphy there to the identity and the
reality assertions of `IsStageFrameValues`. In the chart of the logarithm
the field clause follows from the other three analytic families.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open AverageHolo SequenceIndex Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

section Values

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X Y₁ : Finset (C.pi n ℓ.ord_le).Idx}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E} {p : E}
  {c W : E → Config N C.size} {a : E → Form1 N C.size}
  {k : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Y₀" X:arg => Label.stageFrameSupport ℓ (ROperationParams.toOperationParams P) 𝒳 X 0

variable (ℓ P 𝒳 X G Q Qℝ c W a k) in
/-- The analytic part of the stage frame on the very same bonds and sites
as the identity and reality conditions of `lem:stage-frame` (ii). -/
structure IsAnalyticStageFrameValues : Prop extends IsStageFrameValues G ℓ P 𝒳 X Q Qℝ c W a k where
  field_analytic : ∀ b ∈ bondsIn (Y₀ X), AnalyticOnNhd ℂ (fun p ↦ a p b.1 b.2) Q
  gauge_analytic : ∀ x ∈ Y₀ X, AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q

/-- A constant frame works even when the common configuration varies. -/
theorem isAnalyticStageFrameValues_zero (ℓ : Label C n) (P : ROperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (G : GaugeGroup N) (Q Qℝ : Set E) (W : E → Config N C.size) :
    IsAnalyticStageFrameValues G ℓ P 𝒳 X Q Qℝ W W 0 1 where
  toIsStageFrameValues := isStageFrameValues_zero ℓ P 𝒳 X G Q Qℝ W
  field_analytic := fun _ _ _ _ ↦ analyticAt_const
  gauge_analytic := fun _ _ _ _ ↦ analyticAt_const

/-- On a single bond we can recover the field from the two configurations
and the gauge, using the principal logarithm. Only a neighbourhood of the
parameter and the two end values of the gauge enter. -/
theorem IsStageFrameValues.analyticAt_field
    (H : IsStageFrameValues G ℓ P 𝒳 X Q Qℝ c W a k) (hp : Q ∈ 𝓝 p)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (Y₀ X))
    (hc : AnalyticAt ℂ (fun q ↦ (c q b.1 b.2 : Mat)) p)
    (hW : AnalyticAt ℂ (fun q ↦ (W q b.1 b.2 : Mat)) p)
    (hk : ∀ x ∈ Y₀ X, AnalyticAt ℂ (fun q ↦ (k q x : Mat)) p)
    (ha : ∀ᶠ q in 𝓝 p, C.spacing 0 * ‖a q b.1 b.2‖ < Real.log 2) :
    AnalyticAt ℂ (fun q ↦ a q b.1 b.2) p := by
  let V : E → Config N C.size := fun q ↦ (c q).gauge (k q)⁻¹
  have hV : AnalyticAt ℂ (fun q ↦ (V q b.1 b.2 : Mat)) p := by
    simp only [V, Config.gauge, Pi.inv_apply, inv_inv, Units.val_mul]
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    exact ((RelativeAverage.inv_analyticAt (hk _ hx)).fun_mul hc).fun_mul (hk _ hy)
  have he (q) (hq : q ∈ Q) : V q b.1 b.2 =
      expU (Complex.I • ((C.spacing 0 : ℂ) • a q b.1 b.2)) * W q b.1 b.2 := by
    have h := (H.eq_gauge q hq).gauge (u := (k q)⁻¹) (v := (k q)⁻¹) (fun _ _ ↦ rfl)
    rw [Config.gauge_gauge_inv] at h
    rw [smul_smul]
    exact h b hb
  have hs := C.spacing_pos 0
  have hsmall : ∀ᶠ q in 𝓝 p, ‖(C.spacing 0 : ℂ) • a q b.1 b.2‖ < Real.log 2 := by
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le] using ha
  have hlog : ‖((V p b.1 b.2 * (W p b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    rw [he p (mem_of_mem_nhds hp), mul_inv_cancel_right, expU_val]
    exact norm_exp_sub_one_lt_one (by rw [norm_I_smul]; exact hsmall.self_of_nhds)
  have hrow := analyticAt_bondRows (V := V) (V₀ := W) (b := b) hV hW hlog
  refine AnalyticAt.congr (hrow.fun_const_smul (c := (C.spacing 0 : ℂ)⁻¹)) ?_
  filter_upwards [hp, hsmall] with q hq hq'
  rw [bondRows_eq_of_eq_expU_mul hq' (he q hq), inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hs.ne')]

/-- Construct the two analytic clauses on an open parameter set from the
holomorphy of the configurations and the gauge, in the small chart. -/
theorem IsStageFrameValues.analytic_of_small
    (H : IsStageFrameValues G ℓ P 𝒳 X Q Qℝ c W a k) (hQ : IsOpen Q)
    (hc : ∀ b ∈ bondsIn (Y₀ X), AnalyticOnNhd ℂ (fun p ↦ (c p b.1 b.2 : Mat)) Q)
    (hW : ∀ b ∈ bondsIn (Y₀ X), AnalyticOnNhd ℂ (fun p ↦ (W p b.1 b.2 : Mat)) Q)
    (hk : ∀ x ∈ Y₀ X, AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q)
    (ha : ∀ p ∈ Q, ∀ b ∈ bondsIn (Y₀ X), C.spacing 0 * ‖a p b.1 b.2‖ < Real.log 2) :
    IsAnalyticStageFrameValues G ℓ P 𝒳 X Q Qℝ c W a k where
  toIsStageFrameValues := H
  field_analytic := fun b hb p hp ↦ H.analyticAt_field (hQ.mem_nhds hp) hb
    (hc b hb p hp) (hW b hb p hp) (fun x hx ↦ hk x hx p hp)
    (Filter.eventually_of_mem (hQ.mem_nhds hp) fun q hq ↦ ha q hq b hb)
  gauge_analytic := hk

/-- Restriction along an analytic family of pairs. Real points of the
family are mapped to real parameters, as needed for the second assertion
of `prop:third-configuration`. -/
theorem IsAnalyticStageFrameValues.comp
    (H : IsAnalyticStageFrameValues G ℓ P 𝒳 X Q Qℝ c W a k)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S Sℝ : Set F} {f : F → E}
    (hf : AnalyticOnNhd ℂ f S) (h : Set.MapsTo f S Q) (hr : Set.MapsTo f Sℝ Qℝ) :
    IsAnalyticStageFrameValues G ℓ P 𝒳 X S Sℝ (c ∘ f) (W ∘ f) (a ∘ f) (k ∘ f) where
  eq_gauge := fun _ hp ↦ H.eq_gauge _ (h hp)
  field_mem := fun _ hp ↦ H.field_mem _ (h hp)
  gauge_mem := fun _ hp ↦ H.gauge_mem _ (h hp)
  field_real := fun _ hp ↦ H.field_real _ (hr hp)
  gauge_real := fun _ hp ↦ H.gauge_real _ (hr hp)
  field_analytic := fun b hb p hp ↦ (H.field_analytic b hb _ (h hp)).comp (hf p hp)
  gauge_analytic := fun x hx p hp ↦ (H.gauge_analytic x hx _ (h hp)).comp (hf p hp)

end Values

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (C.pi n ℓ.ord_le).Idx}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc *
  C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n))
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁

variable [NeZero N] [CompactSpace G.carrier] {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}

local notation "U" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "maps" => LocalisedSetting.AreLinkMaps 𝔖₁ n D₁
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M
local notation "hG₁" =>
  CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

variable {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {r : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
  {adm : FlowBase N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
    Form1 N C.size → ℓ.ChainArguments N → Prop}
  {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
  {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {y : LinkArgument N C.toScales → Form1 N C.size}
  {k : LinkArgument N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
    Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : E → FlowBase N C.toScales} {A : E → ℓ.ChainArguments N}
  {g₀ g₁ : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔄 d₂ : E → Form1 N C.size} {F : E → ThirdSurfaceFields N C}
  {V : E → ComplexData N C.toScales}
  {kX : E → Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {aX : E → Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "second" => IsSecondConfigMap h𝒳 hL 𝔫 R r Y₃ Y₂ z v A₀ θ adm y₃ k₃ y k
local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "H₃" e:arg => ChainArguments.form₃ (A e)
local notation "H₁" e:arg => ChainArguments.form₁ (A e)
local notation "J₂" e:arg => secondPairArgument ℓ P 𝒳 𝔫 R r z Y₂ v A₀ θ (B e) (g₀ e) (A e)
  (y₃ (B e) (𝔄 e) (H₃ e)) (k₃ (B e) (𝔄 e) (H₃ e))
local notation "h₂" e:arg => secondPairTransform ℓ P 𝒳 𝔫 R r z v (A e) (k₃ (B e) (𝔄 e) (H₃ e))
local notation "y₂" e:arg => y (J₂ e)
local notation "k₂" e:arg => k (J₂ e) (h₂ e)
local notation "B₁" e:arg => FlowBase.mk (FlowBase.config (B e)) (FlowBase.form (B e)) (g₁ e)
local notation "u₁" e:arg => thirdTransformOn ℓ P 𝒳 mc (ThirdSurfaceFields.gauge (F e))
  (ThirdSurfaceFields.v (F e)) (thirdCellSites ℓ χ) (kX e) (k₂ e)
local notation "inner₁" e:arg => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 (F e) K₂
  (d₂ e) χ (aX e)
local notation "W₁" e:arg => expMul (C.spacing 0 : ℂ) (inner₁ e)
  (expMul (C.spacing 0 : ℂ) (y₂ e) (FlowBase.config (B e)))
local notation "arg₁" e:arg => thirdData h𝒳 hL 𝔫 (F e) K₂ (d₂ e) χ (aX e) (u₁ e)
  (V e) (B₁ e) (y₂ e) (H₁ e) (k₂ e)
local notation "outGauge" e:arg => thirdGauge h𝒳 hL 𝔫 Y₁ (LinkMaps.move M) (LinkMaps.exponent M)
  (LinkMaps.factor M) (LinkMaps.gauge M) (arg₁ e) (u₁ e)

/-- Holomorphy of the third configuration from the analytic stage frames
for the very same second configuration and at the same parameters. On
real points the projection to `IsStageFrameValues` is the input to
`IsSecondConfigMap.third_real`. -/
theorem IsSecondConfigMap.third_analyticAt_of_frames (H : second)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hR : P.depth + 2 ≤ C.R n)
    (hm : maps) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (τ s : ℝ)
    (hadm : ∀ᶠ e in nhds p, adm (B e) (g₀ e) (𝔄 e) (A e))
    (hJ : ∀ᶠ e in nhds p, ∃ t ≤ ϑ, (𝔖₁).IsLinkArgument n D₁ hG₁ ν U M.centre t ϑ (arg₁ e))
    (hB : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ ((B e).config b.1 b.2 : Mat)) p)
    (h𝔄 : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ 𝔄 e b.1 b.2) p)
    (h₃ : ∀ b ∈ bondsIn (𝔖₃).X, AnalyticAt ℂ (fun e ↦ (H₃ e) b.1 b.2) p)
    (hform : ∀ b ∈ bondsIn (𝔖₂).X, AnalyticAt ℂ (fun e ↦
      AdF1 (fun x ↦ (k₃ (B e) (𝔄 e) (H₃ e) x)⁻¹) (A e).form₂ b.1 b.2) p)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦
      AdF1 (fun x ↦ ((k₂ e) x)⁻¹) (H₁ e) b.1 b.2) p)
    (hcut : ∀ b ∈ bondsIn K₂, AnalyticAt ℂ (fun e ↦ (F e).cutField (d₂ e) b.1 b.2) p)
    (hu : ∀ x ∈ (𝔖₁).Y, x ∈ near₉ →
      AnalyticAt ℂ (fun e ↦ (((F e).gauge x * (F e).v x : GLN) : Mat)) p)
    {Q Qℝ : Set E} {c : Finset (C.pi n ℓ.ord_le).Idx → E → Config N C.size} (hp : p ∈ Q)
    (hv : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsAnalyticStageFrameValues G ℓ P 𝒳 X Q Qℝ (c X)
      (fun e ↦ expMul (C.spacing 0 : ℂ) (y₂ e) (B e).config)
      (fun e ↦ aX e X) (fun e ↦ kX e X))
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → AnalyticAt ℂ (fun e ↦ (V e i b.1 b.2 : Mat)) p)
    (hdef : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi (W₁ p) b ∧
      ‖(((V p).transform (fun x ↦ ((u₁ p) x)⁻¹) i b.1 b.2 *
        (C.complexAverages (W₁ p) i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    (𝔖₁).IsHolomorphicLinkAt (fun e ↦ arg₁ e) p ∧
    (∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ ((u₁ e) x : Mat)) p) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ M.move (arg₁ e) b.1 b.2) p) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      AnalyticAt ℂ (fun e ↦ M.exponent (arg₁ e) i b.1 b.2) p) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ (M.eval τ s (arg₁ e)).field b.1 b.2) p) ∧
    ∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ ((outGauge e) x : Mat)) p := by
  exact H.third_analyticAt (aX := aX) (kX := kX) (d₂ := d₂) (F := F) (V := V)
    (g₁ := g₁) h₁₂ h₂₃ hR hm hc τ s hadm hJ hB h𝔄 h₃ hform hH hcut hu
    (fun X hx hs b hb ↦ (hv X hx hs).field_analytic b hb p hp)
    (fun X hx hs x hy ↦ (hv X hx hs).gauge_analytic x hy p hp) hV hdef

end CoreLean.WilsonLoop.Label.AreSmallOld

module

public import CoreLean.WilsonLoop.Core.ChainSourceUnitsSecond
public import CoreLean.WilsonLoop.Core.ChainSourceBoundsExterior

/-!
# Exterior membership from the configuration estimates

In Core `prop:membership-moves`(i), use the data of the first and second
configurations and the unsplit estimates of `prop:third-configuration`.
There are two distinct constants. Use `b` for the box tests, including
the scaled collar estimate, and `a` for the comparison with the global
and local envelopes. The field of the second link is estimated with a constant
independent of the depth, by `AreChainLinks.hasSecondFieldBound`. For this we use that
the cut-offs do not vanish on the unit cubes of the stages, and `1 ≤ C₃₁`.
The datum of the far box bonds is a part of `𝔇₀` in the proof, by
`withBoxData`. The smallness condition allows `δ'_n` in `𝔇` at every site.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
  {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G} {T : ChainStageData ℓ} {p : MoveExcessParams}

local notation "πₙ" => CubeSystem.pi C n (Label.ord_le ℓ)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n

variable {a K r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "coef" => a + 5 * MoveExcessParams.C₃₁ p * a
local notation "factor" => (6210 + linkSourceConst Cl 1) *
  ((coef) * Scales.L (CubeSystem.toScales C))

variable [NeZero N] [CompactSpace G.carrier] {hr : G.IsLogRadius r}

open LatticeKappa LatticePaths SmallFieldBlocks Transports

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "K₁" => refinedLinkConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) K

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "W₁" => expMul (Scales.spacing (CubeSystem.toScales C) 0 : ℂ)
  (LinkObjects.field Λ₁) (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁)))
local notation "Δ" => movedForm (Scales.spacing (CubeSystem.toScales C) 0)
  (LinkObjects.field Λ₁) (-(LinkArgument.fluctuation (LinkObjects.argument Λ₃)))

variable {Q : PairSpaceParams N C G}
  {X D O B J : Finset (Site C.size)}

local notation "inc₁" => SecondEntryForms.ofMove (Scales.spacing (CubeSystem.toScales C) 0)
  (CorePairSetting.hG (PairSpaceParams.setting Q)) V₁
  (FlowBase.config (LinkArgument.toFlowBase (LinkObjects.argument Λ₁))) (LinkObjects.field Λ₁)

variable {ρ : EvaluationRadii} {Cα : ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)}
  {t ϑ₆ C₂₉ C₃₂ eh u C₂₈ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {data : ThirdPairData N C.toScales} {field : Form1 N C.size}
  {base F : SecondEntryForms N C.size} {v : Site C.size → G.carrier}

local notation "mᵢ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "Mc" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "R₊" => CubeSystem.R C (mᵢ + 1)
local notation "ν₁" => EvaluationRadii.excessRoom ρ (PairSpaceParams.β Q)
  C₂₉ C₃₂ Cα
local notation "moves" => HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (EvaluationRadii.ρ₀ ρ) ν₁
local notation "inner" => chainInnerSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

local notation "width" => chainWidth C n (ROperationParams.toOperationParams P)

open AverageHolo SequenceIndex

variable {σ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s e s₃ : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {B₃ : FlowBase N C.toScales}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {𝔄 : Form1 N C.size} {b ϑbox : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {F₀ : ThirdSurfaceFields N C} {B₀ : Finset (Site C.size)} {d₂ : Form1 N C.size}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "sₕ" => collarSource h𝒳 hL 𝔫 ν Y₁ Y₂ Z Λ₂
local notation "cost" => ChainStageData.KE T * (Scales.L (CubeSystem.toScales C) *
  Real.exp ((1 + 4 * (Scales.L (CubeSystem.toScales C) : ℝ)) * FlowNumbers.rate ν))
local notation "cap₂" => (6210 + linkSourceConst Cl 1) *
  (Scales.L (CubeSystem.toScales C) : ℝ) ^ 2 * b
local notation "K₃" =>
  chainSourceConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl
local notation "K₂" =>
  secondMoveConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) Cfl Cl
local notation "F₂" => secondFieldConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν)
  Cfl Cl (Cβ (FlowNumbers.βd ν))
local notation "fringe" => 2 * K₂ + F₂ * Real.exp (2 * Scales.L (CubeSystem.toScales C) *
  FlowNumbers.rate ν)

/-- Core `prop:membership-moves`(i) on the exterior. The configuration
bounds imply the split, previous-field test, two envelope comparisons,
and raw move tests. The chart and distant-source hypotheses are those
of `membership_moves_outside_of_source_data`. -/
theorem membership_moves_outside_of_configurations
    (D₀ : stages)
    (hform : ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ T p ϑbox χ)
    (hrow : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ T p ϑbox)
    (hθ : ∀ z ∉ siteNbhd hole (7 * (rad)), F₀.θ z = 0)
    (hJ₁ : Λ₁.argument.inner = thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₀ B₀ d₂ χ aX)
    (I : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z C₂₈ T.ς Λ₂.argument g g₀)
    (hY₃ : Cubes.IsUnionOfComponents 𝒳 Y₃)
    (hB : ℓ.IsFirstBoxes P 𝒳 𝔫 σ s Y₃ z Z (expMul (C.spacing 0 : ℂ) 𝔄 B₃.config) e s₃ h₀)
    (hJ₃ : Λ₃.argument.exponent = ℓ.firstExponent P 𝒳 𝔫 σ s z
      (expMul (C.spacing 0 : ℂ) 𝔄 B₃.config))
    (he₀ : 0 ≤ e) (he' : e ≤ T.ς) (hϑ : ϑbox ≤ T.ς)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hK : factor ≤ K) (he : Real.exp (8 * C.L * ν.rate) ≤ a)
    (hc : (2 + a) * (ρ.ρ₀ n + 2 * p.B) ≤ 1 / 10240)
    (h₃₁ : 1 ≤ p.C₃₁)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc z) → T.χ X y ≠ 0)
    (hprev : (fringe) ≤ a)
    (hcoeff : (2 + Cfl + Cβ ν.βd) * ((6210 + linkSourceConst Cl 1) *
      (C₂₈ * (Real.exp ((1 + 4 * (C.L : ℝ)) * ν.rate) * b) *
        (C.L ^ 2 * Real.exp (4 * C.L * ν.rate)))) ≤ a)
    (hglobal : (1 + (cap₂) * C₂₈) * C.L ≤ a)
    (hab : b ≤ a) (hcost : p.C₃₁ * (4 * (cost)) ≤ b)
    (h₂₈ : 1 ≤ C₂₈) (hc' : 10 * p.C₃₁ + b ≤ C₂₈)
    (hb₀ : (C.L : ℝ) ≤ b) (hf : 2 * Cfl * K₃ ≤ b)
    (hrate : p.δ = ν.rate) (herr : p.δ' + p.q ≤ C.M * T.ς)
    (hb : 6 * Real.exp ν.rate * (C₂₈ + p.C₃₁ + p.C₃₁ * T.KE) * (C.M * T.ς + T.r') ≤ p.B)
    (hd₀ : ∀ X ∈ 𝒳, ∀ y, T.χ X y ≠ 0 → P.oldOrder n ≤ ℓ.toDomainSeq.toDomSeq.sc y ∧
      ∀ j, 0 ≤ T.d X y j)
    (hz : (¬ ∃ X ∈ 𝒳, X ⊆ Y₁) → T.KE * (P.depth * T.δmax + p.δ') ≤ p.q)
    (hsize : T.r' = chainThirdSize ℓ P 𝒳 Y₁ T.ς sₕ p.ω p.δ')
    (hl : 5 * p.C₃₁ * (1 + u) ≤ p.K / 2) (hu : (cap₂) ≤ u)
    (h_chain : h𝒳.IsBasedLinkChain hL 𝔫 hr Q.setting.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (h_carrier : G.carrier ≤ G.complexified)
    (h_holder : ν.βd = Q.βd)
    (h_modulus : 0 ≤ Cβ ν.βd)
    (h_one : 1 ≤ K)
    (h_mult : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K)
    (h_log₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (h_log₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h_link : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (h_small : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    (h_small_entry : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + (Cfl + Cβ ν.βd) * K₁ * ϑ₆) ≤ 1)
    (h_coeff : 20 * (C.L : ℝ) ^ 2 * ((Cfl + 1) * K₁) ≤ C₂₉)
    (h_coeff_entry : 5125 * N * ((Cfl + Cβ ν.βd) * K₁) ≤ C₂₉)
    (h_domain : X ⊆ (𝔖₁).Y)
    (h_exterior : D ⊆ O)
    (h_outer : O ⊆ X)
    (h_real : IsGField G data.gaugeField)
    (h_rep : EqOnBondsIn X data.config (expMul (C.spacing 0) data.form data.gaugeField))
    (h_complex : ∀ b ∈ bondsIn X, data.form b.1 b.2 ∈ G.lieC)
    (h_entry : ∀ b ∈ bondsIn X, current (C.spacing 0) Q.setting.hG data.config b.1 b.2 ∈ G.lieC)
    (h_outer_real : EqOnBondsIn O data.gaugeField ((V₁).gauge fun z ↦ v z))
    (h_outer_pair : EqOnBondsIn O data.config ((W₁).gauge fun z ↦ v z))
    (h_outer_field : EqOnBondsIn O data.form (AdF1 (fun z ↦ v z) (movedForm (C.spacing 0) Δ field)))
    (h_outer_K : ∀ x ∈ O, ∀ μ κ, F.K μ κ x = ((base + inc₁).gauge fun z ↦ v z).K μ κ x)
    (h_outer_ψ : ∀ x ∈ O, F.ψ x = ((base + inc₁).gauge fun z ↦ v z).ψ x)
    (h_outer_p : ∀ x ∈ D, ∀ μ, F.p μ x = ((base + inc₁).gauge fun z ↦ v z).p μ x)
    (h_box_real : ∀ b ∈ bondsIn J, data.gaugeForm b.1 b.2 ∈ G.lie)
    (h_box_eq : EqOnBondsIn J data.gaugeField (expMul (C.spacing 0) data.gaugeForm 1))
    (h_box_bound : ∀ x ∈ J, unitNorm 1 data.gaugeForm (C.spacing (P.oldOrder n)) x ≤ C₃₂ * eh)
    (h_box_form : ∀ x ∈ B, unitNorm 1 data.form (C.spacing (P.oldOrder n)) x ≤ C₃₂ * eh)
    (h_box_plaq : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
      hs ((plaq data.gaugeField μ κ x : Mat) - 1) ≤
        C₃₂ * eh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2)
    (h_box_pair : ∀ x ∈ B, ∀ μ κ, μ ≠ κ → plaqCorners x μ κ ⊆ X →
      hs ((plaq data.config μ κ x : Mat) - 1) ≤
        C₃₂ * eh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2)
    (h_forms : F.IsFormOf G (C.spacing 0) data.gaugeField X fun b ↦
      current (C.spacing 0) Q.setting.hG data.config b.1.1 b.1.2)
    (h_box_size : F.IsOfSizeOn data.gaugeField X B (P.oldOrder n) Q.βd (C₃₂ * eh))
    (h : moves) (hcap : ρ.ρ₀ n + 2 * p.B ≤ ϑ₆)
    (hp : p.IsSmall C P.toOperationParams n ρ.ρ₀ ν₁)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hj : j ≤ n)
    (hΩ : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i)
    (hfar : ∀ x ∈ D, BoxDistanceGE ℓ P.toOperationParams 𝒳 x (8 * (C.M : ℝ) * C.R n - 2) →
      ∀ y ∈ (𝔖₁).Y, d1 y x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
      inner y * ρ.ρ₀ n ≤ (p.farBox C n + 4 * (C.L : ℝ) ^ 4 * p.C₃₁ * p.q) *
        (Dₙ).layerProfile n ρ.ρ₀ y)
    (hβ : Q.β ≤ 1 / 4) (hα : 1 ≤ Cα) (hρ : ∀ i ≤ j, ρ.ρ₀ i ≤ Cα * ρ.ρ₁ i)
    (hg₀ : RadiusGrowth ρ.ρ₀) (hg₁ : RadiusGrowth ρ.ρ₁)
    (hpu : HasLayerPlaquettes C (Dₙ).Ω n (𝔖₁).Y (ρ.scaledBounds Q.β n) V₁)
    (hpa : HasLayerPlaquettes C (Dₙ).Ω n (𝔖₁).Y (ρ.scaledBounds Q.β n) Λ₃.argument.before)
    (hfa : ∀ m ≤ n, IsFieldOfSizeOn C.toScales V₁ (𝔖₁).Y (layerOf (Dₙ).Ω n (𝔖₁).Y m) m
      ((ρ.scaledBounds Q.β n).form m) field)
    (hsa : ∀ m ≤ n, base.IsOfSizeOn V₁ (𝔖₁).Y (layerOf (Dₙ).Ω n (𝔖₁).Y m) m Q.βd
      ((ρ.scaledBounds Q.β n).size m))
    (hg : HasLayerGauges C G Q.Br Ω j X (fun i ↦ ρ.θ * ρ.ρ₀ i) V₁)
    (hd : C₂₉ * ϑ₆ ≤ 1 / 32)
    (ha : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, x ∈ D → unitNorm V₁ field (C.spacing i) x ≤ 1 / 512)
    (hout : X \ siteNbhd hole (8 * rad) ⊆ O)
    (hdist : X \ siteNbhd hole ((8 * Mc + 1) * C.L ^ mᵢ) ⊆ D)
    (hnear : B = X ∩ siteNbhd hole (9 * rad))
    (hstrip : X ∩ siteNbhd hole (width / 4) ⊆ J)
    (hbound : B.Nonempty → C.L ≤ R₊ ∧ 0 ≤ eh ∧ eh ≤ ν₁ * ρ.ρ₀ mᵢ ∧
      C₃₂ * eh ≤ 1 / 32) :
    ∃ F, IsLayerPairRep C G Q.βd Q.Br Ω j (ρ.chainBounds Q.β n j)
      (data.pair Q.setting.hG X)
      (fun b ↦ ⟨data.gaugeField b.1.1 b.1.2, h_real _ _⟩) data.form F := by
  -- The hypotheses do not mention `𝔇₀`, so its set of rows is free.
  have D₀' : StageSourceData (P := P) 𝒳 ν Y₁ (h𝒳.withBoxData hL 𝔫 Y₁ T) p := { D₀ with }
  replace hform : ThirdFormEstimates h𝒳 hL 𝔫 ν Y₁ Z Λ₁ (h𝒳.withBoxData hL 𝔫 Y₁ T) p ϑbox χ :=
    { hform with }
  replace hrow : ThirdRowEstimates h𝒳 hL 𝔫 ν Y₁ Λ₁ (h𝒳.withBoxData hL 𝔫 Y₁ T) p ϑbox :=
    { hrow with }
  clear D₀
  rename' D₀' => D₀
  have hβd : ν.βd ∈ Set.Icc (0 : ℝ) 1 :=
    h_holder.symm ▸ ⟨Q.βd_pos.le, Q.βd_lt_one.le⟩
  have H := h_chain.toAreChainLinks
  have hv : ν₁ ≤ 6 := by
    have hL' : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    have hk : 1 ≤ K₁ :=
      one_le_mul_of_one_le_of_one_le (le_max_of_le_left hL') h_one
    have hf : 1 ≤ Cfl + 1 := le_add_of_nonneg_left H.flowConst_nonneg
    have h₂₉ : 1 ≤ C₂₉ := le_trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL'))
      (one_le_mul_of_one_le_of_one_le hf hk)) h_coeff
    exact (ρ.excessRoom_le_one Q.β_lt_one (le_max_of_le_left h₂₉) hα).trans (by norm_num)
  have hL₀ := H.linkConst_nonneg
  have hfl := H.flowConst_nonneg
  have hC := chainSourceConst_nonneg (C := C) (ν := ν) hfl hL₀
  have hm := secondMoveConst_nonneg (C := C) (ν := ν) hfl hL₀
  have hF := secondFieldConst_nonneg (C := C) (ν := ν) hfl hL₀ h_modulus
  have hb' : 0 ≤ b := le_trans (by positivity) hb₀
  have hCl : 0 ≤ linkSourceConst Cl 1 := by unfold linkSourceConst; positivity
  have hu' : 0 ≤ (cap₂) := by positivity
  have hrn := (hp.pos n).le
  have hpB := hp.box
  have htest : (2 + 2 * Cfl * K₃) * (ρ.ρ₀ n + p.B) ≤ 1 / 10240 :=
    (mul_le_mul (add_le_add_right (hf.trans hab) _) (by linarith : ρ.ρ₀ n + p.B ≤
      ρ.ρ₀ n + 2 * p.B) (by positivity) (by have := hb'.trans hab; positivity)).trans hc
  obtain ⟨I₂, h𝔑⟩ := H.moveBoxInputs h hv D₀ I hY₃ hB hJ₃ he₀ he' h₂₈ hc' hb₀ hf htest
    hrate herr hb hd₀ hz hsize hl (hu'.trans hu)
  have h₁₃ := H.subset₁₂.trans H.subset₂₃
  have S₀ := hform.split hrow D₀ h₁₃ hϑ hcost hθ hJ₁
  have hboxes := I₂.moveBoxBounds S₀ D₀ H hβd h_log₂ hδ hrn hu
  have S := hform.split hrow D₀ h₁₃ hϑ (hcost.trans hab) hθ hJ₁
  have hlink : 5 * K₂ * (ρ.ρ₀ n + p.B) ≤ 1 := by
    have hle : K₂ ≤ thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) := by
      unfold thirdLinkConst
      linarith only [hm, hC, mul_nonneg hF (Real.exp_pos (2 * C.L * ν.rate)).le]
    refine le_trans ?_ h_link
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle (by norm_num))
      ((show ρ.ρ₀ n + p.B ≤ ρ.ρ₀ n + 2 * p.B by linarith).trans hcap) (by positivity)
      (mul_nonneg (by norm_num) (hm.trans hle))
  have hβ' : ν.βd ∈ Set.Ioc (0 : ℝ) 1 := h_holder.symm ▸ ⟨Q.βd_pos, Q.βd_lt_one.le⟩
  have hr' : (∃ X ∈ 𝒳, X ⊆ Y₁) →
      T.ς * (C.spacing (P.oldOrder n) / C.spacing n) ≤ T.r' := fun hX ↦ by
    have hs₀ : 0 ≤ sₕ := supOn_nonneg fun _ ↦ LocalisedSetting.linkSource_nonneg
    have := D₀.tail
    have := D₀.datum
    rw [hsize, chainThirdSize, ite_eq_left hX, ← mul_div_assoc]
    linarith
  have hlocal := H.hasSecondFieldBound (T := h𝒳.withBoxData hL 𝔫 Y₁ T) h I D₀ h₂₈ h₃₁ hr' hY
    hone h𝔑 htest hβ' h_modulus h_log₂ hδ hlink hprev hb₀ hf hcoeff
  have hs := H.collar_le_global h I h₂₈ D₀.size h𝔑 htest hb₀ hf h_log₂ hδ
  have hk : 0 ≤ (cap₂) * C₂₈ := mul_nonneg hu' (zero_le_one.trans h₂₈)
  have hsurf := D₀.surface hsize hk hs hglobal
  have href := S.refined_of_moves D₀ hlocal H h hboxes hv hY hδ h_log₁ hβd hK he hc hsurf
    (fun i hi c hl hy he hn hb ↦ D₀.box hsize hk hs hglobal ⟨he, hl, hy, hn, hb⟩ he hb)
  let A : ExteriorMoveData h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ (h𝒳.withBoxData hL 𝔫 Y₁ T) p
      K Q X D O B J := {
    radius := r
    logRadius := hr
    ϑcol := ϑcol
    ϑf := ϑf
    ϑ := ϑ
    Cl := Cl
    Cfl := Cfl
    cg := cg
    Cβ := Cβ
    t := t
    ϑ₆ := ϑ₆
    C₂₉ := C₂₉
    C₃₂ := C₃₂
    eh := eh
    chain := h_chain
    rows := href
    carrier := h_carrier
    holder := h_holder
    modulus := h_modulus
    one := h_one
    mult := h_mult
    log₂ := h_log₂
    log₁ := h_log₁
    link := h_link
    small := h_small
    small_entry := h_small_entry
    coeff := h_coeff
    coeff_entry := h_coeff_entry
    domain := h_domain
    exterior := h_exterior
    outer := h_outer
    data := data
    field := field
    base := base
    F := F
    v := v
    real := h_real
    rep := h_rep
    complex := h_complex
    entry := h_entry
    outer_real := h_outer_real
    outer_pair := h_outer_pair
    outer_field := h_outer_field
    outer_K := h_outer_K
    outer_ψ := h_outer_ψ
    outer_p := h_outer_p
    box_real := h_box_real
    box_eq := h_box_eq
    box_bound := h_box_bound
    box_form := h_box_form
    box_plaq := h_box_plaq
    box_pair := h_box_pair
    forms := h_forms
    box_size := h_box_size }
  exact A.membership_moves_outside h hboxes hcap hp hY hj hΩ hfar hβ hα hρ hg₀
    hg₁ hpu hpa hfa hsa hg hd ha hout hdist hnear hstrip hbound

end CoreLean.WilsonLoop.Label.AreSmallOld

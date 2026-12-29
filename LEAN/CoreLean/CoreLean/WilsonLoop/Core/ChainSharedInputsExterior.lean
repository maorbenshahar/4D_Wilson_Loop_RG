module

public import CoreLean.WilsonLoop.Core.ChainSharedInputsLog
public import CoreLean.WilsonLoop.Core.ChainSourceBoundsExterior

/-!
# Exterior membership with the product logarithm

## Main statements

* `MoveBoxInputs.chainSource_le` bounds the sources everywhere from the raw tests.
* `membership_moves_outside_of_product_log` supplies the two logarithm tests on
  the domains and their forward neighbours.

## Implementation notes

The late bounds in `MoveBoxBounds` already use the logarithm of the second move.
Only the five raw terms are needed to estimate the sources before that step.

## References

Core `eq:chain-sources`, `prop:chain-excess`, `prop:membership-moves`(i).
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
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₃)
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites πₙ Y₁)
local notation "Dₙ" => chainNewSeq h𝒳 hL
local notation "qₗ" => chainUnitRatio h𝒳 hL
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "𝔇₀" => stageSourceAt h𝒳 hL 𝔫 ν Y₁ T p
local notation "𝔇" => DomainSeq.decaySup (LocalisedSetting.D' 𝔖₃) (FlowNumbers.rate ν / 2)
  (fun _ ↦ True) id 𝔇₀
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "rad" => Scales.L (CubeSystem.toScales C) ^
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)) *
  Scales.L (CubeSystem.toScales C) ^
    OperationParams.oldOrder (ROperationParams.toOperationParams P) n

variable {a K r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "stages" => StageSourceData (P := P) 𝒳 ν Y₁ T p
local notation "𝔔" => chainGlobalSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃) (ChainStageData.ς T)
local notation "globalTerm" => fun y ↦ qₗ y * 𝔔 + (MoveExcessParams.ω p + 𝔇 y)
local notation "coef" => a + 5 * MoveExcessParams.C₃₁ p * a
local notation "split₁" => ThirdSourceSplit h𝒳 hL 𝔫 ν Y₁ Y₃ Z Λ₁ T p a

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)
local notation "previous" => HasSecondFieldBound h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ T p a
local notation "factor" => (6210 + linkSourceConst Cl 1) *
  ((coef) * Scales.L (CubeSystem.toScales C))
open LatticeKappa LatticePaths SmallFieldBlocks Transports

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "K₁" => refinedLinkConst (Scales.L (CubeSystem.toScales C)) (FlowNumbers.rate ν) K
variable {ρ : EvaluationRadii} {Cα : ℝ} {j : ℕ} {Ω : ℕ → Finset (Site C.size)}
  {t ϑ₆ C₂₉ C₃₂ eh u C₂₈ : ℝ} {g g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
local notation "raw" => max (max (ChainStageData.r' T) (MoveExcessParams.q p))
  (ChainStageData.ς T + MoveExcessParams.δ' p)
local notation "thirdCap" => 5 * MoveExcessParams.C₃₁ p * (raw) + a * ChainStageData.ς T
local notation "rawCap" => max (C₂₈ * CubeSystem.M C * ChainStageData.ς T) (thirdCap)

/-- The five raw terms of Core `eq:chain-sources` together cost at most
`5 B / 6`. This estimate precedes the use of the link moduli. -/
theorem MoveBoxInputs.chainSource_le {f : ℕ → ℝ} {v : ℝ}
    (I : MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p f a u C₂₈ g g₀)
    (S : split₁) (D : stages)
    (h : HasMoveSources h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₁.cutoff Λ₂.cutoff Λ₃.cutoff
      Λ₁.argument Λ₂.argument Λ₃.argument f v) (hv : v ≤ 6) (x : Site C.size) :
    𝔑 x ≤ f n + 5 * p.B / 6 := by
  have hς := D.size
  have hc := I.nonneg
  have h₂ := I.second.hasInnerBound hc hς
  have h₁ := S.hasInnerBound D I.coeff
  have hb : 0 ≤ (rawCap) := le_max_of_le_left (by positivity)
  have hδ : 0 ≤ ν.rate / 2 := div_nonneg D.rate (by norm_num)
  have hbudget : 6 * (rawCap) ≤ p.B := by
    refine le_trans ?_ I.allowance
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_exp hδ)) (le_max_left _ _) hb (by positivity)
  have hd (z) : Real.exp (-(ν.rate / 2) * (𝔖₃).D'.siteDist x z) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 hδ) ((𝔖₃).D'.siteDist_nonneg _ _))
  refine (h.chainSource_le x).trans (add_le_add ?_ ?_)
  · have hn : 0 ≤ (Dₙ).layerProfile n f x := mul_nonneg (by positivity) (h.profile.nonneg _)
    refine (mul_le_of_le_one_left hn (by linarith only [hv])).trans ?_
    exact (mul_le_of_le_one_left (h.profile.nonneg _) (pow_le_one₀ (by norm_num)
      (by norm_num))).trans (h.profile.mono _ _
        (h𝒳.sc_le_of_Ω_subset hL (D := Dₙ) (fun _ ↦ subset_rfl) x) le_rfl)
  · unfold chainInnerSource LocalisedSetting.fieldSource
    refine le_trans ?_ (show (rawCap) + (rawCap) + ((rawCap) + (rawCap) + (rawCap)) ≤
      5 * p.B / 6 by linarith only [hbudget])
    refine add_le_add (add_le_add ((DomainSeq.decaySup_le_iff hb).2 fun y hy ↦ ?_)
      ((DomainSeq.decaySup_le_iff hb).2 fun y hy ↦ ?_))
      ((DomainSeq.decaySup_le_iff (add_nonneg (add_nonneg hb hb) hb)).2 fun c _ ↦ ?_)
    · exact (mul_le_mul_of_nonneg_left (le_max_of_le_left (h₂.form y hy))
        (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hb (hd _))
    · exact (mul_le_mul_of_nonneg_left (le_max_of_le_right (h₁.form y hy))
        (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hb (hd _))
    · exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_max_of_le_left (I.first c))
        (le_max_of_le_left (h₂.exponent c))) (le_max_of_le_right (h₁.exponent c)))
        (Real.exp_nonneg _)).trans
          (mul_le_of_le_one_left (add_nonneg (add_nonneg hb hb) hb) (hd _))

variable [NeZero N] [CompactSpace G.carrier] {hr : G.IsLogRadius r}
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

variable {data : ThirdPairData N C.toScales} {field : Form1 N C.size}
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
local notation "rawBoxes" => MoveBoxInputs h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z Λ₂ Λ₃ T p
  (EvaluationRadii.ρ₀ ρ) a u C₂₈ g g₀

/-- Core `prop:membership-moves`(i) outside the hole. The two branch choices
are needed only off the sites controlled by the unweighted move bounds. -/
theorem membership_moves_outside_of_product_log
    (S : split₁) (D₀ : stages) (I : previous) (I₂ : rawBoxes)
    (hδ : 4 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hK : factor ≤ K) (he : Real.exp (8 * C.L * ν.rate) ≤ a)
    (hu : (6210 + linkSourceConst Cl 1) * (C.L : ℝ) ^ 2 * a ≤ u)
    (hc : (2 + a) * (ρ.ρ₀ n + 2 * p.B) ≤ 1 / 10240)
    (hsurf : ∀ y ∈ (𝔖₁).plusSites, y ∈ siteNbhd hole (8 * (rad)) →
      T.r' ≤ a * (globalTerm) y)
    (hbox : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL T.χ i hi b → i < n →
      (∃ X, ∃ hX : X ∈ 𝒳, b ∈ (h𝒳 X hX).boxBonds hL i hi) →
      (if b ∈ C.bondsMeeting i hi (siteNbhd hole (9 * (rad))) then T.r'
        else T.ς * C.spacing i / C.spacing n + p.δ') ≤
          a * (globalTerm) ((C.cells i hi).centre b.2))
    (h_chain : h𝒳.IsBasedLinkChain hL 𝔫 hr Q.setting.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
    (h_carrier : G.carrier ≤ G.complexified)
    (h_holder : ν.βd = Q.βd)
    (h_modulus : 0 ≤ Cβ ν.βd)
    (h_one : 1 ≤ K)
    (h_mult : thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) ≤ K)
    (h_prod₂ : (𝔖₂).UsesProductLogOff Λ₂.cutoff Λ₂.argument Λ₂.move)
    (h_prod₁ : (𝔖₁).UsesProductLogOff Λ₁.cutoff Λ₁.argument Λ₁.move)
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
  have hbudget (y) (_ : y ∈ (𝔖₃).Y) : 𝔑 y ≤ ϑ₆ := by
    exact (I₂.chainSource_le S D₀ h hv y).trans (by linarith only [hcap, hp.box])
  obtain ⟨-, h₂, h₁⟩ := H.isLogMove_iff h_modulus hbudget h_link
  exact membership_moves_outside_of_source_data S D₀ I I₂ hδ hK he hu hc hsurf hbox
    h_chain h_carrier h_holder h_modulus h_one h_mult (h₂.mpr h_prod₂) (h₁.mpr h_prod₁)
    h_link h_small h_small_entry h_coeff h_coeff_entry h_domain h_exterior h_outer h_real
    h_rep h_complex h_entry h_outer_real h_outer_pair h_outer_field h_outer_K h_outer_ψ
    h_outer_p h_box_real h_box_eq h_box_bound h_box_form h_box_plaq h_box_pair h_forms
    h_box_size h hcap hp hY hj hΩ hfar hβ hα hρ hg₀ hg₁ hpu hpa hfa hsa hg hd ha hout
    hdist hnear hstrip hbound

end CoreLean.WilsonLoop.Label.AreSmallOld

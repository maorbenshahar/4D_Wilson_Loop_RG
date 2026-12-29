module

public import CoreLean.WilsonLoop.Core.ThirdConfigClosedRows
public import CoreLean.WilsonLoop.Core.ChainSecondHolomorphic

/-!
# Holomorphy and reality at the third link

The choices in the cut-offs are independent of the parameter. For the exponent
only the exceptional rows require an average chart. The logarithm on those rows
is controlled by the same comparison as in the size estimate.

## References

Core `prop:third-configuration`, `eq:third-objects`, `lem:chain-link`, `lem:collar-flow`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports SequenceIndex

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (C.pi n ℓ.ord_le).Idx}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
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

section Surface

variable {μ : Fin 4} {x : Site C.size}

/-- The four logarithm charts for the two fields and their difference on
a single surface bond of `eq:third-objects`. -/
def InThirdSurfaceCharts (F : ThirdSurfaceFields N C) (d₂ : Form1 N C.size)
    (r : ℝ) (μ : Fin 4) (x : Site C.size) : Prop :=
  C.spacing 0 * ‖AdF1 (F.w''')⁻¹ F.H'' μ x‖ + C.spacing 0 * ‖F.H''' μ x‖ < r ∧
  C.spacing 0 * ‖AdF1 (F.w'' * F.w''')⁻¹ F.H' μ x‖ + C.spacing 0 *
    ‖movedForm (C.spacing 0) (AdF1 (F.w''')⁻¹ F.H'') F.H''' μ x‖ < r ∧
  C.spacing 0 * ‖AdF1 F.v d₂ μ x‖ + C.spacing 0 *
    ‖scaleForm (fun z ↦ (1 - F.θ z : ℂ)) F.a μ x‖ < r ∧
  C.spacing 0 * ‖F.field μ x‖ + C.spacing 0 * ‖(-F.secondField d₂) μ x‖ < r

/-- At the zero fields all four charts are available, for every radius. -/
theorem inThirdSurfaceCharts_zero {r : ℝ} (hr : 0 < r) :
    InThirdSurfaceCharts (N := N) (C := C) ⟨0, 0, 1, 0, 0, 0, 1, 1, 1⟩ 0 r μ x := by
  simp [InThirdSurfaceCharts, ThirdSurfaceFields.field, ThirdSurfaceFields.secondField,
    AdF1_zero, movedForm_apply, psi, hr]

private theorem analyticAt_thirdAd {g : E → GLN} {A : E → Mat}
    (hg : AnalyticAt ℂ (fun e ↦ (g e : Mat)) p) (hA : AnalyticAt ℂ A p) :
    AnalyticAt ℂ (fun e ↦ Ad (g e) (A e)) p :=
  (hg.fun_mul hA).fun_mul (RelativeAverage.inv_analyticAt hg)

/-- Holomorphy of `κ₁ v`, `T₁`, the second field and the surface part of the
inner move, from the three fields and gauges of `prop:third-inside`. -/
theorem third_surface_analyticAt {F : E → ThirdSurfaceFields N C} {d₂ : E → Form1 N C.size}
    (hθ : ∀ e, (F e).θ x = (F p).θ x)
    (hv : AnalyticAt ℂ (fun e ↦ ((F e).v x : Mat)) p)
    (ha : AnalyticAt ℂ (fun e ↦ (F e).a μ x) p)
    (hd : AnalyticAt ℂ (fun e ↦ d₂ e μ x) p)
    (hw₁ : AnalyticAt ℂ (fun e ↦ ((F e).w' x : Mat)) p)
    (hw₂ : AnalyticAt ℂ (fun e ↦ ((F e).w'' x : Mat)) p)
    (hw₃ : AnalyticAt ℂ (fun e ↦ ((F e).w''' x : Mat)) p)
    (h₁ : AnalyticAt ℂ (fun e ↦ (F e).H' μ x) p)
    (h₂ : AnalyticAt ℂ (fun e ↦ (F e).H'' μ x) p)
    (h₃ : AnalyticAt ℂ (fun e ↦ (F e).H''' μ x) p)
    (hc : InThirdSurfaceCharts (F p) (d₂ p) (Real.log 2) μ x) :
    AnalyticAt ℂ (fun e ↦ (((F e).gauge x * (F e).v x : GLN) : Mat)) p ∧
    AnalyticAt ℂ (fun e ↦ (F e).field μ x) p ∧
    AnalyticAt ℂ (fun e ↦ (F e).secondField (d₂ e) μ x) p ∧
    AnalyticAt ℂ (fun e ↦ (F e).cutField (d₂ e) μ x) p := by
  have hww : AnalyticAt ℂ (fun e ↦ (((F e).w'' x * (F e).w''' x : GLN) : Mat)) p :=
    hw₂.fun_mul hw₃
  have hf : AnalyticAt ℂ (fun e ↦ (F e).field μ x) p := by
    unfold ThirdSurfaceFields.field
    refine analyticAt_movedForm (C.spacing_pos _) ?_ ?_ hc.2.1
    · exact analyticAt_thirdAd (RelativeAverage.inv_analyticAt hww) h₁
    exact analyticAt_movedForm (C.spacing_pos _)
      (analyticAt_thirdAd (RelativeAverage.inv_analyticAt hw₃) h₂) h₃ hc.1
  have hs : AnalyticAt ℂ (fun e ↦ (F e).secondField (d₂ e) μ x) p := by
    unfold ThirdSurfaceFields.secondField
    refine analyticAt_movedForm (C.spacing_pos _) (analyticAt_thirdAd hv hd) ?_ hc.2.2.1
    change AnalyticAt ℂ (fun e ↦ (1 - (F e).θ x : ℂ) • (F e).a μ x) p
    simp only [hθ]
    exact ha.fun_const_smul
  refine ⟨((hw₁.fun_mul hw₂).fun_mul hw₃).fun_mul hv, hf, hs, ?_⟩
  have hΨ := analyticAt_movedForm (C.spacing_pos 0) (A := fun e ↦ (F e).field)
    (𝔄 := fun e ↦ -(F e).secondField (d₂ e)) hf hs.fun_neg hc.2.2.2
  simp only [ThirdSurfaceFields.cutField, Pi.neg_apply, innerForm, neg_neg, hθ]
  exact (analyticAt_thirdAd (RelativeAverage.inv_analyticAt hv) hΨ).fun_const_smul

/-- The same four surface products at a real argument. -/
theorem third_surface_real {F : ThirdSurfaceFields N C} {d₂ : Form1 N C.size}
    (hG : G.LieInput) (hv : F.v x ∈ G.carrier) (ha : F.a μ x ∈ G.lie)
    (hd : d₂ μ x ∈ G.lie) (hw₁ : F.w' x ∈ G.carrier) (hw₂ : F.w'' x ∈ G.carrier)
    (hw₃ : F.w''' x ∈ G.carrier) (h₁ : F.H' μ x ∈ G.lie)
    (h₂ : F.H'' μ x ∈ G.lie) (h₃ : F.H''' μ x ∈ G.lie)
    (hc : InThirdSurfaceCharts F d₂ (1 / 10) μ x) :
    F.gauge x * F.v x ∈ G.carrier ∧ F.field μ x ∈ G.lie ∧
    F.secondField d₂ μ x ∈ G.lie ∧ F.cutField d₂ μ x ∈ G.lie := by
  have hf : F.field μ x ∈ G.lie := by
    unfold ThirdSurfaceFields.field
    exact movedForm_mem_lie hG (C.spacing_pos _)
      (GaugeGroup.Ad_mem_lie (inv_mem (mul_mem hw₂ hw₃)) h₁)
      (movedForm_mem_lie hG (C.spacing_pos _) (GaugeGroup.Ad_mem_lie (inv_mem hw₃) h₂) h₃ hc.1)
      hc.2.1
  have hs : F.secondField d₂ μ x ∈ G.lie := by
    unfold ThirdSurfaceFields.secondField
    refine movedForm_mem_lie hG (C.spacing_pos _) (GaugeGroup.Ad_mem_lie hv hd) ?_ hc.2.2.1
    change (1 - F.θ x : ℂ) • F.a μ x ∈ G.lie
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using G.smul_mem_lie ha (1 - F.θ x)
  refine ⟨mul_mem (mul_mem (mul_mem hw₁ hw₂) hw₃) hv, hf, hs, ?_⟩
  simp only [ThirdSurfaceFields.cutField, Pi.neg_apply, innerForm, neg_neg]
  exact G.smul_mem_lie (GaugeGroup.Ad_mem_lie (inv_mem hv)
    (movedForm_mem_lie hG (C.spacing_pos _) hf (G.neg_mem_lie hs) hc.2.2.2)) _

end Surface

section Exponent

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- The logarithm of an exceptional row is in its chart under the common
comparison bound used in `third_configuration_of_layer_data`. -/
theorem IsThirdExponentBond.log_chart (hb : h𝒳.IsThirdExponentBond hL χ i hi b)
    {F : ThirdSurfaceFields N C}
    {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN} {k₂ : Site C.size → GLN}
    {V : ComplexData N C.toScales} {W : Config N C.size}
    (hcomp : ∃ t ≤ (1 / 1024 : ℝ), IsThirdRowComparison G t
      (V.transform (fun x ↦ (h𝒳.thirdTransform hL mc F.gauge F.v χ kX k₂ x)⁻¹) i b.1 b.2)
      (C.complexAverages W i b.1 b.2)) :
    ‖((V.transform (fun x ↦ (thirdTransformAt ℓ P 𝒳 mc F.gauge F.v χ kX k₂ x)⁻¹) i b.1 b.2 *
      (C.complexAverages W i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
  obtain ⟨t, ht, h⟩ := hcomp
  rw [thirdTransformAt_row (F := F) hb]
  exact (h.quotient (by linarith)).2.trans_lt (by linarith)

/-- Holomorphy of the third logarithm, including the identically zero rows. -/
theorem analyticAt_thirdExponent {h : E → Site C.size → GLN}
    {V : E → ComplexData N C.toScales} {W : E → Config N C.size}
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hh : ∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ (h e x : Mat)) p)
    (hV : h𝒳.IsThirdExponentBond hL χ i hi b →
      AnalyticAt ℂ (fun e ↦ (V e i b.1 b.2 : Mat)) p)
    (hW : ∀ d ∈ bondsIn (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ (W e d.1 d.2 : Mat)) p)
    (hdef : h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi (W p) b ∧
      ‖(((V p).transform (fun x ↦ (h p x)⁻¹) i b.1 b.2 *
        (C.complexAverages (W p) i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun e ↦ h𝒳.thirdExponent hL χ (h e) (V e) (W e) i b.1 b.2) p := by
  by_cases H : h𝒳.IsThirdExponentBond hL χ i hi b
  swap
  · simp only [thirdExponent_eq_zero H]
    exact analyticAt_const
  obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hy
  have he : ∃ hi, h𝒳.IsThirdExponentBond hL χ i hi (b.1, b.2) := ⟨hi, H⟩
  simp only [thirdExponent, ite_eq_left he]
  refine analyticAt_bondRows (V := fun e ↦ (V e).transform (fun x ↦ (h e x)⁻¹) i)
    (V₀ := fun e ↦ C.complexAverages (W e) i) ?_ ?_ (hdef H).2
  · simp only [ComplexData.transform, dite_eq_left hi, inv_inv, Units.val_mul]
    exact ((RelativeAverage.inv_analyticAt (hh _ hl)).fun_mul (hV H)).fun_mul (hh _ hr)
  · simp only [Scales.complexAverages_of_le _ hi]
    exact (hdef H).1.analyticAt fun d hd ↦ hW d (bondsIn_mono (third_cells hc hb hy) hd)

/-- At a real argument, unitarity of the two rows brings the complex
Lie algebra value of the link argument into the real Lie algebra. -/
theorem thirdExponent_mem_lie {h : Site C.size → GLN} {V : ComplexData N C.toScales}
    {W : Config N C.size} (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hh : ∀ x ∈ (𝔖₁).Y, h x ∈ G.carrier)
    (hV : h𝒳.IsThirdExponentBond hL χ i hi b → V i b.1 b.2 ∈ G.carrier)
    (hW : ∀ d ∈ bondsIn (𝔖₁).Y, W d.1 d.2 ∈ G.carrier)
    (hdef : h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi W b ∧
      ‖((V.transform (fun x ↦ (h x)⁻¹) i b.1 b.2 *
        (C.complexAverages W i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hE : h𝒳.thirdExponent hL χ h V W i b.1 b.2 ∈ G.lieC) :
    h𝒳.thirdExponent hL χ h V W i b.1 b.2 ∈ G.lie := by
  by_cases H : h𝒳.IsThirdExponentBond hL χ i hi b
  swap
  · rw [thirdExponent_eq_zero H]
    exact G.zero_mem_lie
  obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hy
  rw [thirdExponent, ite_eq_left ⟨hi, H⟩] at hE ⊢
  refine bondRows_mem_lie hE (hdef H).2 (G.unitary _ ?_) ?_
  · simp only [ComplexData.transform, dite_eq_left hi, inv_inv]
    exact mul_mem (mul_mem (inv_mem (hh _ hl)) (hV H)) (hh _ hr)
  · rw [Scales.complexAverages_of_le _ hi]
    exact (hdef H).1.mem_unitaryGroup fun d hd ↦
      G.unitary _ (hW d (bondsIn_mono (third_cells hc hb hy) hd))

end Exponent

variable [NeZero N] [CompactSpace G.carrier] {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {ϑcol ϑf ϑ Cl Cfl cg τ s : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}

local notation "U" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "maps" => LocalisedSetting.AreLinkMaps 𝔖₁ n D₁
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  ν ϑcol ϑf ϑ Cl Cfl cg Cβ U M
local notation "hG₁" =>
  CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

section Charts

variable {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {I : FlowArgument N C.toScales}
  {Z₂ : MinimiserCentre G C.toScales} {y₂ : Form1 N C.size}
  {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {α τ₂ s₂ : ℝ}

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "pre" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config (FlowArgument.toFlowBase I))
local notation "cost" => (1 + Cfl * s₂) * τ₂ + Cfl * s₂
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "moves" => DomainSeq.exists_complexAverage_eq_of_two_moves hr₁ hG₁
  (Scales.L (CubeSystem.toScales C))

/-- The average chart required for the logarithm of the third link.
The two moves are the second field over the reference configuration and
the inner move of the third link. The estimate applies on every row of
the refinement whose ends lie in its domain. -/
theorem third_average_defined {J : LinkArgument N C.toScales} {Z₁ : MinimiserCentre G C.toScales}
    (hsub : Y₁ ⊆ Y₂) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hU : IsReferenceField 𝔖₁ hG₁ α U) (hα : 0 ≤ α) (hα' : α ≤ (moves).choose)
    (hf : (𝔖₂).IsCollarFlow hG₁ ν Cfl cg Cβ U₂ Z₂ α τ₂ I y₂ g₂)
    (hsrc : (𝔖₂).IsFlowSource ν.rate s₂ U₂ I.move I.exponent)
    (hJ : (𝔖₁).IsLinkArgument n D₁ hG₁ ν U Z₁ τ s J)
    (hcost : 0 ≤ cost) (hs : 0 ≤ s) (hsmall : cost + s ≤ (moves).choose)
    (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    C.IsAverageDefined i hi (expMul (C.spacing 0 : ℂ) J.inner pre) b := by
  obtain ⟨A, hW, hA⟩ := third_prelink_move hsub hf hsrc.norm_le
  have hcell := third_cells hc hb hy
  have hb' := Scales.bondsMeeting_mono ((𝔖₁).Ω_subset i)
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)
  refine ((moves).choose_spec.2.choose_spec.2 (S := C.toScales) rfl C.two_le_mT
    ℓ.toDomainSeq C.two_mul_L_le_mul_pow_eM hα hα' hU.mem_regularFields hcost hs hsmall hA ?_
    (hW.expMul (C.spacing 0 : ℂ) J.inner) hi hb' (hcell.trans (𝔖₁).Y_subset_X) hcell).1
  intro c hc
  have hx := (mem_bondsIn.1 hc).1
  refine ⟨hJ.inner_mem c (bondsIn_mono (𝔖₁).Y_subset_X hc), ?_⟩
  obtain ⟨s₁, t, hst, hle, ht, -⟩ := hJ.exists_le
  have hnorm := hle c.2 hx
  have hinner := (le_add_of_nonneg_left LocalisedSetting.weightedUnitNorm_nonneg).trans
    ((le_add_of_nonneg_right LocalisedSetting.unitNormOn_nonneg).trans hnorm)
  have h := (LocalisedSetting.le_weightedUnitNorm ((𝔖₁).Y_subset_plusSites hx)).trans hinner
  rw [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h
  exact (mul_norm_le_unitNorm ((𝔖₁).D.spacingAt_pos _).le c.1).trans
    (h.trans ((le_add_of_nonneg_right ht).trans hst))

end Charts

section Analytic

variable {F : E → ThirdSurfaceFields N C} {B : E → FlowBase N C.toScales}
  {d₂ y₂ H₁ : E → Form1 N C.size} {k₂ : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {V : E → ComplexData N C.toScales}
  {kX : E → Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {aX : E → Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "h₁" e:arg => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge (F e))
  (ThirdSurfaceFields.v (F e)) χ (kX e) (k₂ e)
local notation "inner₁" e:arg => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 (F e) K₂
  (d₂ e) χ (aX e)
local notation "W₁" e:arg => expMul (C.spacing 0 : ℂ) (inner₁ e)
  (expMul (C.spacing 0 : ℂ) (y₂ e) (FlowBase.config (B e)))
local notation "J₁" e:arg => thirdData h𝒳 hL 𝔫 (F e) K₂ (d₂ e) χ (aX e) (h₁ e)
  (V e) (B e) (y₂ e) (H₁ e) (k₂ e)
local notation "k₁" e:arg => thirdGauge h𝒳 hL 𝔫 Y₁ (LinkMaps.move M) (LinkMaps.exponent M)
  (LinkMaps.factor M) (LinkMaps.gauge M) (J₁ e) (h₁ e)

section

variable {u : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "arg₁" e:arg => thirdData h𝒳 hL 𝔫 (F e) K₂ (d₂ e) χ (aX e) (u e)
  (V e) (B e) (y₂ e) (H₁ e) (k₂ e)
local notation "outGauge" e:arg => thirdGauge h𝒳 hL 𝔫 Y₁ (LinkMaps.move M) (LinkMaps.exponent M)
  (LinkMaps.factor M) (LinkMaps.gauge M) (arg₁ e) (u e)

/-- Holomorphy in `prop:third-configuration` with a parameter-dependent
site gauge and the chart of the logarithm only on exceptional rows. -/
theorem third_objects_analyticAt_of_gauge (hm : maps) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (τ s : ℝ)
    (hJ : ∀ᶠ e in nhds p, ∃ t ≤ ϑ, (𝔖₁).IsLinkArgument n D₁ hG₁ ν U M.centre t ϑ (arg₁ e))
    (hB : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ ((B e).config b.1 b.2 : Mat)) p)
    (hy₂ : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ y₂ e b.1 b.2) p)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦
      AdF1 (fun x ↦ (k₂ e x)⁻¹) (H₁ e) b.1 b.2) p)
    (hcut : ∀ b ∈ bondsIn K₂, AnalyticAt ℂ (fun e ↦ (F e).cutField (d₂ e) b.1 b.2) p)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), χ X b.2 ≠ 0 →
      AnalyticAt ℂ (fun e ↦ aX e X b.1 b.2) p)
    (hh : ∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ (u e x : Mat)) p)
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → AnalyticAt ℂ (fun e ↦ (V e i b.1 b.2 : Mat)) p)
    (hdef : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi (W₁ p) b ∧
      ‖(((V p).transform (fun x ↦ (u p x)⁻¹) i b.1 b.2 *
        (C.complexAverages (W₁ p) i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    (𝔖₁).IsHolomorphicLinkAt (fun e ↦ arg₁ e) p ∧
    (∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ (u e x : Mat)) p) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ M.move (arg₁ e) b.1 b.2) p) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      AnalyticAt ℂ (fun e ↦ M.exponent (arg₁ e) i b.1 b.2) p) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ (M.eval τ s (arg₁ e)).field b.1 b.2) p) ∧
    ∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ ((outGauge e) x : Mat)) p := by
  classical
  have hinner (b : Fin 4 × Site C.size) : AnalyticAt ℂ (fun e ↦ (inner₁ e) b.1 b.2) p := by
    by_cases hb : b ∈ bondsIn K₂
    · simp only [thirdInner, Prod.mk.eta, ite_eq_left hb]
      exact hcut b hb
    by_cases hw : b.2 ∉ near₉ ∧ b.2 + unit _ b.1 ∉ near₉
    swap
    · simp only [thirdInner, Prod.mk.eta, ite_eq_right hb, ite_eq_right hw]
      exact analyticAt_const
    by_cases he : ∃ X ∈ 𝒳, χ X b.2 ≠ 0 ∧ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)
    · simp only [thirdInner, Prod.mk.eta, ite_eq_right hb, ite_eq_left hw, dite_eq_left he]
      exact (ha _ he.choose_spec.1 b he.choose_spec.2.2 he.choose_spec.2.1).fun_const_smul
    simp only [thirdInner, Prod.mk.eta, ite_eq_right hb, ite_eq_left hw, dite_eq_right he]
    exact analyticAt_const
  have hW (b) (hb : b ∈ bondsIn (𝔖₁).Y) :
      AnalyticAt ℂ (fun e ↦ ((W₁ e) b.1 b.2 : Mat)) p := by
    have hb' := bondsIn_mono (𝔖₁).Y_subset_X hb
    exact analyticAt_expMul (hinner b) (analyticAt_expMul (hy₂ b hb') (hB b hb'))
  have hlink : (𝔖₁).IsHolomorphicLinkAt (fun e ↦ arg₁ e) p := by
    refine ⟨hB, hy₂, fun b _ ↦ hinner b, hH, ?_⟩
    intro i hi b hb hy
    refine analyticAt_thirdExponent (h := fun e ↦ u e) (W := fun e ↦ W₁ e) (V := V)
      (χ := χ) hc hb hy hh (hV i hi b hb hy) hW (hdef i hi b hb hy)
  obtain ⟨hA, hE, hυ⟩ := hm.isChainLinkMap.holomorphic E _ p hJ hlink
  obtain ⟨hy, hg⟩ := hm.isCollarFlowMap.holomorphic E
    (fun e ↦ ⟨(arg₁ e).toFlowBase, M.move (arg₁ e), M.exponent (arg₁ e)⟩) p
    (hJ.mono fun e he ↦ he.imp fun t h ↦
      (hm.isChainLinkMap.isChainLink t h.1 ϑ le_rfl _ h.2).isFlowArgument) ⟨hB, hA, hE⟩
  refine ⟨hlink, hh, hA, hE, hy, fun x hx ↦ ?_⟩
  simp only [thirdGauge, LocalisedSetting.linkGauge, Units.val_mul]
  exact ((hh _ ((𝔖₁).D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx)).fun_mul
    (hυ x hx)).fun_mul (RelativeAverage.inv_analyticAt (hg x hx))

end

/-- Holomorphy in the local data of the third configuration. The field
and the gauge of a component are used only on its cut-off support. The
datum and the average chart are needed only on the exceptional rows. -/
theorem third_objects_analyticAt (hm : maps) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (τ s : ℝ)
    (hJ : ∀ᶠ e in nhds p, ∃ t ≤ ϑ, (𝔖₁).IsLinkArgument n D₁ hG₁ ν U M.centre t ϑ (J₁ e))
    (hB : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ ((B e).config b.1 b.2 : Mat)) p)
    (hy₂ : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ y₂ e b.1 b.2) p)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦
      AdF1 (fun x ↦ (k₂ e x)⁻¹) (H₁ e) b.1 b.2) p)
    (hcut : ∀ b ∈ bondsIn K₂, AnalyticAt ℂ (fun e ↦ (F e).cutField (d₂ e) b.1 b.2) p)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), χ X b.2 ≠ 0 →
      AnalyticAt ℂ (fun e ↦ aX e X b.1 b.2) p)
    (hu : ∀ x ∈ (𝔖₁).Y, x ∈ near₉ →
      AnalyticAt ℂ (fun e ↦ (((F e).gauge x * (F e).v x : GLN) : Mat)) p)
    (hk : ∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 → AnalyticAt ℂ (fun e ↦ (kX e X x : Mat)) p)
    (hk₂ : ∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ (k₂ e x : Mat)) p)
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → AnalyticAt ℂ (fun e ↦ (V e i b.1 b.2 : Mat)) p)
    (hdef : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi (W₁ p) b ∧
      ∃ t ≤ (1 / 1024 : ℝ), IsThirdRowComparison G t
        ((V p).transform (fun x ↦ (h𝒳.thirdTransform hL mc (F p).gauge (F p).v χ
          (kX p) (k₂ p) x)⁻¹) i b.1 b.2) (C.complexAverages (W₁ p) i b.1 b.2)) :
    (𝔖₁).IsHolomorphicLinkAt (fun e ↦ J₁ e) p ∧
    (∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ ((h₁ e) x : Mat)) p) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ M.move (J₁ e) b.1 b.2) p) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      AnalyticAt ℂ (fun e ↦ M.exponent (J₁ e) i b.1 b.2) p) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, AnalyticAt ℂ (fun e ↦ (M.eval τ s (J₁ e)).field b.1 b.2) p) ∧
    ∀ x ∈ (𝔖₁).Y, AnalyticAt ℂ (fun e ↦ ((k₁ e) x : Mat)) p := by
  classical
  have hh (x) (hx : x ∈ (𝔖₁).Y) : AnalyticAt ℂ (fun e ↦ ((h₁ e) x : Mat)) p := by
    by_cases hw : x ∈ near₉
    · simp only [thirdTransformAt, ite_eq_left hw]
      exact hu x hx hw
    by_cases he : ∃ X ∈ 𝒳, χ X x ≠ 0
    · simp only [thirdTransformAt, ite_eq_right hw, dite_eq_left he]
      exact hk _ he.choose_spec.1 _ hx he.choose_spec.2
    simp only [thirdTransformAt, ite_eq_right hw, dite_eq_right he]
    exact hk₂ x hx
  refine third_objects_analyticAt_of_gauge (u := fun e ↦ h₁ e) (F := F) (d₂ := d₂)
    (χ := χ) (aX := aX) (H₁ := H₁) (k₂ := k₂) (B := B) (V := V) (y₂ := y₂)
    hm hc τ s hJ hB hy₂ hH hcut ha hh hV ?_
  intro i hi b hb hy H
  obtain ⟨hav, hcomp⟩ := hdef i hi b hb hy H
  exact ⟨hav, H.log_chart (F := F p) (W := W₁ p) hcomp⟩

end Analytic

section Real

variable {F : ThirdSurfaceFields N C} {B : FlowBase N C.toScales}
  {d₂ y₂ H₁ : Form1 N C.size} {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {V : ComplexData N C.toScales}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "h₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁
  (expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B))
local notation "J₁" => thirdData h𝒳 hL 𝔫 F K₂ d₂ χ aX h₁ V B y₂ H₁ k₂
local notation "k₁" => thirdGauge h𝒳 hL 𝔫 Y₁ (LinkMaps.move M) (LinkMaps.exponent M)
  (LinkMaps.factor M) (LinkMaps.gauge M) J₁ h₁

section

variable {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "arg₁" => thirdData h𝒳 hL 𝔫 F K₂ d₂ χ aX u V B y₂ H₁ k₂
local notation "outGauge" => thirdGauge h𝒳 hL 𝔫 Y₁ (LinkMaps.move M) (LinkMaps.exponent M)
  (LinkMaps.factor M) (LinkMaps.gauge M) arg₁ u

/-- Reality in `prop:third-configuration` for a site gauge in the group
and the conjugated boundary form in the real Lie algebra. -/
theorem third_objects_real_of_gauge (hm : maps) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hτ : τ ≤ ϑ) (hs : s ≤ ϑ)
    (hJ : (𝔖₁).IsLinkArgument n D₁ hG₁ ν U M.centre τ s arg₁)
    (hB : ∀ b ∈ bondsIn (𝔖₁).X, B.config b.1 b.2 ∈ G.carrier)
    (hg : ∀ x ∈ (𝔖₁).Y, B.gauge x ∈ G.carrier)
    (hy₂ : ∀ b ∈ bondsIn (𝔖₁).X, y₂ b.1 b.2 ∈ G.lie)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, AdF1 (fun x ↦ (k₂ x)⁻¹) H₁ b.1 b.2 ∈ G.lie)
    (hcut : ∀ b ∈ bondsIn K₂, F.cutField d₂ b.1 b.2 ∈ G.lie)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), χ X b.2 ≠ 0 →
      aX X b.1 b.2 ∈ G.lie)
    (hh : ∀ x ∈ (𝔖₁).Y, u x ∈ G.carrier)
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → V i b.1 b.2 ∈ G.carrier)
    (hdef : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi W₁ b ∧
      ‖((V.transform (fun x ↦ (u x)⁻¹) i b.1 b.2 *
        (C.complexAverages W₁ i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    (∀ b ∈ bondsIn (𝔖₁).X, (arg₁).inner b.1 b.2 ∈ G.lie) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (arg₁).exponent i b.1 b.2 ∈ G.lie) ∧
    (∀ x ∈ (𝔖₁).Y, u x ∈ G.carrier) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, M.move arg₁ b.1 b.2 ∈ G.lie) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      M.exponent arg₁ i b.1 b.2 ∈ G.lie) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, (M.eval τ s arg₁).field b.1 b.2 ∈ G.lie) ∧
    ∀ x ∈ (𝔖₁).Y, (outGauge) x ∈ G.carrier := by
  have hinner (b : Fin 4 × Site C.size) : (inner₁) b.1 b.2 ∈ G.lie := by
    rw [thirdInner]
    split
    · exact hcut b ‹_›
    split
    · split
      · rename_i he
        exact G.smul_mem_lie (ha _ he.choose_spec.1 b he.choose_spec.2.2 he.choose_spec.2.1) _
      exact G.zero_mem_lie
    exact G.zero_mem_lie
  have hW (b) (hb : b ∈ bondsIn (𝔖₁).Y) : (W₁) b.1 b.2 ∈ G.carrier := by
    have hb' := bondsIn_mono (𝔖₁).Y_subset_X hb
    exact mul_mem ((hinner b).2 _) (mul_mem ((hy₂ b hb').2 _) (hB b hb'))
  have hexp (i) (hi) (b) (hb : b ∈ (𝔖₁).D'.layerBonds i hi)
      (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) : (arg₁).exponent i b.1 b.2 ∈ G.lie := by
    refine thirdExponent_mem_lie (χ := χ) hc hb hy hh (hV i hi b hb hy) hW (hdef i hi b hb hy)
      (hJ.exponent_mem i hi b hb hy)
  obtain ⟨hA, hE, hυ⟩ := hm.isChainLinkMap.real τ hτ s hs _ hJ hB
    (fun b hb ↦ ⟨hy₂ b hb, hinner b, hH b hb⟩) hexp
  obtain ⟨hg', hy⟩ := hm.isCollarFlowMap.real τ _
    (hm.isChainLinkMap.isChainLink τ hτ s hs _ hJ).isFlowArgument hB hg hA hE
  exact ⟨fun b _ ↦ hinner b, hexp, hh, hA, hE, hy,
    fun x hx ↦ mul_mem (mul_mem (hh _ ((𝔖₁).D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx))
      (hυ x hx)) (inv_mem (hg' x hx))⟩

end

/-- At real arguments the inner move, both logarithms and the output
field belong to the real Lie algebra. Both transformations belong to the
group. The outer form here is the original form, before conjugation. -/
theorem third_objects_real (hm : maps) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hτ : τ ≤ ϑ) (hs : s ≤ ϑ)
    (hJ : (𝔖₁).IsLinkArgument n D₁ hG₁ ν U M.centre τ s J₁)
    (hB : ∀ b ∈ bondsIn (𝔖₁).X, B.config b.1 b.2 ∈ G.carrier)
    (hg : ∀ x ∈ (𝔖₁).Y, B.gauge x ∈ G.carrier)
    (hy₂ : ∀ b ∈ bondsIn (𝔖₁).X, y₂ b.1 b.2 ∈ G.lie)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, H₁ b.1 b.2 ∈ G.lie)
    (hcut : ∀ b ∈ bondsIn K₂, F.cutField d₂ b.1 b.2 ∈ G.lie)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), χ X b.2 ≠ 0 →
      aX X b.1 b.2 ∈ G.lie)
    (hu : ∀ x ∈ (𝔖₁).Y, x ∈ near₉ → F.gauge x * F.v x ∈ G.carrier)
    (hk : ∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 → kX X x ∈ G.carrier)
    (hk₂ : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier)
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → V i b.1 b.2 ∈ G.carrier)
    (hdef : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi W₁ b ∧
      ∃ t ≤ (1 / 1024 : ℝ), IsThirdRowComparison G t
        (V.transform (fun x ↦ (h𝒳.thirdTransform hL mc F.gauge F.v χ kX k₂ x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2)) :
    (∀ b ∈ bondsIn (𝔖₁).X, (J₁).inner b.1 b.2 ∈ G.lie) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (J₁).exponent i b.1 b.2 ∈ G.lie) ∧
    (∀ x ∈ (𝔖₁).Y, (h₁) x ∈ G.carrier) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, M.move J₁ b.1 b.2 ∈ G.lie) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      M.exponent J₁ i b.1 b.2 ∈ G.lie) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, (M.eval τ s J₁).field b.1 b.2 ∈ G.lie) ∧
    ∀ x ∈ (𝔖₁).Y, (k₁) x ∈ G.carrier := by
  have hh (x) (hx : x ∈ (𝔖₁).Y) : (h₁) x ∈ G.carrier := by
    rw [thirdTransformAt]
    split
    · exact hu x hx ‹_›
    split
    · rename_i he
      exact hk _ he.choose_spec.1 x hx he.choose_spec.2
    exact hk₂ x ((𝔖₁).Y_subset_X hx)
  refine third_objects_real_of_gauge (u := h₁) (F := F) (d₂ := d₂) (χ := χ) (aX := aX)
    (H₁ := H₁) (k₂ := k₂) (B := B) (V := V) (y₂ := y₂) hm hc hτ hs hJ hB hg hy₂
    (fun b hb ↦ GaugeGroup.Ad_mem_lie (inv_mem (hk₂ _ (mem_bondsIn.1 hb).1)) (hH b hb))
    hcut ha hh hV ?_
  intro i hi b hb hy H
  obtain ⟨hav, hcomp⟩ := hdef i hi b hb hy H
  exact ⟨hav, H.log_chart (F := F) (W := W₁) hcomp⟩

end Real

end Label.AreSmallOld

end CoreLean.WilsonLoop

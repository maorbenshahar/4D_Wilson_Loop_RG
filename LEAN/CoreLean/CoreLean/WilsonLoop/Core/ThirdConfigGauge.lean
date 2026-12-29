module

public import CoreLean.WilsonLoop.Core.ThirdConfigRows
public import CoreLean.WilsonLoop.Core.ChainAnchorBound

/-!
# The third transformation and the link with components

## Main statements

* `thirdError_le` estimates the error relative to the real gauges in
  `prop:third-configuration` (iii).
* `thirdData_of_comparisons` gives the admissible argument and the identity of the
  data on exceptional bonds.
* `third_configuration` applies the link and collar flow to the restricted minimiser.

## Implementation notes

The change of gauge is tested at determining points of the refinement. Only when
a stage is used do we need to know that the point determines a block of the label.
The bounds for link admissibility involve the extra sites in the one-step
neighbourhood. They are distinguished from the bounds on the domain itself.

## References

Core `prop:third-configuration`, `eq:third-smallness`, `eq:third-configuration`,
`eq:second-frame-factor`, `lem:stage-frame`, `lem:chain-link`, `lem:collar-flow`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open SequenceIndex

namespace Label.AreSmallOld

variable {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {h k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {KE δ ϑ δn δmax ς qE m₂ r' κ : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {D : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {d : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {U : Config N C.size} {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size}

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "mcExp" =>
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "r₉" => 9 * C.L ^ mcExp *
  C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n)
local notation "old" => chainOldSeq h𝒳 hL
local notation "σ" => C.M * C.R (OperationParams.oldOrder (ROperationParams.toOperationParams P) n
  + 1) * C.L ^ (OperationParams.oldOrder (ROperationParams.toOperationParams P) n + 1)
local notation "stage" => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE δ ϑ δn δmax δ' ω D d U
variable {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {h₀₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {F : ThirdSurfaceFields N C} {d₂ y₂ H₁ H₂ a : Form1 N C.size}
  {V : ComplexData N C.toScales} {ν : FlowNumbers} {B : FlowBase N C.toScales}
  {τ K ϑ₅ Hmax : ℝ}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "ref₁" => thirdReference h𝒳 hL h₀₃ (ThirdSurfaceFields.v F)
local notation "err" => thirdError h𝒳 hL 𝔫 F χ k₂ kX h₀₃
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "J₁" => thirdData h𝒳 hL 𝔫 F K₂ d₂ χ aX h V B y₂ H₁ k₂
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "rows₁" => ComplexData.transform (fun x ↦ (h x)⁻¹) V
local notation "avg₁" => Scales.complexAverages (CubeSystem.toScales C) W₁

/-- The near case of (iii), including the choice of the real frame. -/
theorem thirdError_near {T : ThirdPairData N C.toScales} {cr : Config N C.size}
    {β e : ℝ} {θ : Site C.size → ℝ} (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β e cr H₁ H₂ T)
    (hF : F = T.surfaceFields H₁ H₂ a θ v)
    (hGc : G.carrier ≤ G.complexified) (he : e ≤ 1)
    (hx : x ∈ (𝔖₁).Y) (hw : x ∈ siteNbhd hole r₉) :
    x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 ∧
    F.gauge x ∈ G.complexified ∧ ‖(F.gauge x : Mat) - 1‖ ≤ 7 * e := by
  have hy := hY.subset_of_nonempty_inter
  have hxK := (thirdSurface_stencil hy hx hw).1
  subst F
  exact ⟨h𝒳.chainNbhd_three_subset_chainReducedRegion
    (mem_inter.1 (mem_inter.1 (thirdBoxInner_subset_thirdBox
      (thirdSurface_subset_thirdBoxInner h𝒳 hy hxK))).1).2,
    hI.nearGauge_mem_and_bound h𝒳 hy hGc he hxK⟩

/-- The first step of the proof of (iii). The factor `w` is one in the reduced
region and the error of `eq:second-frame-factor` elsewhere. -/
theorem thirdError_base {w g k u : GLN} {p : ℝ}
    (hu : u ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hk : k = w * u * g⁻¹) (hw : w ∈ G.complexified) (hg : g ∈ G.complexified)
    (hw' : ‖(w : Mat) - 1‖ ≤ p) (hg' : ‖(g : Mat) - 1‖ ≤ p) (hs : p ≤ 1 / 2) :
    k * u⁻¹ ∈ G.complexified ∧ ‖((k * u⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * p := by
  have hm : u * g * u⁻¹ ∈ G.complexified := mul_mem (mul_mem (hGc hu) hg) (inv_mem (hGc hu))
  have hwf : IsThirdRowFactor G p w := ⟨Subgroup.mem_sup_left hw, hw'⟩
  have h₂ : IsThirdRowFactor G p (u * g * u⁻¹) :=
    ⟨Subgroup.mem_sup_left hm, by rwa [LatticePaths.norm_conj_sub_one' (G.unitary _ hu)]⟩
  rw [hk, show w * u * g⁻¹ * u⁻¹ = w * (u * g * u⁻¹)⁻¹ by group]
  exact ⟨mul_mem hw (inv_mem hm), (hwf.div h₂ hs).2.trans (by linarith)⟩

/-- Part (iii) on the refinement. No equality of the two determining sets is
needed on the near side or off the stage supports. -/
theorem thirdError_le
    (hv : ∀ y, F.v y ∈ G.carrier) (hg : ∀ y, h₀₃ y ∈ G.carrier)
    (hGc : G.carrier ≤ G.complexified)
    (hnear : x ∈ siteNbhd hole r₉ → x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 ∧
      F.gauge x ∈ G.complexified ∧ ‖(F.gauge x : Mat) - 1‖ ≤ κ * (ς + m₂ + r'))
    (hsecond : x ∉ siteNbhd hole r₉ → ∃ w g : GLN,
      k₂ (bc (old).toDomSeq x) = w * (ref₁) x * g⁻¹ ∧ w ∈ G.complexified ∧
      g ∈ G.complexified ∧ ‖(w : Mat) - 1‖ ≤ κ * (ς + m₂ + r') / 4 ∧
      ‖(g : Mat) - 1‖ ≤ κ * (ς + m₂ + r') / 4)
    (hstage : x ∉ siteNbhd hole r₉ → ∀ X ∈ 𝒳, χ X x ≠ 0 →
      x ∈ detB ℓ.toDomainSeq.toDomSeq ∧ eX X x ∈ G.complexified ∧ stage X ∧
      x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧ (∀ z ∈ hole, σ ≤ 2 * dinf x z))
    (hKE : 0 ≤ KE) (hδ : 0 ≤ δ) (hD : ∀ X ∈ 𝒳, 0 ≤ D X x) (hϑ : 0 ≤ ϑ) (hς : ϑ ≤ ς)
    (hn : 0 ≤ δn) (hm : 0 ≤ δmax) (hκ : 0 ≤ κ) (hm₂ : 0 ≤ m₂) (hr : 0 ≤ r')
    (hq : ∀ X ∈ 𝒳, χ X x ≠ 0 → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hq₀ : 0 ≤ qE) (hs : qE + KE * ς ≤ 1) (hp : κ * (ς + m₂ + r') ≤ 2) :
    (err) x ∈ G.complexified ∧
      ‖((err) x : Mat) - 1‖ ≤ (2 * κ + KE) * (ς + m₂ + r') + qE := by
  have hu : (ref₁) x ∈ G.carrier := by
    unfold thirdReference
    split
    exacts [hv x, hg _]
  have ht := hϑ.trans hς
  have hle : κ * (ς + m₂ + r') ≤ (2 * κ + KE) * (ς + m₂ + r') + qE :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      (le_add_of_nonneg_right hq₀)
  by_cases hw : x ∈ siteNbhd hole r₉
  · obtain ⟨hz, hh, hnorm⟩ := hnear hw
    rw [thirdError, Pi.mul_apply, Pi.inv_apply, thirdTransform, ite_eq_left hw,
      thirdReference, ite_eq_left hz, mul_inv_cancel_right]
    exact ⟨hh, hnorm.trans hle⟩
  obtain ⟨w, g, heq, hw', hg', hw₁, hg₁⟩ := hsecond hw
  have hb := thirdError_base hu hGc heq hw' hg' hw₁ hg₁ (by linarith)
  rw [show 4 * (κ * (ς + m₂ + r') / 4) = κ * (ς + m₂ + r') by ring] at hb
  by_cases he : ∃ X ∈ 𝒳, χ X x ≠ 0
  · obtain ⟨hX, hχ⟩ := he.choose_spec
    obtain ⟨hx, hmem, H, hN, _⟩ := hstage hw _ hX hχ
    refine ⟨?_, norm_thirdError_le hv hg hx (fun h ↦ (hw h).elim) (fun _ ↦ hb.2)
      (fun X hX hn ↦ (hstage hw X hX hn).2.2) hKE hδ hD hϑ hς hn hm hκ hm₂ hr hq hq₀ hs⟩
    rw [thirdError, Pi.mul_apply, Pi.inv_apply, thirdTransform, ite_eq_right hw,
      dite_eq_left he, H.gauge_eq x hx hN hw]
    have hk := mul_mem hb.1 (hGc hu)
    rw [inv_mul_cancel_right] at hk
    exact mul_mem (mul_mem hk hmem) (inv_mem (hGc hu))
  rw [thirdError, Pi.mul_apply, Pi.inv_apply, thirdTransform, ite_eq_right hw, dite_eq_right he]
  exact ⟨hb.1, hb.2.trans hle⟩

/-- Choose the two numbers once the common majorant of the local constants and
the link threshold are fixed. The last inequality reserves room for the gauge. -/
theorem exists_third_threshold (G : GaugeGroup N) [CompactSpace G.carrier]
    {K ϑ : ℝ} (hK : 1 ≤ K) (ht : 0 < ϑ) :
    ∃ C₃₁ ≥ (1 : ℝ), ∃ ϑ₅ > (0 : ℝ), C₃₁ = 68 * K ∧ K * ϑ₅ ≤ 1 / 32 ∧
      C₃₁ * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose ∧ C₃₁ * ϑ₅ ≤ 1 / 2048 ∧
        (2 + 4 * C₃₁) * ϑ₅ ≤ ϑ := by
  have hk : 0 < K := by linarith
  have hc := (exists_bondRows_mem_lieC G).choose_spec.1
  refine ⟨68 * K, by linarith, min ((1 / 32) / K)
    (min (min (exists_bondRows_mem_lieC G).choose (1 / 2048) / (68 * K)) (ϑ / (2 + 4 * (68 * K)))),
    by positivity, rfl, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hk).1 (min_le_left _ _)
  rw [← and_assoc, ← le_min_iff]
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))

/-- The simultaneous smallness of the argument and the gauge required by
`IsChainLink.link`, from `eq:third-smallness`. -/
theorem third_link_small {C₃₁ : ℝ}
    (hC : 1 ≤ C₃₁) (hς : 0 ≤ ς) (hm : 0 ≤ m₂) (hr : 0 ≤ r') (hq : 0 ≤ qE)
    (hH : 0 ≤ Hmax) (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hs : (2 + 4 * C₃₁) * ϑ₅ ≤ ϑ) :
    (1 + 3 * C₃₁) * ϑ₅ + (C₃₁ * (ς + m₂ + r') + qE) ≤ ϑ := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hle : ς + m₂ + r' + qE ≤ ϑ₅ := by linarith [mul_le_mul_of_nonneg_right hM hς]
  have hk := mul_le_mul_of_nonneg_left (show ς + m₂ + r' ≤ ϑ₅ by linarith)
    (show 0 ≤ C₃₁ by linarith)
  linarith

/-- Only the one-step neighbourhood of the two supports matters for the norm
hypothesis. Farther away every entry of the first-difference stencil vanishes. -/
theorem thirdInner_unitNorm_le_of_support {p : ℝ}
    (hθ : IsHoleCutoff C.toScales mcExp (P.oldOrder n) hole F.θ)
    (hp : 0 ≤ p)
    (hs : (∃ z, dinf x z ≤ 1 ∧ (z ∈ siteNbhd hole (8 * C.L ^ mcExp * C.L ^ P.oldOrder n) ∨
      ∃ X ∈ 𝒳, χ X z ≠ 0)) → unitNorm U inner₁ ((𝔖₁).D.spacingAt x) x ≤ p) :
    unitNorm U inner₁ ((𝔖₁).D.spacingAt x) x ≤ p := by
  by_cases h : ∃ z, dinf x z ≤ 1 ∧ (z ∈ siteNbhd hole (8 * C.L ^ mcExp * C.L ^ P.oldOrder n) ∨
      ∃ X ∈ 𝒳, χ X z ≠ 0)
  · exact hs h
  have hz (μ z) (hz : dinf x z ≤ 1) : inner₁ μ z = 0 := by
    refine thirdInner_eq_zero hθ (fun hw ↦ h ⟨z, hz, .inl hw⟩) fun X hX ↦ ?_
    exact by_contra fun hn ↦ h ⟨z, hz, .inr ⟨X, hX, hn⟩⟩
  rw [unitNorm_congr_form (c' := 0) hz, unitNorm_zero]
  exact hp

variable [NeZero N] [CompactSpace G.carrier]

/-- Admissibility from the three local comparisons of (ii) and a norm estimate
on the stencil of the two supports. The second conclusion is the identity of the
data on every exceptional bond of the refinement inside the domain. -/
theorem thirdData_of_comparisons {U₁ : SupportField G (𝔖₁).X}
    {Zr : MinimiserCentre G C.toScales}
    (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hθ : IsHoleCutoff C.toScales mcExp (P.oldOrder n) hole F.θ)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → X ⊆ Y₁ ∧
      z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ Zr τ B)
    (hy : ∀ b ∈ bondsIn (𝔖₁).X, y₂ b.1 b.2 ∈ G.lieC)
    (hv : ∀ z, F.v z ∈ G.carrier)
    (hΨ : ∀ b ∈ bondsIn K₂, movedForm (C.spacing 0) F.field (-F.secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (hk : ∀ z ∈ (𝔖₁).X, k₂ z ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, H₁ b.1 b.2 ∈ G.lieC)
    (hδ : 0 ≤ ν.rate) (hK : 1 ≤ K) (hς : 0 ≤ ς) (hm : 0 ≤ m₂) (hH₀ : 0 ≤ Hmax)
    (hr : 0 ≤ r') (hq : 0 ≤ qE)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hs : K * ϑ₅ ≤ 1 / 32) (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ J₁)
    (hm₂ : ∀ z ∈ (𝔖₁).plusSites, unitNorm (U₁.extend 1).toConfig y₂
      ((𝔖₁).D.spacingAt z) z ≤ m₂)
    (hboundary : ∀ z ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      (U₁.extend 1).toConfig (AdF1 (fun x ↦ (k₂ x)⁻¹) H₁) z ≤ Hmax)
    (hinner : ∀ x ∈ (𝔖₁).plusSites, (∃ z, dinf x z ≤ 1 ∧
      (z ∈ siteNbhd hole (8 * C.L ^ mcExp * C.L ^ P.oldOrder n) ∨ ∃ X ∈ 𝒳, χ X z ≠ 0)) →
      unitNorm (U₁.extend 1).toConfig inner₁ ((𝔖₁).D.spacingAt x) x ≤ 68 * K * (ς + r' + qE))
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ K * (ς + r' + qE),
        IsThirdRowComparison G t (rows₁ i b.1 b.2) (avg₁ i b.1 b.2)) :
    (𝔖₁).IsLinkArgument n D₁ 𝔫.cubeTest.hG ν U₁ Zr τ ((1 + 3 * (68 * K)) * ϑ₅) J₁ ∧
    ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b →
      expU (Complex.I • (J₁).exponent i b.1 b.2) * avg₁ i b.1 b.2 = rows₁ i b.1 b.2 := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hK₀ : 0 ≤ K := by linarith
  have hle : ς + r' + qE ≤ ϑ₅ := by linarith [mul_le_mul_of_nonneg_right hM hς]
  have ht := mul_le_mul_of_nonneg_left hle hK₀
  have hbound := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 68 * K)
  constructor
  · refine isLinkArgument_thirdData hY (fun z hz ↦ ?_) hχ hB hy hv hΨ ha hk hH hδ
      (by positivity) hς hm hH₀ hr hq hsmall hlog hsm hm₂ hboundary
      (fun x hx ↦ thirdInner_unitNorm_le_of_support hθ (by positivity) (hinner x hx)) ?_
    · have hbox := (mem_inter.1 (thirdBoxInner_subset_thirdBox
        (thirdSurface_subset_thirdBoxInner h𝒳 hY.subset_of_nonempty_inter hz))).1
      exact ⟨h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_inter.1 hbox).2), (mem_inter.1 hbox).1⟩
    intro i hi b hb hy he
    obtain ⟨t, ht', HC⟩ := hcomp _ _ _ hb hy he
    have hf := HC.quotient (ht'.trans (ht.trans hs))
    exact ⟨hf.1, hf.2.trans (by linarith [show 0 ≤ K * (ς + r' + qE) by positivity])⟩
  intro i hi b hb hy he
  obtain ⟨t, ht', HC⟩ := hcomp _ _ _ hb hy he
  have hh : 34 * t ≤ (exists_bondRows_mem_lieC G).choose :=
    le_trans (by linarith [show 0 ≤ K * (ς + r' + qE) by positivity]) (hbound.trans hlog)
  exact (IsThirdRowComparison.exponent (V := V) (W := W₁) (h := h) he HC
    (ht'.trans (ht.trans hs)) hh).2.2

omit [NeZero N] [CompactSpace G.carrier] in
/-- Combine the genuine exceptional rows with the boundary and unchanged data.
This step uses no assumption on the averages away from the refinement. -/
theorem thirdData_transform
    (hbdy : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      rows₁ i b.1 b.2 =
        C.complexAverages (ℓ.toDomainSeq.gaugedMove (J₁).outer W₂) i b.1 b.2)
    (hrest : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∉ (𝔖₁).boundaryBonds n D₁ i hi → ¬h𝒳.IsThirdExponentBond hL χ i hi b →
      rows₁ i b.1 b.2 = avg₁ i b.1 b.2)
    (hexc : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b →
      expU (Complex.I • (J₁).exponent i b.1 b.2) * avg₁ i b.1 b.2 = rows₁ i b.1 b.2)
    (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    V i b.1 b.2 = ((𝔖₁).linkData n D₁ J₁).transform h i b.1 b.2 := by
  have hh : rows₁ i b.1 b.2 = (𝔖₁).linkData n D₁ J₁ i b.1 b.2 := by
    rw [LocalisedSetting.linkData]
    by_cases hB : b ∈ (𝔖₁).boundaryBonds n D₁ i hi
    · rw [ComplexData.piecewise_apply_of_mem hi hB]
      exact hbdy i hi b hB hy
    rw [ComplexData.piecewise_apply_of_notMem hi hB]
    by_cases hE : h𝒳.IsThirdExponentBond hL χ i hi b
    · exact (hexc i hi b hb hy hE).symm
    have hz : (J₁).exponent i b.1 b.2 = 0 := thirdExponent_eq_zero hE
    rw [hz, smul_zero, expU_zero, one_mul]
    exact hrest i hi b hb hy hB hE
  rw [ComplexData.transform, dite_eq_left hi, ← hh, ComplexData.transform,
    dite_eq_left hi, inv_inv]
  group

variable {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)}
  {A : ℓ.ChainArguments N} {𝔄 : Form1 N C.size} {J₂ : LinkArgument N C.toScales}
  {Cfl Cl cg e ϑcol ϑf s η : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}

local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A

/-- The second transformation at a point of the old sequence which is still a
centre after localisation. The distance condition rules out the boundary
factor. Use `m = sup 𝔪₂` for (iii) or `m = s_h` for the crossing in (ii). -/
theorem secondGauge_third {p m : ℝ} {u : GLN}
    (hm : (𝔖₂).AreLinkMaps n D₂ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₂ M)
    (hJ : (𝔖₂).IsLinkArgument n D₂ 𝔫.cubeTest.hG ν U₂ M.centre τ s J₂)
    (hτ : τ ≤ ϑ) (hs : s ≤ ϑ)
    (hx : x ∈ (𝔖₂).Y) (hbc : bc (𝔖₂).D'.toDomSeq x = x)
    (hsc : (𝔖₂).D'.toDomSeq.sc x = (𝔖₂).D.toDomSeq.sc x)
    (hfar : ∀ z ∉ D₂, (6 * C.L ^ mcExp + 1) * C.L ^ n < dinf x z)
    (hframe : ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ p ∧ h x = w * u)
    (hsrc : ∀ z ∈ (𝔖₂).Y, bc (𝔖₂).D'.toDomSeq z = x →
      (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig (M.move J₂) z +
        (𝔖₂).dataNorm ν.rate (M.exponent J₂) z ≤ m) :
    ∃ w g : GLN, h𝒳.secondGauge hL 𝔫 Y₂ M.move M.exponent M.factor M.gauge J₂ h x =
      w * u * g⁻¹ ∧ w ∈ G.complexified ∧ g ∈ G.complexified ∧
      ‖(w : Mat) - 1‖ ≤ p ∧ ‖(g : Mat) - 1‖ ≤ cg * m := by
  obtain ⟨hl, hf⟩ := hm.eval hτ hs hJ
  have hΩ : (𝔖₂).D'.Ω (n + 1) = ∅ := outerSetting_Ω_succ _
  have hυ := hl.factor_eq_one x hx fun i hi b hb ↦ by
    rw [hbc]
    exact LocalisedSetting.centre_ne_of_mem_boundaryBonds hΩ hfar hb
  obtain ⟨w, hw, hwp, hh⟩ := hframe
  refine ⟨w, (M.eval τ s J₂).gauge x, ?_, hw, hf.gauge_mem x hx, hwp,
    hf.norm_gauge_sub_one_le_of_bc_eq hl.isFlowArgument.isFlowBase hx hbc hsc hsrc⟩
  change M.factor J₂ (bc (𝔖₂).D'.toDomSeq x) = 1 at hυ
  rw [secondGauge, hυ, mul_one, hbc, hh]
  rfl

/-- Bound the sources in `secondGauge_third` by the right side of
`eq:second-configuration`. This works on any block of the second refinement. -/
theorem secondGauge_source_le {y₃ : Form1 N C.size} {k₃ : Site C.size → GLN}
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y₃ Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hm : (𝔖₂).AreLinkMaps n D₂ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₂ M)
    (hJ : (𝔖₂).IsLinkArgument n D₂ 𝔫.cubeTest.hG ν U₂ M.centre τ s J₂)
    (hj : J₂.fluctuation = y₃) (hτ : τ ≤ ϑ) (hs : s ≤ ϑ) (hx : x ∈ (𝔖₂).Y) :
    (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig (M.move J₂) x +
      (𝔖₂).dataNorm ν.rate (M.exponent J₂) x ≤ 𝔪₂ x := by
  have hc : 0 ≤ Cfl := by linarith
  have h₃ := hF.weightedUnitNorm_le hY hδ hc hCl he x
  have hl := (hm.eval hτ hs hJ).1
  have hA := hl.weightedUnitNorm_le x hx
  have hE := hl.dataNorm_le x hx
  change (𝔖₂).weightedUnitNorm _ _ (M.move J₂) x ≤ _ at hA
  change (𝔖₂).dataNorm _ (M.exponent J₂) x ≤ _ at hE
  rw [hj] at hA
  have hn := add_nonneg (LocalisedSetting.weightedUnitNorm_nonneg.trans hA)
    (LocalisedSetting.dataNorm_nonneg.trans hE)
  unfold secondBound
  rw [mul_comm 2, mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left ?_ hCfl)
  · linarith
  · linarith

omit [NeZero N] [CompactSpace G.carrier] in
/-- The gauge input to `lem:chain-link` with the same constants as for the
admissible data. `hsecond` is supplied by `secondGauge_third` at the old centres.
The two smallness requirements in `thirdError_le` follow from `eq:third-smallness`. -/
theorem thirdError_centres {T : ThirdPairData N C.toScales} {cr : Config N C.size}
    {β e : ℝ} {θ : Site C.size → ℝ} (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β e cr H₁ H₂ T)
    (hF : F = T.surfaceFields H₁ H₂ a θ v)
    (hv : ∀ y, F.v y ∈ G.carrier) (hg : ∀ y, h₀₃ y ∈ G.carrier)
    (hGc : G.carrier ≤ G.complexified)
    (hK : 1 ≤ K) (hk : 0 ≤ κ) (hKE : 0 ≤ KE) (hkK : κ ≤ K) (heK : KE ≤ K)
    (he : 7 * e ≤ κ * (ς + m₂ + r'))
    (hδ : 0 ≤ δ) (hϑ : 0 ≤ ϑ) (hς : ϑ ≤ ς) (hn : 0 ≤ δn) (hm : 0 ≤ δmax)
    (hm₂ : 0 ≤ m₂) (hr : 0 ≤ r') (hq₀ : 0 ≤ qE) (hH : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅) (hs : K * ϑ₅ ≤ 1 / 32)
    (hx : x ∈ (𝔖₁).Y) (hb : x ∈ detB (𝔖₁).D'.toDomSeq)
    (hsecond : ∀ y ∈ (𝔖₁).Y, y ∈ detB (𝔖₁).D'.toDomSeq → y ∉ siteNbhd hole r₉ →
      ∃ w g : GLN, k₂ (bc (old).toDomSeq y) = w * (ref₁) y * g⁻¹ ∧
        w ∈ G.complexified ∧ g ∈ G.complexified ∧
        ‖(w : Mat) - 1‖ ≤ κ * (ς + m₂ + r') / 4 ∧ ‖(g : Mat) - 1‖ ≤ κ * (ς + m₂ + r') / 4)
    (hstage : ∀ y ∈ (𝔖₁).Y, y ∈ detB (𝔖₁).D'.toDomSeq → y ∉ siteNbhd hole r₉ →
      ∀ X ∈ 𝒳, χ X y ≠ 0 → y ∈ detB ℓ.toDomainSeq.toDomSeq ∧
        eX X y ∈ G.complexified ∧ stage X ∧
        y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧ (∀ z ∈ hole, σ ≤ 2 * dinf y z))
    (hD : ∀ X ∈ 𝒳, 0 ≤ D X x)
    (hq : ∀ X ∈ 𝒳, χ X x ≠ 0 → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE) :
    (err) x ∈ G.complexified ∧ ‖((err) x : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hς₀ := hϑ.trans hς
  have hK₀ : 0 ≤ K := by linarith
  have hle : ς + m₂ + r' + qE ≤ ϑ₅ := by linarith [mul_le_mul_of_nonneg_right hM hς₀]
  have ht := (mul_le_mul_of_nonneg_left hle hK₀).trans hs
  have hp : κ * (ς + m₂ + r') ≤ 1 / 32 :=
    (mul_le_mul hkK (le_add_of_nonneg_right hq₀) (by positivity) hK₀).trans ht
  have hq' : qE + KE * ς ≤ 1 := by
    have hle₁ := mul_le_mul_of_nonneg_right heK hς₀
    have h₂ := mul_le_mul_of_nonneg_right hK hq₀
    linarith [show 0 ≤ K * (m₂ + r') by positivity]
  have hnear (hw : x ∈ siteNbhd hole r₉) :=
    thirdError_near hY hI hF hGc (by linarith) hx hw
  obtain ⟨hmem, herr⟩ := thirdError_le hv hg hGc
    (fun hw ↦ ⟨(hnear hw).1, (hnear hw).2.1, (hnear hw).2.2.trans he⟩)
    (hsecond x hx hb) (hstage x hx hb) hKE hδ hD hϑ hς hn hm hk hm₂ hr hq hq₀ hq' (by linarith)
  exact ⟨hmem, herr.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _)⟩

/-- Transport the second estimate to the refinement with coefficient one, using
`IsSecondConfig` off the hole. Only the part of the one-step stencil in the hole
requires an extension estimate. -/
theorem IsSecondConfig.weightedUnitNorm_third_le
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hplus : ∀ z ∈ (𝔖₁).plusSites, z ∈ hole →
      unitNorm ((U₁).extend 1).toConfig y₂ ((𝔖₁).D.spacingAt z) z ≤ 𝔪₂ z)
    (hx : x ∈ (𝔖₁).Y) :
    (𝔖₁).weightedUnitNorm ν.rate ((U₁).extend 1).toConfig y₂ x ≤ 𝔪₂ x := by
  have hsub : D₁ ⊆ D₂ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₁₂
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hx₂ : x ∈ (𝔖₂).Y := mem_sdiff.2
    ⟨hsub (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩
  have hnn : 0 ≤ 𝔪₂ x := (unitNorm_nonneg ((𝔖₂).D.spacingAt_pos x).le).trans (h₂.unitNorm_le x hx₂)
  refine (LocalisedSetting.weightedUnitNorm_le_iff hnn).2 fun z hz ↦ ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    (exp_mul_secondBound_le hsub h₂₃ hδ hCfl hCl he x z)
  by_cases hn : z ∈ hole
  · exact hplus z hz hn
  have hzX := (mem_inter.1 hz).1
  have hu := LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₂) (𝔖' := 𝔖₁) hX
    (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) Z.base y₂ hzX (add_unit_mem_outerSetting_X hz)
  exact hu.trans (h₂.unitNorm_le z (mem_sdiff.2 ⟨h₁₂ hzX, hn⟩))

/-- `eq:third-configuration` on the refinement with components. Here `hres` is
the restriction of the complex minimiser to its data on the refinement. The
identity of those data comes from `thirdData_transform`, and the gauge estimate
from (iii) at the block centres. -/
theorem third_configuration {Zr : MinimiserCentre G C.toScales}
    {h₀ : Site C.size → GLN}
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hplus : ∀ z ∈ (𝔖₁).plusSites, z ∈ hole →
      unitNorm ((U₁).extend 1).toConfig y₂ ((𝔖₁).D.spacingAt z) z ≤ 𝔪₂ z)
    (hm : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ h₀ Zr)
    (hτ : τ ≤ ϑ) (hη : 0 ≤ η) (hs : s + η ≤ ϑ)
    (hJ : (𝔖₁).IsLinkArgument n D₁ 𝔫.cubeTest.hG ν U₁ M.centre τ s J₁)
    (hw : ∀ z ∈ (𝔖₁).Y, (h * h₀⁻¹) (bc (𝔖₁).D'.toDomSeq z) ∈ G.complexified ∧
      ‖((h * h₀⁻¹) (bc (𝔖₁).D'.toDomSeq z) : Mat) - 1‖ ≤ η)
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      V i b.1 b.2 = ((𝔖₁).linkData n D₁ J₁).transform h i b.1 b.2)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Zr V)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ s J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ h)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm ((U₁).extend 1).toConfig (M.eval τ s J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate ((U₁).extend 1).toConfig inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate ((U₁).extend 1).toConfig
            (J₁).outer z + (𝔖₁).dataNorm ν.rate (J₁).exponent z) := by
  obtain ⟨hl, hf⟩ := hm.eval hτ (by linarith) hJ
  have ht : (fun y ↦ (h * h₀⁻¹) y * h₀ y) = h := by
    funext y
    simp
  have hv := hl.link h₀ (h * h₀⁻¹) Zr V η hc hw hs (by rw [ht]; exact hV)
  constructor
  · have hlink := hv.2 _ _ hf.eq_expMul
    simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right] at hlink
    exact hres.trans hlink
  intro z hz
  refine (hl.unitNorm_le hCfl hf hz).trans ?_
  have hy := h₂.weightedUnitNorm_third_le h₁₂ h₂₃ hδ hCfl hCl he hplus hz
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hy le_rfl) le_rfl) le_rfl) (by positivity)

end Label.AreSmallOld

end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsNumbers
public import CoreLean.WilsonLoop.Core.ThirdConfigDataEmpty

/-!
# The third configuration on a domain with no component

In the last case of `prop:third-configuration`, the second gauge itself
is close to the identity. This uses the site estimate of `eq:flow` even
when a centre of the localised sequence is not an old centre.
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
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {K₀ κ KE K ϑ₂ ϑ₅ Hmax m₂ : ℝ}

local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "av" u:arg => Data.toComplex (Data.averages hr₁ u)

local notation "J₁" => thirdLinkArgument B₁ y₂ k₂ (ChainArguments.form₁ A)
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "bd" => LocalisedSetting.unitNormOn 𝔖₁
  (LocalisedSetting.boundarySites 𝔖₁ n D₁) (FlowNumbers.rate ν) V₁
  (AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A))
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B₁)
local notation "out₁" => LinkMaps.eval M τ₀ (m₂ + Hmax) J₁


private theorem IsSecondOutput.gauge_empty (H : output₂)
    (num : ThirdConfigNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L Cfl (Cβ β) cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hempty : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hsub : Y₁ ⊆ Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hβ : 0 ≤ Cβ β) (h₂₈ : 0 ≤ C₂₈)
    (hm₂ : 0 ≤ m₂) (hH₀ : 0 ≤ Hmax) (hς : 0 ≤ ς)
    (hs : C.M * ς + m₂ + Hmax ≤ ϑ₅)
    (hbound : ∀ x ∈ (𝔖₁).Y, 𝔪₂ x ≤ m₂)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hv : ∀ y, v y ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (href : ∀ x ∈ D₁, (ref₁) x = 1)
    (y : Site C.size) (hy : y ∈ (𝔖₁).Y) :
    k₂ y ∈ G.complexified ∧ ‖(k₂ y : Mat) - 1‖ ≤ 68 * K * (ς + m₂) := by
  have hK₀ : 1 ≤ K₀ := by linarith only [num.flow, hβ, hC, h₂₈]
  have hle : ς + m₂ ≤ ϑ₅ := by
    linarith only [le_mul_of_one_le_left hς C.one_le_cast_M, hs, hH₀]
  let q := K₀ * (ς + m₂)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 / 3100000 :=
    (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hK₀)).trans num.localSize
  have hyD : y ∈ D₁ := (mem_sdiff.1 hy).1
  have hn := notMem_treatedRegion_of_componentsIn_eq_empty hY hempty hyD
  have hf : y ∉ near₉ := by
    intro hnear
    obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hnear
    rw [dinf_comm] at hd
    exact (h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion
      𝔫.toBoundaryParams.eMc_add_two_le hn hw).not_ge hd
  obtain ⟨hky, hgy, hθ⟩ := H.flow_at_site h₁₂ hcol hk hy hf (m₂ := m₂) fun z hz _ ↦
    (H.sources_le_secondBound h₂₃ hδ hC hCl he (mem_sdiff.2
      ⟨unionSites_mono hsub (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩)).trans (hbound z hz)
  have hw₀ : C₂₈ * ς ≤ q := mul_le_mul (by linarith only [num.flow, hβ, hC, h₂₈])
    (le_add_of_nonneg_right hm₂) hς (zero_le_one.trans hK₀)
  obtain ⟨w, hw, hnw, hwy⟩ := H.frame_at_old_centre hsub hh hv hGc hyD hw₀ fun h ↦
    (hn (h𝒳.treatedBoxRegion_subset_treatedRegion
      (h𝒳.chainReducedRegion_subset_treatedBoxRegion h))).elim
  have hg : cg * m₂ ≤ q := mul_le_mul num.gauge
    (le_add_of_nonneg_left hς) hm₂ (zero_le_one.trans hK₀)
  have hςq : ς ≤ q := (le_add_of_nonneg_right hm₂).trans
    (le_mul_of_one_le_left (add_nonneg hς hm₂) hK₀)
  have hg' := norm_mul_mul_sub_one_le (hθ.trans hg) ((hg₀ y hy).trans hςq)
    (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
  rw [mul_one, ← Units.val_mul, inv_mul_cancel_right] at hg'
  have hu := href y hyD
  have hbase := thirdError_base (G := G) (u := (ref₁) y) (k := k₂ y) (p := 3 * q)
    (hu.symm ▸ one_mem _) hGc (by rw [hky, hwy]) hw hgy
    (by linarith only [hnw, hq]) (by nlinarith only [hg', hq, hq']) (by linarith only [hq'])
  rw [hu, inv_one, mul_one] at hbase
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  rw [show 4 * (3 * q) = 12 * K₀ * (ς + m₂) by unfold q; ring]
  exact mul_le_mul_of_nonneg_right (by linarith only [num.surface_le, hK₀]) (by positivity)

/-- In the empty case of `prop:third-configuration`, control the second
gauge before choosing the third link. At the real pair this gives the
estimate needed to compare the outer rows of the centre. -/
theorem IsSecondOutput.gauge_empty_of_smallness (H : output₂)
    (num : ThirdConfigNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L Cfl (Cβ β) cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hempty : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hsub : Y₁ ⊆ Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hβ : 0 ≤ Cβ β) (h₂₈ : 0 ≤ C₂₈)
    (hm₂ : 0 ≤ m₂) (hς : 0 ≤ ς)
    (hs : C.M * ς + m₂ ≤ ϑ₅)
    (hbound : ∀ x ∈ (𝔖₁).Y, 𝔪₂ x ≤ m₂)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hv : ∀ y, v y ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (y : Site C.size) (hy : y ∈ (𝔖₁).Y) :
    k₂ y ∈ G.complexified ∧ ‖(k₂ y : Mat) - 1‖ ≤ 68 * K * (ς + m₂) := by
  have href := (third_data_empty (Y₃ := Y₃) (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (g := h₀) (v := v)
    (F := ⟨A₀, θ, v, 𝒜, y₂, y₃, h, k₂, k₃⟩) (h := h) (d₂ := y₂)
    (V := C.complexAverages B.config) (W := B.config) hY hempty).2.2
  exact H.gauge_empty num hY hempty hsub h₁₂ h₂₃ hδ hC hCl he hβ h₂₈ hm₂ (le_refl 0) hς
    (by simpa only [add_zero] using hs) hbound hh hk hg₀ hv hGc hcol href y hy

/-- The empty case of `prop:third-configuration` at the actual second
output. There is no inside estimate or stage frame. The exponent and
inner form of the link vanish identically. The bound of (iii) holds on
the whole domain, with the identity as reference. The remaining forms of
the link are assumed small, as `lem:chain-link` needs. -/
theorem IsSecondOutput.third_configuration_empty (H : output₂)
    (num : ThirdConfigNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L Cfl (Cβ β) cg C₂₈ κ KE ϑ K₀ K ϑ₂ ϑ₅)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hempty : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hsub : Y₁ ⊆ Y₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hβ : 0 ≤ Cβ β) (h₂₈ : 0 ≤ C₂₈)
    (hB : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀ B₁)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm₂ : 0 ≤ m₂) (hH₀ : 0 ≤ Hmax) (hς : 0 ≤ ς) (hτ : τ₀ ≤ ς)
    (hs : C.M * ς + m₂ + Hmax ≤ ϑ₅)
    (hbound : ∀ x ∈ (𝔖₁).Y, 𝔪₂ x ≤ m₂)
    (hbd : ∀ x ∈ (𝔖₁).Y, bd x ≤ Hmax)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁))
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hv : ∀ y, v y ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hm : (𝔖₁).AreLinkMaps n D₁ hr₁ hG₁ ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hZ : (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y ν.a₀v ν.a₁v Z₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hρ : ν.radius ≤ Z.radius)
    (hb : Z.bound = ν.bound) (hϑ : 0 ≤ ϑf)
    (ho : ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
      C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i))
    (hWp₂ : (𝔖₂).Y ⊆ Wp) (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius hr₁ hG₁ C.L))
    (hchart : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (J₁).outer W₂ x)
    (hAd : ∀ z ∈ D₁, ∀ X, ‖Ad (k₂ z) X‖ ≤ 2 * ‖X‖) :
    (∀ X ∈ 𝒳, χ X = 0) ∧ (J₁).inner = 0 ∧ (∀ i μ x, (J₁).exponent i μ x = 0) ∧
    (∀ x ∈ D₁, (ref₁) x = 1) ∧
    (∀ y ∈ (𝔖₁).Y, k₂ y ∈ G.complexified ∧
      ‖(k₂ y : Mat) - 1‖ ≤ 68 * K * (ς + m₂)) ∧
    IsFrame G (C.spacing 0 : ℂ) D₁ B.config
      (h𝒳.thirdConfig 𝔫.toBoundaryParams hL Wp D₁ D₂ D₃ Z A)
      (expMul (C.spacing 0 : ℂ) (out₁).field B.config)
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ k₂) ∧
    ∀ x ∈ D₁, unitNorm V₁ (out₁).field ((𝔖₁).D.spacingAt x) x ≤
      2 * Cfl * (𝔪₂ x + Cl * bd x) := by
  have href := (third_data_empty (Y₃ := Y₃) (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫)
    (g := h₀) (v := v)
    (F := ⟨A₀, θ, v, 𝒜, y₂, y₃, h, k₂, k₃⟩) (h := h) (d₂ := y₂)
    (V := C.complexAverages B.config) (W := B.config) hY hempty).2.2
  refine ⟨?_, rfl, fun _ _ _ ↦ rfl, href, ?_⟩
  · intro X hX
    apply (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec.1
    intro hx
    have he : X ∈ ℓ.componentsIn 𝒳 D₁ := mem_componentsIn.2 ⟨hX, unionSites_mono hx⟩
    rw [hempty] at he
    exact notMem_empty _ he
  have hK := zero_le_two.trans num.scale
  have hle : ς + m₂ ≤ ϑ₅ := by
    linarith only [le_mul_of_one_le_left hς C.one_le_cast_M, hs, hH₀]
  have hsite := H.gauge_empty num hY hempty hsub h₁₂ h₂₃ hδ hC hCl he hβ h₂₈ hm₂ hH₀ hς hs
    hbound hh hk hg₀ hv hGc hcol href
  refine ⟨hsite, ?_⟩
  have hθ := mul_nonneg hK ((add_nonneg hς hm₂).trans hle)
  have hτ' : τ₀ ≤ ϑ := by linarith only [hτ, num.link, hle, hm₂, hς, hθ]
  have ht : m₂ + Hmax + 68 * K * (ς + m₂) ≤ ϑ := by
    linarith only [hs, hς, hm₂, le_mul_of_one_le_left hς C.one_le_cast_M, hle, hθ,
      mul_le_mul_of_nonneg_left hle hK, num.link]
  exact H.secondConfig.third_configuration_empty (B := B₁) (s := m₂ + Hmax)
    (η := 68 * K * (ς + m₂)) hY hempty h₁₂
    (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₂₃) hWp rfl hδ (zero_le_one.trans hC)
    hCl he hB hH (fun x hx ↦ add_le_add (hbound x hx) (hbd x hx)) hsm hm hZ hc hρ hb hϑ
    ho hτ' (by positivity) ht (fun x hx ↦ hsite _ ((𝔖₁).D'.bc_mem_of_Ω_one_subset
      hc.Ω_one_subset hx)) hWp₂ hcol ha hz hp hchart hAd

end CoreLean.WilsonLoop.Label.AreSmallOld

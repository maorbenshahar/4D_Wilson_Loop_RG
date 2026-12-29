module

public import CoreLean.WilsonLoop.Core.ThirdConfigInputsCutoffs
public import CoreLean.WilsonLoop.Core.ThirdConfigClosedMaps

/-!
# Third configuration in the parameters of the pair

The second configuration is evaluated at the original families of
`prop:second-configuration`. The surface charts, stage frames and the
averages on exceptional bonds are local inputs. In particular we only
read the gauge of a component on the determining cells meeting its cut-off.

## References

Core `prop:third-configuration`, `eq:third-objects`, `lem:stage-frame`.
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
  {ϑcol ϑf ϑ Cl Cfl cg τ s : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}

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
local notation "Y₀" X:arg => Label.stageFrameSupport ℓ (ROperationParams.toOperationParams P) 𝒳 X 0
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

/-- Holomorphy in the parameters of the two previous configurations
and of the conjugated first boundary form. The surface and the frames
are required to be holomorphic on their own supports. -/
theorem IsSecondConfigMap.third_analyticAt (H : second)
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
    (ha : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ b ∈ bondsIn (Y₀ X), AnalyticAt ℂ (fun e ↦ aX e X b.1 b.2) p)
    (hk : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ x ∈ Y₀ X, AnalyticAt ℂ (fun e ↦ (kX e X x : Mat)) p)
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
  classical
  obtain ⟨-, -, -, -, hy, hk₂⟩ := H.holomorphic E B g₀ 𝔄 A p hadm hB h𝔄 h₃ hform
    (fun e ↦ J₂ e) (fun e ↦ h₂ e) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hX' : (𝔖₂).X ⊆ (𝔖₃).X := h₂₃.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hs := (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec.2.2.1
  refine third_objects_analyticAt_of_gauge (u := fun e ↦ u₁ e) (F := F) (d₂ := d₂)
    («χ» := χ) (aX := aX) («H₁» := fun e ↦ H₁ e) («k₂» := fun e ↦ k₂ e) (B := fun e ↦ B₁ e)
    (V := V) («y₂» := fun e ↦ y₂ e) hm hc τ s hJ
    (fun b hb ↦ hB b (bondsIn_mono (hX.trans hX') hb))
    (fun b hb ↦ hy b (bondsIn_mono hX hb)) hH hcut ?_ ?_ hV hdef
  · intro X hX b _ hb
    obtain ⟨hsub, hh⟩ := hs X hX b.2 hb
    exact ha X hX hsub b (stageFrameSupport_of_cutoff (h𝒳 := h𝒳) (hL := hL) hX hR hh b.1)
  intro x hx
  by_cases hw : x ∈ near₉
  · simp only [thirdTransformOn, ite_eq_left hw]
    exact hu x hx hw
  by_cases he : ∃ X ∈ 𝒳, x ∈ thirdCellSites ℓ χ X
  · simp only [thirdTransformOn, ite_eq_right hw, dite_eq_left he]
    obtain ⟨hX, hm⟩ := he.choose_spec
    obtain ⟨hsub, hnear, hfar, -⟩ := thirdCellSites_region (h𝒳 := h𝒳) (hL := hL) hX
      (hs _ hX) hm
    exact hk _ hX hsub x (mem_stageFrameSupport_of_far (hL := hL) hR hnear hfar 0)
  simp only [thirdTransformOn, ite_eq_right hw, dite_eq_right he]
  exact hk₂ x (mem_sdiff.2 ⟨h₁₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_sdiff.1 hx).1),
    (mem_sdiff.1 hx).2⟩)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- Reality of the same objects at a real pair. On the cell of an end
meeting a cut-off we use the real value of the gauge on the stage frame,
even if the cut-off vanishes at the end itself. -/
theorem IsSecondConfigMap.third_real (H : second)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hR : P.depth + 2 ≤ C.R n)
    (hm : maps) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hτ : τ ≤ ϑ) (hs : s ≤ ϑ)
    (hadm : adm (B p) (g₀ p) (𝔄 p) (A p))
    (hJ : (𝔖₁).IsLinkArgument n D₁ hG₁ ν U M.centre τ s (arg₁ p))
    (hB : ∀ b ∈ bondsIn (𝔖₃).X, (B p).config b.1 b.2 ∈ G.carrier)
    (hg₃ : ∀ x ∈ (𝔖₃).Y, (B p).gauge x ∈ G.carrier)
    (hg₂ : ∀ x ∈ (𝔖₂).Y, g₀ p x ∈ G.carrier)
    (hg₁ : ∀ x ∈ (𝔖₁).Y, g₁ p x ∈ G.carrier)
    (h₃ : ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 p b.1 b.2 ∈ G.lie ∧ (H₃ p) b.1 b.2 ∈ G.lie)
    (hform : ∀ b ∈ bondsIn (𝔖₂).X, (A p).form₂ b.1 b.2 ∈ G.lie)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, AdF1 (fun x ↦ ((k₂ p) x)⁻¹) (H₁ p) b.1 b.2 ∈ G.lie)
    (hcut : ∀ b ∈ bondsIn K₂, (F p).cutField (d₂ p) b.1 b.2 ∈ G.lie)
    (hu : ∀ x ∈ (𝔖₁).Y, x ∈ near₉ → (F p).gauge x * (F p).v x ∈ G.carrier)
    {Q Qℝ : Set E} {c : Finset (C.pi n ℓ.ord_le).Idx → E → Config N C.size}
    {W : E → Config N C.size} (hp : p ∈ Qℝ)
    (hv : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameValues G ℓ P 𝒳 X Q Qℝ (c X) W
      (fun e ↦ aX e X) (fun e ↦ kX e X))
    (hV : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → V p i b.1 b.2 ∈ G.carrier)
    (hdef : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → C.IsAverageDefined i hi (W₁ p) b ∧
      ‖(((V p).transform (fun x ↦ ((u₁ p) x)⁻¹) i b.1 b.2 *
        (C.complexAverages (W₁ p) i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    (∀ b ∈ bondsIn (𝔖₁).X, (arg₁ p).inner b.1 b.2 ∈ G.lie) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (arg₁ p).exponent i b.1 b.2 ∈ G.lie) ∧
    (∀ x ∈ (𝔖₁).Y, (u₁ p) x ∈ G.carrier) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, M.move (arg₁ p) b.1 b.2 ∈ G.lie) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      M.exponent (arg₁ p) i b.1 b.2 ∈ G.lie) ∧
    (∀ b ∈ bondsIn (𝔖₁).X, (M.eval τ s (arg₁ p)).field b.1 b.2 ∈ G.lie) ∧
    ∀ x ∈ (𝔖₁).Y, (outGauge p) x ∈ G.carrier := by
  obtain ⟨-, -, -, -, hy, hk₂⟩ := H.real _ _ _ _ hadm hB hg₃ hg₂ h₃ hform (J₂ p) (h₂ p) rfl rfl
  have hX : (𝔖₁).X ⊆ (𝔖₂).X := h₁₂.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hX' : (𝔖₂).X ⊆ (𝔖₃).X := h₂₃.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hsupp := (exists_third_stage_cutoffs ℓ P 𝒳 Y₁ hL).choose_spec.2.2.1
  refine third_objects_real_of_gauge (u := u₁ p) (F := F p) (d₂ := d₂ p)
    («χ» := χ) (aX := aX p) («H₁» := H₁ p) («k₂» := k₂ p) (B := B₁ p) (V := V p)
    («y₂» := y₂ p) hm hc hτ hs hJ (fun b hb ↦ hB b (bondsIn_mono (hX.trans hX') hb))
    hg₁ (fun b hb ↦ hy b (bondsIn_mono hX hb)) hH hcut ?_ ?_ hV hdef
  · intro X hX b _ hb
    obtain ⟨hsub, hh⟩ := hsupp X hX b.2 hb
    exact ((hv X hX hsub).cutoff_real (h𝒳 := h𝒳) (hL := hL) hp hX hR hh b.1).1
  intro x hx
  rw [thirdTransformOn]
  split
  · exact hu x hx ‹_›
  split
  · rename_i he
    obtain ⟨hX, hm⟩ := he.choose_spec
    obtain ⟨hsub, hnear, hfar, -⟩ := thirdCellSites_region (h𝒳 := h𝒳) (hL := hL) hX
      (hsupp _ hX) hm
    exact (hv _ hX hsub).gauge_real p hp x
      (mem_stageFrameSupport_of_far (hL := hL) hR hnear hfar 0)
  exact hk₂ x (mem_sdiff.2 ⟨h₁₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_sdiff.1 hx).1),
    (mem_sdiff.1 hx).2⟩)

end Label.AreSmallOld

end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.StageFrameSharedSum
public import CoreLean.WilsonLoop.Core.StageFrameSharedStraight

/-!
# Real centres and the endpoints of the stage rows

## Main statements

* `isLinkCentre_of_stageRows` uses direct comparisons on common rows and
  the straight extensions on the added rows.
* `IsAddedStageEnd.isThirdRowFactor` gives the logarithm test in the parent frame.

## Implementation notes

Keep the real comparison separate from the small complex change of gauge.
Only the latter enters the correction at a shared end.

## References

Core `lem:stage-frame` (b)–(d), `cor:axial-straight`, `eq:link-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField SmallFieldBlocks AverageHolo DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {ν : FlowNumbers} {α β d t : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Centre

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {Z : MinimiserCentre G S} {U : SupportField G 𝔖.X} {g : Site S.size → G.carrier}

local notation "straight" => exists_stageRealData_le hr hG
local notation "rad" => Exists.choose (And.right (Exists.choose_spec straight))

/-- The centre test of `lem:stage-frame` (b) in the box gauge. On the
additional rows use the comparison of `stageBox_rows`. The constant of
the logarithm is independent of the real centre and of the stage. -/
theorem LocalisedSetting.isLinkCentre_of_stageRows {ϑf : ℝ}
    (hZ : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z)
    (hdata : Z.data = Data.averages hr Z.field)
    (hradius : ν.radius ≤ Z.radius) (hbound : Z.bound = ν.bound)
    (ha : 0 ≤ α) (ha' : α ≤ rad) (hb : 0 ≤ β) (hb' : β ≤ rad)
    (ht : 0 ≤ t) (ht' : t ≤ G.exists_isMoveOn_of_mem_sup.choose)
    (hc : (straight).choose * (α + β) + d ≤ t) (hf : 2 * t ≤ ϑf)
    (hcommon : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      b ∈ 𝔖.D.layerBonds i hi →
      ‖(((stageRealData Z g i b.1 b.2 : GLN) *
        (Data.averages hr (U.extend 1) i b.1 b.2 : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤ t)
    (hadded : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      b ∉ 𝔖.D.layerBonds i hi → ∃ v w : G.carrier,
        HasStraightRow hr hG (Z.field.gauge g⁻¹) α i hi b v ∧
        HasStraightRow hr hG (U.extend 1) β i hi b w ∧
        ‖((v : GLN) : Mat) - ((w : GLN) : Mat)‖ ≤ d) :
    𝔖.IsLinkCentre hr hG ν ϑf U (fun x ↦ g x) Z := by
  refine ⟨hZ, fun _ _ ↦ (g _).2, ⟨stageRealData Z g, fun i hi ↦ ?_,
    fun i hi b _ _ ↦ stageRealData_transform Z g i hi b⟩, hradius, hbound⟩
  refine (G.exists_isMoveOn_of_mem_sup.choose_spec.2.2 ht ht' (fun b _ ↦ ?_)
    (fun b hb ↦ ?_)).mono Subset.rfl hf
  · exact Subgroup.mem_sup_right (mul_mem (Subtype.prop _) (inv_mem (Subtype.prop _)))
  obtain ⟨hl, hy⟩ := mem_inter.1 hb
  by_cases h : b ∈ 𝔖.D.layerBonds i hi
  · exact hcommon i hi b hl hy h
  exact ((straight).choose_spec.2.choose_spec.2 hdata ha ha' ‹0 ≤ β› hb'
    (hadded i hi b hl hy h)).trans hc

end Centre

namespace Label.AreSmallOld

open IsSmallOld StageFrameData

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {x : Site C.size}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size}
  {Q Qℝ : Set E} {c : ℕ → E → Config N C.size}
  {T : ℕ → StageFrameData G C.toScales E} {p : E}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "parent" => T (m + 1)
local notation "k" => StageFrameData.gauge (parent) (Rₘ (m + 1)) p
local notation "chart" => exists_anchorBound_relativeGauge G C.L
local notation "K" => Exists.choose (Exists.choose_spec chart)

variable {B : FlowBase N C.toScales} {f : Form1 N C.size}


/-- The endpoint hypothesis of `stageFrameFamily_run_of_form_control` in
`lem:stage-frame` (c). Test the parent only at surviving sites. The
two exponential estimates pay for removing the gauge of the move at
the outer end and the relative gauge at either end. -/
theorem IsAddedStageEnd.isThirdRowFactor {a δ η τ ϑf ϑ ϑ' : ℝ}
    {z g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {F F₀ : MinimiserCentre G C.toScales}
    (ha : h𝒳.IsAddedStageEnd hX hL 𝔫 m x) (hm : ord + m < n)
    (hR : P.depth + 2 ≤ C.R n) (hp : p ∈ Q)
    (h : (parent).Ready (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n
      (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ (c (m + 1)))
    (hrp : (Rₘ (m + 1)).HasStageRestriction n (Yₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑf ϑ ((parent).a + (parent).b) U ((parent).argument p) (c (m + 1) p) ((parent).transform p))
    (ht : ϑ ≤ 1 / 16)
    (hg : 2 * (|cg| * stageFlowSize Cl ((parent).a + (parent).b)) + (parent).γ ≤ 1 / 16)
    (hc : (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑ' (restrict (Rₘ m).X U) g F)
    (hw : ∀ y ∈ (Rₘ m).Y, (stageCutoffGauge h𝒳 hX hL 𝔫 m B f z k * g⁻¹)
      (bc (Rₘ m).D'.toDomSeq y) ∈ G.complexified)
    (hU : IsReferenceField (Rₘ m) 𝔫.cubeTest.hG α (restrict (Rₘ m).X U))
    (hB : (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν (restrict (Rₘ m).X U) F₀ τ B)
    (hα : α ≤ (chart).choose) (hτ : τ ≤ (chart).choose)
    (hf : ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l, StageStrip ℓ P.toOperationParams X m y l →
      unitNorm (c (m + 1) p) f (((h𝒳 X hX).stageLocalSeq hL 𝔫 m).spacingAt y) y +
        ChainFar.gaugeError (z y) ≤ a * Real.exp (-(δ / 4) * l))
    (ho : a * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ)) ≤ d)
    (hi : a * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)) ≤ d)
    (hd : 2 * d ≤ (chart).choose) (hη : 2 * (K * (2 * d) + 2 * d) ≤ η)
    (hs : η ≤ 1 / 32) :
    IsThirdRowFactor G η ((stageCutoffGauge h𝒳 hX hL 𝔫 m B f z k x)⁻¹ * k x) := by
  constructor
  · exact ha.group_of_centre (T := T) (c := c) (h := stageCutoffGauge h𝒳 hX hL 𝔫 m B f z k)
      hp h hc hw (fun y _ ↦ by simp)
  have hrep := hB.isBaseRep.congr (eqOnBondsIn_toConfig_extend_restrict (Rₘ m).X U 1)
    (.refl _ _)
  exact (ha.anchorBound (B := B) («k» := k) (z := z) (f := f) hm hR
    hU.mem_regularFields hrep hα hτ
    (fun y hy ↦ stageStar_gauge hm h hp hrp ht hg (subset_siteNbhd _ _ (mem_sdiff.1 hy).1)
      (stageFrameSupport_mono (Nat.le_succ m) hy)) hf ho hi hd hη hs).1

end Label.AreSmallOld
end CoreLean.WilsonLoop

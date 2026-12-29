module

public import CoreLean.WilsonLoop.Core.ThirdConfigActualBoundary

/-!
# Local estimates for the third configuration

In `prop:third-configuration` (ii) a box row outside the stage supports has
two different rates, according to the distance of its ends from the hole.
The stage comparison instead uses the field on the two cells and the gauge
error at an end where the cut-off vanishes. We keep these costs separate
before applying the logarithm, using the site gauge of the third link.

## References

Core `prop:third-configuration`, `lem:stage-frame`, `eq:third-objects`.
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
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ Hinner Hreal : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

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
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

variable {x : Site C.size}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "lab" => Label.toDomainSeq ℓ
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ (Wp ⊔ Label.treatedRegion ℓ 𝒳)

variable {p sh : ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D Hinner Hreal a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂

local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "σ" => chainWidth C n (ROperationParams.toOperationParams P)

variable {KE ϑbox δn δmax qE ωh K : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "bounds" => IsThirdRowComparison.exists_stage_average
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "radius" => Exists.choose bounds
local notation "coeff" => Exists.choose (And.right (Exists.choose_spec bounds))
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "rows" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE
  (FlowNumbers.rate ν) ϑbox δn δmax δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn

local notation "boxRadius" => IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L
local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L
local notation "avgCoeff" => Exists.choose (And.right (Exists.choose_spec avgBounds))
local notation "q₂" => C.spacing hₛ / C.spacing n * (C₂₈ * ς)
local notation "u₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁)
  (ThirdSurfaceFields.v F₁) χ kX k₂

local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "rightEnd" => CubeGrid.centre (C.cells i hi)
  (Prod.snd b + unit _ (Prod.fst b))
local notation "E₁" => thirdExponent h𝒳 hL χ u₁ rows W₁

/-- A local comparison can be used with the site gauge, without taking
the supremum in `eq:third-smallness`. -/
theorem thirdExponent_at_le {r d : ℝ} (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hc : IsThirdRowComparison G d ((rows).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
      (C.complexAverages W₁ i b.1 b.2)) (hd : d ≤ r)
    (hs : r ≤ 1 / 32) (hl : 34 * r ≤ (exists_bondRows_mem_lieC G).choose) :
    ‖(E₁) i b.1 b.2‖ ≤ 68 * r := by
  rw [thirdExponent_transformAt (F := F₁)]
  have hd' := (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 34)).trans hl
  exact (IsThirdRowComparison.exponent (h := h₁) («V» := rows) (W := W₁)
    H hc (hd.trans hs) hd').2.1.trans (mul_le_mul_of_nonneg_left hd (by norm_num))

/-- Part (ii) on a box bond with no stage support in either cell. With
two far ends the surface cost disappears. With one near end the layer
must be the old order, so the crossing is charged to `r'_h`. -/
theorem IsSecondOutput.thirdExponent_box (out₂ : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hbox : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → HasThirdBoxData h𝒳 hL 𝔫 A R s z X ϑbox δn hX)
    (hbox' : ϑbox ≤ (boxRadius).choose) (hdn : δn ≤ 1 / 2)
    (hloc : (loc).HasCollar supp) (ha₀ : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hs : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hv : ∀ x, v x ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hcol : 0 ≤ ϑcol) (hsmall : cg * ϑcol ≤ 1 / 4)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr Hinner Hreal D) (hD : D.third = c₁)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hsh₀ : 0 ≤ sh) (hβ : β ≤ 1)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ z ≤ sh)
    (he : ε ≤ 1 / 131072) (htp : 512 * ε ≤ p) (hp₀ : 0 ≤ p) (hgp : cg * sh ≤ p)
    (hq₂ : 0 ≤ q₂) (h₂ : 2 * (2 * ((1 + Cfl) * sh) + q₂) ≤ p)
    (hps : p ≤ 1 / 1024) (havg : 10 * p ≤ (avgBounds).choose)
    (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς) (hn' : 0 ≤ δn) (hω : 0 ≤ ωh)
    (hK : 2 ≤ K) (hKp : avgCoeff * (10 * p) ≤ K * r')
    (hsize : K * (ς + r') ≤ 1 / 32)
    (hlog : 34 * (K * (ς + r')) ≤ (exists_bondRows_mem_lieC G).choose)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hz' : ∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) :
    ‖(E₁) i b.1 b.2‖ ≤ 68 * K *
      (if b ∈ C.bondsMeeting i hi near₉ then r' else ς * C.spacing i / C.spacing n + δn) := by
  obtain ⟨hzero, hin, ⟨X, hX, hx⟩, hends⟩ := (H.box_or_stage (𝔫 := 𝔫)).resolve_left
    (by rintro ⟨X, hX, z, hz, hne⟩; exact hne (hz' X hX z hz))
  have hs₀ := hϑ.trans hς
  have hdiv := div_nonneg (C.spacing_pos hₛ).le (C.spacing_pos n).le
  have hr : δn ≤ r' := by linarith only [hsh₀, hω, mul_nonneg hs₀ hdiv]
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hi₀ := (C.spacing_pos i).le
  have hn₀ := (C.spacing_pos n).le
  have hle : (if b ∈ C.bondsMeeting i hi near₉ then r' else ς * C.spacing i / C.spacing n + δn) ≤
      ς + r' := by
    split
    · exact le_add_of_nonneg_left hs₀
    rw [mul_div_assoc]
    exact add_le_add (mul_le_of_le_one_right hs₀
      ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin.le))) hr
  have hm := mul_le_mul_of_nonneg_left hle hK₀
  have hs' := hm.trans hsize
  have hl' := (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 34)).trans hlog
  rw [mul_assoc]
  by_cases hf : leftEnd ∉ near₉ ∨ rightEnd ∉ near₉
  · have hI' := bondsMeeting_componentInterior_two_subset hin.le
      ((h𝒳 X hX).boxBonds_subset_bondsMeeting_componentInterior_two hL hx)
    have hU' := Scales.bondsWithin_mono (componentInterior_subset X) hI'
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX
      (Scales.mem_bondsWithin.1 hU').1 (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
    obtain ⟨hpair, hW, Z', A', B', F, hlab, hB⟩ := hbox X hX hXY
    obtain ⟨hmem, hnorm⟩ := hB i hi hin b hx
    let d := if b ∈ C.bondsMeeting i hi near₉ then p else 0
    have hd : 0 ≤ d := by unfold d; split <;> first | exact le_rfl | exact hp₀
    have hdp : d ≤ p := by unfold d; split <;> first | exact le_rfl | exact hp₀
    have hcross (h : leftEnd ∈ near₉ ∨ rightEnd ∈ near₉) : 7 * ε ≤ d ∧ cg * sh ≤ d := by
      rw [show d = p from ite_eq_left (Scales.mem_bondsMeeting.2 h)]
      exact ⟨by linarith only [htp, hp₀], hgp⟩
    refine thirdExponent_at_le H (H.comparison_box_far (hX := hX) (kX := kX) (aX := aX)
      out₂ hY h₁₂ hin hx
      hzero hf hlab hmem hnorm hdn hpair hbox' hW hloc ha₀ hz hp hdef hs hWp hc₂ hb hy hh hk hv
      hGc hg hcol hsmall hI (by linarith only [he]) hδ hsh₀ hsh hd
      (by linarith only [hdp, hps]) hcross) ?_ hs' hl'
    split
    · rename_i hm'
      have heq := hends.resolve_left (fun h ↦ (Scales.mem_bondsMeeting.1 hm').elim h.1 h.2)
      refine max_le (mul_le_mul hK ?_ (by positivity) hK₀) (le_trans ?_ hKp)
      · rw [heq.1]
        linarith only [mul_le_mul_of_nonneg_right hς hdiv, hsh₀, hω]
      have hcf := (avgBounds).choose_spec.2.choose_spec.1
      exact (show 6 * d ≤ 10 * p by linarith only [hdp, hp₀]).trans
        (le_mul_of_one_le_left (by positivity) hcf)
    · rename_i hm'
      rw [show d = 0 from ite_eq_right hm', mul_zero, mul_div_assoc]
      exact max_le (mul_le_mul hK (add_le_add_left
        (mul_le_mul_of_nonneg_right hς (by positivity)) _) (by positivity) hK₀) (by positivity)
  push Not at hf
  have hi' : i ≤ hₛ := by
    exact le_of_not_gt fun h ↦ H.notMem_of_oldOrder_lt (𝔫 := 𝔫) h
      (C.centre_mem_bondCells_left hi b) hf.1
  refine thirdExponent_at_le H (IsThirdExponentBond.comparison_box_near (aX := aX)
    (kX := kX) out₂
    hY.subset_of_nonempty_inter hY₂.subset_of_nonempty_inter hsub hc hb hy hi' hf.1 hf.2
    hI hD hv hχ₂ hδ hC hsh₀ hβ hsh he htp hp₀ hq₂ h₂ hps havg) ?_ hs' hl'
  rw [ite_eq_left (Scales.mem_bondsMeeting.2 (.inl hf.1))]
  exact hKp

local notation "fieldCost" X:arg y:arg => stageFieldBound C n KE (FlowNumbers.rate ν) ϑbox δn δ'
  (sc y) (DomainSeq.spacingAt old y) (DX X y) (dj X y) (ω X)

/-- Part (ii) when either block intersects the cut-off. The quantity
`r` bounds the local field cost on the two blocks. The gauge cost `p` is
needed only at ends where the cut-off is zero. Both membership tests
come from the stage frame on its actual support. -/
theorem IsSecondOutput.thirdExponent_stage (out₂ : output₂)
    (hsub : Y₁ ⊆ Y₂) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hm : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht : 0 ≤ t) (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hX : X ∈ 𝒳) (hcut : ∃ z ∈ C.bondCells hi b, χ X z ≠ 0)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hstage : X ⊆ Y₁ → stage X)
    {T : Type*} {Q Qℝ : Set T} {u : T} {c W : T → Config N C.size}
    {a : T → Form1 N C.size} {k : T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hval : IsStageFrameValues G ℓ P 𝒳 X Q Qℝ c W a k) (hu : u ∈ Q)
    (hV : (rows) i b.1 b.2 = C.complexAverages (c u) i b.1 b.2)
    (ha : a u = aX X) (hk : k u = kX X) (hw : W u = W₂)
    (hk₂ : ∀ x ∈ (𝔖₁).Y, k₂ x ∈ G.complexified)
    (hR : P.depth + 2 ≤ C.R n) (hχ : ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : ∀ x ∈ C.bondCells hi b, fieldCost X x ≤ r)
    (he : ∀ x, x = leftEnd ∨ x = rightEnd → χ X x = 0 →
      KE * (δn + (old).spacingAt x / C.spacing n *
        Real.exp (-(1 / 2) * ν.rate * DX X x) * ϑbox + P.depth * δmax) + ω X ≤ p)
    (hr₀ : 0 ≤ r) (hs : r ≤ radius) (hp : 0 ≤ p)
    (hsize : max (coeff * r) p ≤ 1 / 32)
    (hlog : 34 * max (coeff * r) p ≤ (exists_bondRows_mem_lieC G).choose) :
    ‖(E₁) i b.1 b.2‖ ≤ 68 * max (coeff * r) p := by
  have hS := h𝒳.third_stageFrameSupport hL hX hR H.1
    (fun y hy ↦ (hsupp X hX y hy).2) hcut
  obtain ⟨y, hy', hχy⟩ := hcut
  obtain ⟨hXY, z', hz, hd'⟩ := hsupp X hX y hχy
  have hz' (x) (hx : x ∈ C.bondCells hi b) := H.stage_cells hX hz hd' hy' hx
  have hcells := third_cells hc hb hy
  have hframe := (hval.eq_gauge u hu).mono hS
  rw [ha, hw, hk] at hframe
  rw [Scales.complexAverages_of_le (c u) hi] at hV
  obtain ⟨A', hW, hA⟩ := third_prelink_move (Y₁ := Y₁) hsub out₂.collarFlow
    out₂.chainLink.isFlowArgument.isFlowSource.norm_le
  refine thirdExponent_at_le H ?_ le_rfl hsize hlog
  refine (hstage hXY).comparison (F := F₁) (Y := Y₁) («d₂» := d₂) («V» := rows)
    («W₂» := W₂) (U := Z.base) hX H hm ht ht' hU.mem_regularFields
    (hcells.trans (𝔖₁).Y_subset_X) (hW.mono hcells) ?_ hV hframe hz'
    (fun x _ ↦ hχ x) ?_ hr hr₀ hs hp ?_ ?_
  · intro c hc
    obtain ⟨h, h'⟩ := hA c (bondsIn_mono hcells hc)
    exact ⟨h, h'.trans hmove⟩
  · rw [← ha]
    exact fun b hb ↦ hval.field_mem u hu b (bondsIn_mono hS hb)
  · intro x hx X' hX' hx'
    obtain ⟨-, z'', hz'', hd''⟩ := hsupp X' hX' x hx'
    exact eq_of_mem_unionSites_of_mem_largeComponents
      (h𝒳 X' hX').mem_largeComponents (h𝒳 X hX).mem_largeComponents
      (H.stage_cells hX' hz'' hd'' hx hx).2.2 (hz' x hx).2.2
  intro x hx hxχ
  have hxb : x ∈ C.bondCells hi b := by
    rcases hx with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  have hdet : x ∈ detB ℓ.toDomainSeq.toDomSeq := by
    obtain ⟨hl, hr⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds H.1
    rw [mem_detB_iff_bc_eq]
    exact hx.elim (fun h ↦ h.symm ▸ hl) (fun h ↦ h.symm ▸ hr)
  have hbc : bc (old).toDomSeq x = x := by
    obtain ⟨hl, hr⟩ := (old).bc_centre_of_mem_layerBonds H.mem_old_layer
    exact hx.elim (fun h ↦ h.symm ▸ hl) (fun h ↦ h.symm ▸ hr)
  have hx' := hz' x hxb
  have hf := (IsStageFrameBounds.outside_surface (Y := Y₁) (𝔫 := 𝔫) hx'.2.1 hL).1
  have hg := (hstage hXY).gauge_eq x hdet hx'.1 hf
  rw [hbc] at hg
  have hmem := hval.gauge_mem u hu x (hS hxb)
  rw [hk, hg] at hmem
  refine ⟨Subgroup.mem_sup_left ?_, he x hx hxχ⟩
  simpa using mul_mem (inv_mem (hk₂ x (hcells hxb))) hmem

include h𝒳 hL in
omit [NeZero N] [CompactSpace G.carrier] in
/-- The full stencil for the modulus in (i) fits in the component and
misses the surface strip. Above the old order we use the distance of
the layer of the site itself from the hole. -/
theorem third_stage_holder_stencil (hX : X ∈ 𝒳) {y : Site C.size}
    (hy : y ∈ ℓ.stageCells P.toOperationParams X) (hxy : dinf x y ≤ 2 * C.L ^ sc y)
    {z : Site C.size} (hz : dinf x z ≤ C.L ^ sc x + 2) :
    z ∈ (C.pi n ℓ.ord_le).unionSites X ∧ z ∉ near₉ ∧ z ∉ K₂ := by
  obtain ⟨j, hj, -⟩ := (mem_filter.1 hy).2
  have hn : 28 ≤ C.L ^ n := hL.trans (Nat.le_self_pow (by omega) _)
  have hσ := (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hy hxy (x := x) (by simp)).2.1
  refine ⟨(h𝒳 X hX).mem_unionSites_of_dinf_stageCells_le_four_mul hy ?_, ?_⟩
  · have := Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le x)
    have := Nat.pow_le_pow_right C.L_pos (ℓ.sc_toDomainSeq_le y)
    have := dinf_triangle z x y
    rw [dinf_comm x z] at hz
    omega
  have hm : 14 ≤ C.L ^ mc := (by omega : 14 ≤ C.L).trans
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hmc, hw⟩ := thirdPair_numbers (C := C) n P (by omega) hm
    𝔫.toBoundaryParams.eMc_add_two_le
  have hfar (w) (hw' : w ∈ hole) : σ / 4 < dinf z w := by
    have := dinf_triangle x z w
    have := hσ w hw'
    by_cases hsc : sc x ≤ hₛ
    · have := Nat.pow_le_pow_right C.L_pos hsc
      omega
    have hΩ : x ∈ (old).Ω (sc x) :=
      h𝒳.Ω_subset_chainOldΩ _ (ℓ.le_sc_iff.1 le_rfl)
    have hdeep : C.M * C.L ^ (sc x - 1) ≤ dinf w x :=
      (h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL (by omega : hₛ < sc x) w hw' x hΩ).trans
        (Nat.sub_le _ _)
    have hpow : 28 * C.L ^ sc x ≤ C.M * C.L ^ (sc x - 1) := by
      calc
        _ ≤ C.L * C.L ^ sc x := Nat.mul_le_mul_right _ hL
        _ = C.L ^ 2 * C.L ^ (sc x - 1) := by rw [← pow_succ', ← pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos
          (by have := C.eM₂_add_two_le; omega))
    rw [dinf_comm w x] at hdeep
    omega
  constructor
  · intro h
    obtain ⟨w, hw', hd⟩ := mem_siteNbhd.1 h
    have := hfar w hw'
    rw [mul_assoc] at hd
    omega
  · intro h
    obtain ⟨w, hw', hd⟩ := mem_siteNbhd.1 (mem_inter.1 (mem_inter.1 h).2).1
    exact (hfar w hw').not_ge hd

omit [NeZero N] [CompactSpace G.carrier] in
/-- The local field estimate of (i) with the modulus of the stage field,
for sites of the punctured domain in the support of a stage cut-off. -/
theorem IsStageFrameBounds.thirdInner_stage_holder (H : stage X) (hX : X ∈ 𝒳)
    (hx : x ∈ (𝔖₁).Y) {y : Site C.size}
    (hy : y ∈ ℓ.stageCells P.toOperationParams X) (hxy : dinf x y ≤ 2 * C.L ^ sc y)
    {κ : ℝ} {φ : Site C.size → ℝ} (hφ : IsUnitCutoff C.toScales (sc x) κ φ)
    (hχ : ∀ z, dinf x z ≤ C.L ^ sc x + 1 → χ X z = φ z)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ (2 + 16 * κ) *
        (fieldCost X x + (𝔖₁).unitHolder β Z.base.toConfig (aX X) x) := by
  have h := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hy hxy (x := x) (by simp)
  have hκ := hφ.nonneg
  refine le_trans (unitNorm_add_unitHolder_thirdInner_stage_le (F := F₁)
    («d₂» := d₂) (h𝒳 := h𝒳) Z.base.isGField_toConfig hX hβ hβ' ((𝔖₁).unitCube_subset x hx) hφ hχ ?_)
    (mul_le_mul_of_nonneg_left (add_le_add_left (H.field_le x h.1 h.2.1) _) (by positivity))
  intro μ z hz
  change dinf x z ≤ C.L ^ sc x + 1 at hz
  have hh {z} := third_stage_holder_stencil (h𝒳 := h𝒳) (hL := hL) (Y₁ := Y₁)
    (𝔫 := 𝔫) hX hy hxy (z := z)
  have h₀ := hh (z := z) (by omega)
  have h₁' := hh (z := z + unit _ μ) ((dinf_triangle _ z _).trans
    (by have := dinf_self_add_unit z μ; omega))
  exact ⟨fun h ↦ h₀.2.2 (mem_bondsIn.1 h).1, mem_bondsIn.2 ⟨h₀.1, h₁'.1⟩,
    h₀.2.1, h₁'.2.1⟩

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Zc : MinimiserCentre G C.toScales} {K₀ κ e₃ κχ tΛ ϑ₅ Hmax m₂ : ℝ}

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX u₁ rows B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅

local notation "disc" => DomainSeq.exists_moveChartAt G (Scales.L (CubeSystem.toScales C))
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)
local notation "rad" => thirdAverageRadius
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L

/-- **The data of the third link without the glued form are small** (Core,
`prop:third-configuration`, `lem:chain-link`) at the sizes of `third_configuration_pair`: `𝐒₀` and
`𝔶₂` by the second configuration, also in the hole, `𝐇'₁` on the collar by assumption. -/
theorem IsSecondOutput.isSmallLinkArgument_of_sizes (H₂out : output₂)
    (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) (hsub' : Y₂ ⊆ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈)
    (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀) (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hς : 0 ≤ ς) (hς₅ : ς ≤ ϑ₅) (ht₀ : 0 ≤ t) (hτ₀ : 0 ≤ τ₀) (hτ : τ₀ ≤ ς)
    {σ₂ ϑ₂ : ℝ} (hσ : 0 ≤ σ₂) (hS : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂) (hsource : t + τ₀ + σ₂ ≤ ϑ₂)
    (h₂ : (1 + 2 * Cfl) * ϑ₂ ≤ 1 / 1024)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) H) :
    (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁) := by
  have h₅ := hς.trans hς₅
  have hϑ₅ : 1200 * (ϑ₅ * (C₂₈ + 1)) ≤ 1 / 3100000 := by
    nlinarith only [hsize, mul_le_mul_of_nonneg_right hcoeff h₅, mul_nonneg hCfl h₅,
      mul_nonneg hcβ h₅, h₅]
  have h₅₀ := mul_nonneg h₅ hc₂₈
  have hσ₂ : σ₂ ≤ ϑ₂ := by linarith only [hsource, ht₀, hτ₀]
  refine H₂out.isSmallLinkArgument_thirdLinkArgument hY₂ hsub' h₁₂ hχ₂
    (by positivity) (by nlinarith only [hϑ₅, mul_le_mul_of_nonneg_left hς₅ hc₂₈, hς, hς₅])
    (fun x hx ↦ (H₂out.collarFlow.unitNorm_le_linkSource hδ hCfl hx (β := β)).trans ?_)
    (.of_unitNorm_le (fun _ _ ↦ C.spacing_monotone (Nat.zero_le _)) fun b hb ↦
      (h₂in.unitNorm_form_le b.2 (LocalisedSetting.Y_subset_plusSites _
        (unionSites_mono hsub' (mem_bondsIn.1 hb).1))).trans
          (by linarith only [hτ, hς₅, hϑ₅, h₅₀, h₅])) hHs
  linarith only [mul_le_mul_of_nonneg_left ((hS x hx).trans hσ₂) hCfl, h₂, hσ.trans hσ₂]

/-- Conditional assembly at `def:chain-pair` (v), with `C₃₁ = 68 K`.
The centre and restriction are separate inputs. The surface and stage
field bounds retain their local rates, as do box rows disjoint from the
stage supports. See `thirdExponent_stage` for rows meeting a stage. -/
theorem IsSecondOutput.third_configuration_pair (H₂out : output₂)
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
    (hA : A = h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr Hinner Hreal D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κχ)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hκχ : 0 ≤ κχ) (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hK : 2 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose) (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) H)
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hkX : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Zc)
    (hmT : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    {Z₃ : MinimiserCentre G C.toScales} {K₁ ς₃ : ℝ} (hzbox : z = 𝒵.box)
    (hfirst : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ 𝒵.box Z₃ Z Wp Cfl Cl e K₁ ϑbox τ₀ ς₃ B 𝔄 A h₀ y₃ k₃)
    (hf : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δn)
    (hbox' : ϑbox ≤ (boxRadius).choose)
    (hloc : (loc).HasCollar supp) (ha₀ : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hsupp₁ : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    {r : ℝ} {L eMc : ℕ} {Km : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ ε₀ : ℝ} {Wn : GField G (C.cellNum n)}
    (hZ : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f Km Kd c₉ B₈ ε₀ Wn)
    (h𝔫 : 𝔫.MinimiserSetting Km hr hG eMc)
    (hν : 0 ≤ 𝔫.cubeTest.a₀v) (hν' : 𝔫.cubeTest.a₀v ≤ rad)
    (hcd : Kd.Cd * (2 * P.aStar) ≤ rad) (hB₆ : Kd.B₆ * (Kd.Cd * (2 * P.aStar)) ≤ rad)
    (hx : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n)
        (boxPairReferenceAt ℓ P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n))
        (f X).box (f X).old.toComplex) ((f X).starForms ℓ X))
    {T : Type*} {Q Qℝ : Set T} {u : T} {W : T → Config N C.size}
    {c : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
    {a : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
    {k : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : u ∈ Q) (hw : W u = W₂) (hR : P.depth + 2 ≤ C.R n)
    (hval : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameValues G ℓ P 𝒳 X Q Qℝ (c X) W (a X) (k X) ∧
      c X u = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f ∧ a X u = aX X ∧ k X u = kX X)
    (hφ : ∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 → ∃ φ, IsUnitCutoff C.toScales (sc x) κχ φ ∧
      ∀ z, dinf x z ≤ C.L ^ sc x + 1 → χ X z = φ z)
    (hχK : 2 + 16 * κχ ≤ 68 * K)
    {σ₂ ϑ₂ : ℝ} (hσ : 0 ≤ σ₂) (hS : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ₂)
    (hsource : t + τ₀ + σ₂ ≤ ϑ₂) (h₂ : ϑ₂ ≤ 1)
    (h₂' : (1 + 2 * Cfl) * ϑ₂ ≤ min (disc).choose (1 / 1024)) (h₅ : ϑ₅ ≤ (disc).choose)
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ X ∈ 𝒳, ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC)
    (heX : ∀ X ∈ 𝒳, ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU₃ : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht₃ : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hg' : cg ≤ K₀) (htcol : 0 ≤ ϑcol) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hvar : tΛ ≤ (variation).choose) (hvar' : 4 * (variation).choose_spec.choose ≤ K)
    (hK' : coeff * (KE + 1) ≤ K) (hKp : avgCoeff * (10 * (512 * K₀)) ≤ K)
    (hst : K * ϑ₅ ≤ radius) (hsurf : K * ϑ₅ ≤ (avgBounds).choose)
    (hsize' : K * ϑ₅ ≤ 1 / 1024)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Zc rows)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ u₁)) ∧
    (∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z)) ∧
    (∀ μ x, x ∉ siteNbhd hole (8 * C.L ^ mc * C.L ^ hₛ) → (∀ X ∈ 𝒳, χ X x = 0) →
      (inner₁) μ x = 0) ∧
    (∀ x ∈ (𝔖₁).Y, x ∈ near₉ → unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 68 * K * r') ∧
    (∀ X ∈ 𝒳, ∀ x ∈ (𝔖₁).Y, χ X x ≠ 0 →
      unitNorm Z.base.toConfig inner₁ ((𝔖₁).D.spacingAt x) x +
        (𝔖₁).unitHolder β Z.base.toConfig inner₁ x ≤ 68 * K *
          (fieldCost X x + (𝔖₁).unitHolder β Z.base.toConfig (aX X) x)) ∧
    (∀ i hi b, ¬ h𝒳.IsThirdExponentBond hL χ i hi b → (E₁) i b.1 b.2 = 0) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      ‖(E₁) i b.1 b.2‖ ≤ 68 * K *
        (if b ∈ C.bondsMeeting i hi near₉ then r' else ς * C.spacing i / C.spacing n + δn)) ∧
    (∀ x, (ref₁) x ∈ G.carrier) ∧
    (∀ x ∈ (𝔖₁).Y, (u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE) ∧
    (∀ b ∈ bondsIn K₂, (F₁).field b.1 b.2 ∈ G.lieC ∧
      (c₁) b.1 b.2 = ((expMul (C.spacing 0 : ℂ) (F₁).field 1).gauge (F₁).gauge) b.1 b.2) ∧
    (∀ x ∈ K₂, (F₁).gauge x ∈ G.complexified ∧
      unitNorm 1 (F₁).field (C.spacing hₛ) x + ‖((F₁).gauge x : Mat) - 1‖ ≤ 68 * K * r₀) ∧
    EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge v) (expMul (C.spacing 0 : ℂ) (F₁).field 1) := by
  have hCfl : 1 ≤ Cfl := (Real.one_le_exp_iff.2 (by positivity)).trans hC
  have hC₀ : 0 ≤ Cfl := by linarith only [hCfl]
  have hk₀ := hg.trans hg'
  have hscale := (le_mul_of_one_le_left (show 0 ≤ 10 * (512 * K₀) by positivity)
    (avgBounds).choose_spec.2.choose_spec.1).trans hKp
  have hK₀ : K₀ ≤ K := by linarith only [hscale, hk₀]
  have h₂₈ : 4 * C₂₈ ≤ K := by linarith only [hK₀, hcoeff, hcβ, hc₂₈, hC₀]
  have hcG : 4 * cg ≤ K := by linarith only [hg', hk₀, hscale]
  have hk₁ : 1 ≤ K := by linarith only [hK]
  have hρ := (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
  have hr : 0 ≤ r' := by positivity
  have hM₀ : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hsum : ς + r' + qE ≤ ϑ₅ := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hM₀ hς, hm₂, hH₀]
  have hdn : δn ≤ 1 / 2 := by
    have h₅ : 0 ≤ ϑ₅ := (show 0 ≤ (ς + r' + qE) by positivity).trans hsum
    linarith only [hsum, hς, mul_nonneg hς hρ, hsh₀, hω, hq, hsize',
      le_mul_of_one_le_left h₅ hk₁]
  have h₃ := hY₂.isConn.nonempty.mono hsub'
  have hsz := h₂in.sizes_le h₃ ht₀ he₃
  have hϑς : ϑbox ≤ ς := by linarith only [hsz, hτ₀, htΛ]
  obtain ⟨-, he', -, hkr, h7, hss⟩ := h₂in.third_surface_sizes h₃ ht₀ he₃ hτ₀ htΛ hϑ
    hC₀ hcβ hc₂₈ hω hδn hm₂ hsh₀ heps hκ hcoeff
    ((mul_le_mul_of_nonneg_left (by linarith only [hsum, hq]) hk₀).trans hsize)
  have hs : K * ϑ₅ ≤ 1 / 32 := by linarith only [hsize']
  have hβ := hβd.trans hd'
  have hε : ε ≤ 1 / 131072 := by linarith only [he', hkr]
  obtain ⟨hAd, hchart, hΨ⟩ := H₂out.third_boundary_inputs hY h1 hn hsub h₁₂ h₂₃ hcol hU hI
    hβ hε hδ hCfl hCl he hg hk₁ (hg'.trans hK₀) (by linarith only [h₂₈, hc₂₈])
    ht₀ hτ₀ hσ hS hsource h₂ h₂' hς hm₂ hH₀ hr hq hsmall (by linarith only [hs, hsize'])
    h₅ hboundary hm hk hg₀
  have hbox (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₁) : HasThirdBoxData h𝒳 hL 𝔫 A R s z X ϑbox δn hX := by
    rw [hzbox, hA]
    rw [hA] at hfirst
    exact hfirst.hasThirdBoxData (hXY.trans (hsub.trans hsub')) (hf X hX hXY)
  have hsm := H₂out.isSmallLinkArgument_of_sizes (g₁ := g₁) hY₂.subset_of_nonempty_inter hsub'
    h₁₂ hχ₂ h₂in hδ hC₀ hcβ hc₂₈ hcoeff hsize hς (by linarith only [hsum, hr, hq]) ht₀ hτ₀
    (by linarith only [hsz, hϑ, htΛ]) hσ hS hsource (h₂'.trans (min_le_right _ _)) hHs
  have link := H₂out.third_configuration_of_layer_data hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC
    hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd' ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω
    hδn hsh₀ heps hκ hcoeff hsize hstageB hdiff hKE hdist hdj hmax hδ' hqE hκχ hKK hKK'
    hsupp hone hK hς hm₂ hq hH₀ hsmall hlog hs' hsm ht hτ hcol hB hΨ hkX hH hm hboundary
    (fun z hz T ↦ (hAd z hz T).1) hchart (by
      subst A
      exact fun _ _ _ hb hy hl ho hn _ ↦ H₂out.secondConfig.thirdConfig_average_plain
        (unionSites_mono hsub) hWp hc₂ hloc ha₀ hz hp hdef hb hy hl ho hn)
    hmaps hc hmT hU ht' hmove hbox hbox' hloc ha₀ hz hp hdef hsupp₁ hWp hc₂ hh hk (by
      subst A
      intro i hi b hb hy hl X hX ht
      obtain ⟨y, hyb, hy'⟩ := ht
      have hXY := (hsupp X hX y hy').1
      obtain ⟨hv, hv', ha', hk'⟩ := hval X hX hXY
      rw [← ha', ← hk', ← hw]
      exact hv.thirdConfig_frame hu hv' (hZ X hX hXY) h𝔫 hν hν' hcd hB₆ (hx X hX hXY)
        hloc ha₀ hz hp hdef hsupp₁ hR (hsupp X hX) hb hy hl ⟨y, hyb, hy'⟩)
    hχ ha heX hc₃ hU₃ ht₃ hax hg₀ hGc hg hg' htcol hgcol hvar hvar' hK' hKp hst hsurf hsize' hres
  refine ⟨link.1, link.2, fun _ _ hn hχ ↦ thirdInner_eq_zero H₂out.frame.isHoleCutoff hn hχ,
    ?_, ?_, fun _ _ _ hn ↦ thirdExponent_eq_zero hn, ?_, ?_, ?_, ?_, ?_,
    H₂out.gauge_thirdInner_on_strip hY.subset_of_nonempty_inter hY₂.subset_of_nonempty_inter
      hsub hχ₂ hI hδ hC₀ hβ hε hsh hss⟩
  · intro x hx hw
    refine (H₂out.firstFrame.thirdInner_surface h₂in H₂out.collarFlow H₂out.frame.isHoleCutoff
      hbase hY.subset_of_nonempty_inter hsub hsub' hI hF hδ hC₀ hcβ hβ₀ hβd hd' ht₀ he₃ hτ₀ htΛ
      hϑ hc₂₈ hω hδn hsh₀ heps hκ hcoeff ?_ hsh hx hw).trans (mul_le_mul_of_nonneg_right hKK hr)
    exact (mul_le_mul_of_nonneg_left (by linarith only [hsum, hq]) hk₀).trans hsize
  · intro X hX x hx hn
    obtain ⟨hXY, y, hy, hxy⟩ := hsupp X hX x hn
    obtain ⟨φ, hφ', hχ'⟩ := hφ X hX x hx hn
    have hst' := hstageB X hX hXY
    refine (hst'.thirdInner_stage_holder hX hx hy hxy hφ' hχ' hβ₀.le hβ).trans
      (mul_le_mul_of_nonneg_right hχK (add_nonneg ?_ LocalisedSetting.unitHolder_nonneg))
    have hs' := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hy hxy (x := x) (by simp)
    exact (unitNorm_nonneg (ℓ.toDomainSeq.spacingAt_pos x).le).trans (hst'.field_le x hs'.1 hs'.2.1)
  · intro i hi b hb hy hE hzero
    let d := 512 * K₀ * (r')
    have hd : 0 ≤ d := by unfold d; positivity
    have hcost : avgCoeff * (10 * d) ≤ K * r' := by
      simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_right hKp hr
    have hten : 10 * d ≤ K * ϑ₅ :=
      ((le_mul_of_one_le_left (by positivity) (avgBounds).choose_spec.2.choose_spec.1).trans
        hcost).trans (mul_le_mul_of_nonneg_left (by linarith only [hsum, hς, hq]) (hk₀.trans hK₀))
    have hk' := mul_le_mul_of_nonneg_left (show ς + r' ≤ ϑ₅ by linarith only [hsum, hq])
      (hk₀.trans hK₀)
    refine H₂out.thirdExponent_box hY hY₂ hsub h₁₂ hcol hbox hbox' hdn
      hloc ha₀ hz hp hdef hsupp₁ hWp hc₂ hh hk hF.gauge_mem hGc hg htcol hgcol hI hD hχ₂ hδ hC₀
      hsh₀ (hβd.trans hd') hsh (by linarith only [he', hkr]) ?_ hd ?_ (by positivity) ?_
      (by linarith only [hten, hsize']) (hten.trans hsurf) hϑ hϑς hδn hω hK hcost
      (hk'.trans hs) ?_ hb hy hE hzero
    · unfold d
      linarith only [he']
    · exact mul_le_mul (by linarith only [hg', hk₀])
        (by linarith only [mul_nonneg hς hρ, hω, hδn]) hsh₀ (by positivity)
    · have hq₂ : q₂ ≤ K₀ * (r') := by
        rw [show q₂ = C₂₈ * (ς * (C.spacing hₛ / C.spacing n)) by ring]
        exact mul_le_mul (by linarith only [hcoeff, hcβ, hC₀, hc₂₈])
          (by linarith only [hsh₀, hω, hδn]) (by positivity) hk₀
      have hsh' : (1 + Cfl) * sh ≤ K₀ * (r') :=
        mul_le_mul (by linarith only [hcoeff, hcβ, hc₂₈])
          (by linarith only [mul_nonneg hς hρ, hω, hδn]) hsh₀ hk₀
      unfold d
      linarith only [hq₂, hsh', mul_nonneg hk₀ hr]
    · refine le_trans ?_ hlog
      linarith only [hk', mul_nonneg (hk₀.trans hK₀) (add_nonneg hς hr)]
  · intro x
    rw [thirdReference]
    split
    exacts [hF.gauge_mem _, H₂out.source.reference_mem _]
  · have hle := (le_mul_of_one_le_left (show 0 ≤ KE + 1 by positivity)
      (bounds).choose_spec.2.choose_spec.1).trans hK'
    exact H₂out.third_error_at («a₂» := a₂) hY hY₂.subset_of_nonempty_inter hsub hsub' h₁₂ h₂₃
      hcol hc₂ hc₃ hU₃ ht₃ hax hF hh hk hg₀ hGc hδ hCfl hCl he htΛ hvar
      (by linarith only [hsz, hτ₀, hϑ]) hI hstageB (fun X hx y hy _ ↦ heX X hx y hy) hsupp
      hdist hqE hk₁ h₂₈ hcG hvar' hKE (by linarith only [hle])
      (h7.trans (mul_le_mul_of_nonneg_right hK₀ (by positivity))) hϑ hϑς hδn hmax hm₂ hr hq hH₀
      hsmall hs (fun z hz ↦ hm z ((𝔖₁).Y_subset_plusSites hz))
  · intro b hb
    rw [← hD]
    exact hI.field_mem_and_third_eq h𝒳 hY.subset_of_nonempty_inter a₂ θ v 𝔫.cubeTest.hG
      (by linarith only [hε]) hb
  · intro x hx
    refine ⟨(hI.nearGauge_mem_and_bound h𝒳 hY.subset_of_nonempty_inter hGc
      (by linarith only [hε]) hx).1, ?_⟩
    have h₀ := hI.field_gauge_le h𝒳 hY.subset_of_nonempty_inter a₂ θ v hGc
      (by omega) hβ hε (ς := ς) (ω := ωh) (δ := δn) (K := κ)
      (by rw [mul_div_assoc]; exact heps) hx
    rw [mul_div_assoc] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith only [hKK, hκ, hk₀]) (by positivity))

end CoreLean.WilsonLoop.Label.AreSmallOld

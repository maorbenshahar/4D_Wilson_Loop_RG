module

public import CoreLean.WilsonLoop.Core.ThirdConfigDataCentres

/-!
# Pointwise covariance at the third link

## Main definitions

* `thirdTransformAt` uses the second transformation at the site itself off the
  surface and the stage supports.

## Main statements

* `thirdTransformAt_row` transports the comparisons on the exceptional rows.
* `third_boundary_at` gives the identity on every boundary row.
* `IsSecondOutput.third_error_at` bounds the error at every refinement centre.
* `IsSecondOutput.third_configuration_at` applies the link to the local data.

## Implementation notes

The move in this library preserves the transports of its base. Its covariance
acts by the full site gauge. The stage transformation still uses the old
centre in the factorisation of `lem:stage-frame`.

## References

Core `prop:third-configuration`, `eq:third-objects`, `lem:gauged-covariance`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (C.pi n ℓ.ord_le).Idx} {F : ThirdSurfaceFields N C}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "old" => chainOldSeq h𝒳 hL
local notation "leftEnd" => CubeGrid.centre (C.cells i hi) (Prod.snd b)
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- Transformation for the site covariance of `lem:gauged-covariance`.
Only the last case differs from the prescription after `eq:third-objects`. -/
def thirdTransformAt (ℓ : Label C n) (P : ROperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (eMc : ℕ) (κ₁ v : Site C.size → GLN)
    (χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ)
    (kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN) (k₂ : Site C.size → GLN)
    (y : Site C.size) : GLN :=
  if y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n) then
    κ₁ y * v y
  else if hX : ∃ X ∈ 𝒳, χ X y ≠ 0 then kX hX.choose y
  else k₂ y

section Rows

local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "u₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂

/-- Agreement on the old determining set in `prop:third-configuration`. -/
theorem thirdTransformAt_eq {κ v : Site C.size → GLN} {j : ℕ} {y : Site C.size}
    (hy : y ∈ detB (old).toDomSeq) :
    thirdTransformAt ℓ P 𝒳 j κ v χ kX k₂ y = h𝒳.thirdTransform hL j κ v χ kX k₂ y := by
  rw [thirdTransformAt, thirdTransform, (mem_detB_iff_bc_eq _ _).1 hy]

/-- On the rows of `prop:third-configuration` (ii) with a possible logarithmic
correction the two gauges give exactly the same transformed datum. -/
theorem thirdTransformAt_row (hb : h𝒳.IsThirdExponentBond hL χ i hi b)
    (V : ComplexData N C.toScales) :
    V.transform (fun x ↦ ((u₁) x)⁻¹) i b.1 b.2 =
      V.transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 := by
  obtain ⟨hl, hr⟩ := (old).bc_centre_of_mem_layerBonds hb.mem_old_layer
  rw [ComplexData.transform, ComplexData.transform, dite_eq_left hi, dite_eq_left hi,
    thirdTransformAt_eq ((mem_detB_iff_bc_eq _ _).2 hl),
    thirdTransformAt_eq ((mem_detB_iff_bc_eq _ _).2 hr)]

/-- The source exponent of `prop:third-configuration` (ii) is invariant under
the change of convention, including on the rows where it vanishes. -/
theorem thirdExponent_transformAt (V : ComplexData N C.toScales) (W : Config N C.size) :
    h𝒳.thirdExponent hL χ u₁ V W = h𝒳.thirdExponent hL χ h₁ V W := by
  funext j μ y
  unfold thirdExponent
  split
  · rename_i he
    obtain ⟨hj, hb⟩ := he
    exact bondRows_congr (thirdTransformAt_row hb V) rfl
  rfl

/-- The site gauge throughout the two cells of every boundary bond
(`prop:third-configuration`, “Boundary bonds”). -/
theorem thirdTransformAt_boundary (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    (u₁) x = k₂ x := by
  obtain ⟨hf, hs, -⟩ := third_boundary_cells hY hc hb hy hx
  have hz : ¬ ∃ X ∈ 𝒳, χ X x ≠ 0 := by
    rintro ⟨X, hX, h⟩
    exact hs X hX (hχ X hX _ h)
  rw [thirdTransformAt, ite_eq_right hf, dite_eq_right hz]

/-- Agreement on every non-boundary row of `lem:third-sequence`.
Off the old layers use the stage plateau or the six-unit surface strip. -/
theorem thirdTransformAt_nonboundary (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc z) → χ X y = 1)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbdy : b ∉ (𝔖₁).boundaryBonds n D₁ i hi) (V : ComplexData N C.toScales) :
    V.transform (fun x ↦ ((u₁) x)⁻¹) i b.1 b.2 =
      V.transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 := by
  have h (y) (hc : bc (old).toDomSeq y = y) : (u₁) y = (h₁) y :=
    thirdTransformAt_eq ((mem_detB_iff_bc_eq _ _).2 hc)
  -- At the two ends, either the row is old or the last branch is unused.
  rw [ComplexData.transform, ComplexData.transform, dite_eq_left hi, dite_eq_left hi]
  by_cases ho : b ∈ (old).layerBonds i hi
  · obtain ⟨hl, hr⟩ := (old).bc_centre_of_mem_layerBonds ho
    rw [h _ hl, h _ hr]
  have ha (y) (hyb : y ∈ C.bondCells hi b) : (u₁) y = (h₁) y := by
    by_cases hl : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · have hex : ∃ X ∈ 𝒳, b ∈ C.bondsMeeting i hi (ℓ.stageDomain P.toOperationParams X i) :=
        by_contra fun he ↦ ho (h𝒳.mem_layerBonds_chainOldSeq_of_label hL hl fun X hX hx ↦
          he ⟨X, hX, hx⟩)
      obtain ⟨X, hX, hm⟩ := hex
      have hin : i < n := by
        by_contra hh
        simp [stageDomain_eq_empty_of_le (le_of_not_gt hh)] at hm
      have hs : b ∈ ℓ.stageFineBonds P.toOperationParams X i hin := by
        obtain ⟨-, hleft, hright⟩ := (DomainSeq.mem_layerBonds _).1 hl
        exact mem_stageFineBonds.2 ⟨hm, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim hleft hright⟩
      obtain ⟨z, hz, hd⟩ := stage_plateau hl hin hs (C.centre_mem_bondCells_left hi b)
      have hx := stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz (hd.trans (by omega))
        (x := leftEnd) (by simp)
      have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hx.2.2
        (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
      have he : ∃ X ∈ 𝒳, χ X y ≠ 0 :=
        ⟨X, hX, (hone X hX hXY y (stage_plateau hl hin hs hyb)).trans_ne one_ne_zero⟩
      rw [thirdTransformAt, thirdTransform, dite_eq_left he, dite_eq_left he]
    have hs := (mem_inter.1 (mem_inter.1
      ((third_other_cells hY h1 hn hb hy hbdy hl).2 hyb)).2).1
    have he : y ∈ near₉ := siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 9))) hs
    rw [thirdTransformAt, thirdTransform, ite_eq_left he, ite_eq_left he]
  rw [ha _ (C.centre_mem_bondCells_left hi b), ha _ (C.centre_mem_bondCells_right hi b)]

/-- The pointwise version of `thirdError_centres` in `prop:third-configuration`
(iii). The old estimate suffices on both supports. Off them it is the
factorisation at the site itself which must be estimated. -/
theorem thirdErrorAt_centres {x : Site C.size} {u : Site C.size → GLN} {p η : ℝ}
    (hu : u x ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hp : p ≤ 1 / 2) (hle : 4 * p ≤ η)
    (hold : (h₁ * u⁻¹) x ∈ G.complexified ∧ ‖((h₁ * u⁻¹) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hsite : x ∉ near₉ → ∃ w g : GLN, k₂ x = w * u x * g⁻¹ ∧
      w ∈ G.complexified ∧ g ∈ G.complexified ∧
      ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p ∧ ‖(g : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p) :
    (u₁ * u⁻¹) x ∈ G.complexified ∧ ‖((u₁ * u⁻¹) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η := by
  simp only [Pi.mul_apply, Pi.inv_apply, thirdTransformAt, thirdTransform] at hold ⊢
  split_ifs at hold ⊢ with hn hs
  · exact hold
  · exact hold
  obtain ⟨w, g, he, hw, hg, hw', hg'⟩ := hsite hn
  obtain ⟨hm, hb⟩ := thirdError_base hu hGc he hw hg hw' hg' hp
  exact ⟨hm, hb.trans hle⟩

variable {c₂ W₂ : Config N C.size} {V : ComplexData N C.toScales}
local notation "outer" H:arg => AdF1 (fun x ↦ (k₂ x)⁻¹) H

/-- The boundary identity in `prop:third-configuration` for the move
preserving the transports of its base. No flow compatibility is needed. -/
theorem third_boundary_at [NeZero N] {H : Form1 N C.size}
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hV : V i b.1 b.2 = (C.complexAverages (ℓ.toDomainSeq.gaugedMove H c₂)) i b.1 b.2)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂))
    (hchart : ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (outer H) W₂ x)
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ M, ‖Ad (k₂ z) M‖ ≤ 2 * ‖M‖) :
    V.transform (fun x ↦ ((u₁) x)⁻¹) i b.1 b.2 =
      C.complexAverages (ℓ.toDomainSeq.gaugedMove (outer H) W₂) i b.1 b.2 := by
  apply (third_boundary_iff_of_transform u₁ hc hb hy hV hW hchart hAd).2
  have he := fun {x} (hx : x ∈ C.bondCells hi b) ↦
    thirdTransformAt_boundary (F := F) (kX := kX) (k₂ := k₂) hY hc hχ hb hy hx
  rw [he (C.centre_mem_bondCells_left hi b), he (C.centre_mem_bondCells_right hi b),
    inv_mul_cancel, inv_mul_cancel, one_mul, mul_one]

end Rows

variable [NeZero N] [CompactSpace G.carrier]
  {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

variable {x : Site C.size}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "centre" y:arg => bc (DomainSeq.toDomSeq old) y
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "src" x:arg => LocalisedSetting.weightedUnitNorm 𝔖₂ (FlowNumbers.rate ν)
  V₂ 𝒜 x + LocalisedSetting.dataNorm 𝔖₂ (FlowNumbers.rate ν) E x
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

variable {tΛ K qE ϑ₅ Hmax m₂ r' KE ϑbox δn δmax : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

section Error

variable {a₂ : Form1 N C.size}
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v

local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "u₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂

/-- The third bound of `eq:flow` at a site in the third domain off the
surface. The flow bound applies to the quotient by the gauge of the base.
The latter is trivial at old centres and has size `τ₀` elsewhere by
`def:chain-base` (iii). -/
theorem IsSecondOutput.flow_at_site (H : output₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (hc : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hx : x ∈ (𝔖₁).Y) (hf : x ∉ near₉)
    (hm : ∀ z ∈ (𝔖₁).Y, bc (𝔖₂).D'.toDomSeq z = centre x → src z ≤ m₂) :
    k₂ x = h (centre x) * (g₂ x)⁻¹ ∧ g₂ x ∈ G.complexified ∧
      ‖((g₂ x * (g₀ x)⁻¹ : GLN) : Mat) - 1‖ ≤ cg * m₂ := by
  have hxD : x ∈ D₁ := (mem_sdiff.1 hx).1
  have hΩ := mem_secondSetting_iff_old (h𝒳 := h𝒳) (hL := hL) h₁₂ hxD hf
  have hb := DomainSeq.bc_eq_of_mem_Ω_iff hΩ
  have hs := DomainSeq.sc_eq_of_mem_Ω_iff hΩ
  have hy : x ∈ (𝔖₂).Y := mem_sdiff.2
    ⟨h₁₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hxD), (mem_sdiff.1 hx).2⟩
  have he := (H.flow_at_old_centre h₁₂ hc hk hx hb hs hm).1
  rw [hk, ← hb, bc_bc] at he
  refine ⟨by rw [hk, mul_right_cancel he, hb], H.collarFlow.gauge_mem x hy, ?_⟩
  have hn (y) : (𝔖₂).D'.toDomSeq.sc y ≤ n :=
    DomainSeq.sc_le_of_notMem (by rw [show (𝔖₂).D'.Ω (n + 1) = ∅ from outerSetting_Ω_succ _]
                                  exact notMem_empty _)
  have hmem (y) := DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₁) (hn y)
  have hflow := H.collarFlow.norm_gauge_sub_one_le x hy m₂ fun z hz hzx ↦
    hm z (mem_sdiff.2 ⟨(hmem z).1 (hzx.symm ▸ (hmem x).2 hxD), (mem_sdiff.1 hz).2⟩) (hzx.trans hb)
  have hsc : (𝔖₂).D'.toDomSeq.sc (centre x) = (old).toDomSeq.sc (centre x) := by
    rw [sc_bc, ← hb, sc_bc, hs]
  change (𝔖₂).D'.toDomSeq.sc (centre x) = (𝔖₂).D.toDomSeq.sc (centre x) at hsc
  rw [hb, DomainSeq.spacingAt, hsc, ← DomainSeq.spacingAt,
    div_self ((𝔖₂).D.spacingAt_pos _).ne', mul_one] at hflow
  exact hflow

/-- Part (iii) of `prop:third-configuration` for the site gauge, at every
centre of the refinement in its domain. The bound on the gauge of the base
is that of `def:chain-base` (iii), absorbed in `ς`. -/
theorem IsSecondOutput.third_error_at (H : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (hsub' : Y₂ ⊆ Y₃)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hGc : G.carrier ≤ G.complexified)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (htΛ : 0 ≤ tΛ) (hρ : tΛ ≤ (variation).choose) (htς : tΛ ≤ ς)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hstage : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hmem : ∀ X ∈ 𝒳, ∀ y ∈ detB ℓ.toDomainSeq.toDomSeq, χ X y ≠ 0 → eX X y ∈ G.complexified)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hD : ∀ X ∈ 𝒳, ∀ y, 0 ≤ DX X y)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hK : 1 ≤ K) (h₂₈ : 4 * C₂₈ ≤ K) (hg : 4 * cg ≤ K)
    (hvar : 4 * (variation).choose_spec.choose ≤ K)
    (hKE : 0 ≤ KE) (heK : KE ≤ K) (heps : 7 * ε ≤ K * (ς + m₂ + r'))
    (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς) (hn : 0 ≤ δn) (hmax : 0 ≤ δmax)
    (hm₂ : 0 ≤ m₂) (hr : 0 ≤ r') (hq₀ : 0 ≤ qE) (hH : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅) (hs : K * ϑ₅ ≤ 1 / 32)
    (hm : ∀ z ∈ (𝔖₁).Y, 𝔪₂ z ≤ m₂)
    (x : Site C.size) (hx : x ∈ (𝔖₁).Y) :
    (u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖((u₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE := by
  have hold := H.third_error (a₂ := a₂) hY hY₂ hsub hsub' h₁₂ h₂₃ hc hc₂ hc₃ hU ht hax hF hh hk hGc
    hδ hC hCl he htΛ hρ htς hI hstage hmem hsupp hD hqE hK h₂₈ hg hvar hKE heK heps hϑ hς
    hn hmax hm₂ hr hq₀ hH hsmall hs hm x hx
  let y := bc (𝔖₁).D'.toDomSeq x
  have hy : y ∈ (𝔖₁).Y := (𝔖₁).D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx
  have hyD : y ∈ D₁ := (mem_sdiff.1 hy).1
  have hu : (ref₁) y ∈ G.carrier := by
    rw [thirdReference]
    split
    exacts [hF.gauge_mem _, H.source.reference_mem _]
  have hK₀ : 0 ≤ K := by linarith
  have hς₀ := hϑ.trans hς
  let p := K * (ς + m₂ + r')
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 / 32 := by
    have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
    exact (mul_le_mul_of_nonneg_left
      (show ς + m₂ + r' ≤ ϑ₅ by linarith [mul_le_mul_of_nonneg_right hM hς₀]) hK₀).trans hs
  refine thirdErrorAt_centres (F := F₁) (p := 3 * p) hu hGc (by linarith)
    (by unfold p at *; linarith) hold ?_
  intro hf
  obtain ⟨hky, hgy, hθ⟩ := H.flow_at_site h₁₂ hc₂ hk hy hf (m₂ := m₂) fun z hz _ ↦
    (H.sources_le_secondBound h₂₃ hδ hC hCl he (mem_sdiff.2
      ⟨unionSites_mono hsub (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩)).trans (hm z hz)
  have key {c d : ℝ} (hc : 4 * c ≤ K) (hd : 0 ≤ d) (hle : d ≤ ς + m₂ + r') : c * d ≤ p := by
    unfold p
    exact mul_le_mul (by linarith) hle hd hK₀
  obtain ⟨w, hw, hnw, hwy⟩ := H.frame_at_old_centre hsub hh hF.gauge_mem hGc hyD
    (key h₂₈ hς₀ (by linarith)) fun h ↦
      (box_gauge_old_centre hY₂ hsub hsub' hF hc₃ hU ht hax htΛ hρ hyD h).trans
        (key hvar htΛ (by linarith))
  refine ⟨w, g₂ y, by rw [hky, hwy], hw, hgy, by linarith, ?_⟩
  have h₀ : ς ≤ p := (le_mul_of_one_le_left hς₀ hK).trans
    (mul_le_mul_of_nonneg_left (by linarith) hK₀)
  have hb := norm_mul_mul_sub_one_le (hθ.trans (key hg hm₂ (by linarith)))
    ((hg₀ y hy).trans h₀) (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
  rw [mul_one, ← Units.val_mul, inv_mul_cancel_right] at hb
  exact hb.trans (by nlinarith)

end Error

variable {M : LinkMaps N C.toScales G} {h₀₃ g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Z₁ : MinimiserCentre G C.toScales} {K₀ κ e₃ ωh κχ sh : ℝ}

local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "h₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "ref₁" => thirdReference h𝒳 hL h₀₃ v
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "V" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX h₁ V B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅

/-- `eq:third-configuration` for the site gauge. All rows of the refinement
are included. The boundary inputs are the outer datum and its chart.
The comparisons on the exceptional rows are those for `thirdTransform`. -/
theorem IsSecondOutput.third_configuration_at (H₂out : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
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
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hχ₀ : ∀ X ∈ 𝒳, ∀ y, |χ X y| ≤ 1)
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
    (hK : 1 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hs : K * ϑ₅ ≤ 1 / 32) (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁))
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hΨ : ∀ b ∈ bondsIn K₂,
      movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) b.1 b.2 ∈ G.lieC)
    (ha : ∀ X ∈ 𝒳, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      χ X b.2 ≠ 0 → aX X b.1 b.2 ∈ G.lieC)
    (hk : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ K * (ς + r' + qE),
        IsThirdRowComparison G t
          ((V).transform (fun x ↦ ((thirdTransform h𝒳 hL mc (F₁).gauge v χ kX k₂) x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2))
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ A, ‖Ad (k₂ z) A‖ ≤ 2 * ‖A‖)
    (hbdy : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      (V) i b.1 b.2 = C.complexAverages (ℓ.toDomainSeq.gaugedMove A.form₁ c₂) i b.1 b.2 ∧
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt H W₂ x)
    (hstage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (V) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hplain : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (V) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Z₁)
    (herr : ∀ z ∈ (𝔖₁).Y, (h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) ∈ G.complexified ∧
      ‖((h₁ * (ref₁)⁻¹) (bc (𝔖₁).D'.toDomSeq z) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r') + qE)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Z₁ V)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ h₁)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z) := by
  refine H₂out.third_configuration_of_transform h₁
    hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh h₂in hsub' hF hbase hβ₀ hβd hd'
    ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff hsize hstageB hχ₀ hdiff hKE
    hdist hdj hmax hδ' hqE hκχ hKK hKK' hsupp hone hK hς hm₂ hq hH₀ hsmall hs hlog hs' hsm
    ht hτ
    hcol hB hΨ ha hk hH hm hboundary hcomp ?_ ?_ hstage hplain hmaps hc herr hres
  · intro i hi b hb hy
    obtain ⟨hV, hchart⟩ := hbdy i hi b hb hy
    refine third_boundary_at (F := F₁) (χ := χ) (kX := kX) hY hcol ?_ hb hy hV
      (H₂out.secondConfig.eq_gauge.mono fun _ hx ↦
        mem_sdiff.2 ⟨unionSites_mono hsub (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩) hchart hAd
    intro X hX y hy
    obtain ⟨-, z, hz, hd⟩ := hsupp X hX y hy
    exact (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz hd (x := y) (by simp)).1
  exact fun _ _ _ hb hy hbdy ↦
    thirdTransformAt_nonboundary (F := F₁) hY h1 hn hone hb hy hbdy V

end Label.AreSmallOld

end CoreLean.WilsonLoop

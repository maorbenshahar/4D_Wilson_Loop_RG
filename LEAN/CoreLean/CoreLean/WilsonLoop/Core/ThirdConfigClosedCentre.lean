module

public import CoreLean.WilsonLoop.Core.PlainChain
public import CoreLean.WilsonLoop.Core.WilsonTailBox
public import CoreLean.WilsonLoop.Core.ThirdConfigClosed
public import CoreLean.WilsonLoop.Core.ThirdConfigDataRestriction

/-!
# The third link at vanishing source

## Main statements

* `third_centre_move` estimates the average of the two moves over the real reference field.
* `third_centre_row` computes the rows at the real argument.
* `third_link_centre_of_comparisons` puts these together for the actual real centre.

## Implementation notes

The reference field is regular for the given label. The localised sequence
enters the estimate only through containment of the averaging cells. At a
boundary bond the two moves reduce to the second field.

## References

Core `prop:third-configuration`, “The link”, `prop:relative-average-order` (vi).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {F : ThirdSurfaceFields N C}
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
local notation "h₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂

variable {Z : ℓ.ChainCentre G} {α a t η : ℝ} {A I : Form1 N C.size} {W₂ : Config N C.size}

local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "V₀" => Data.averages hr₁ (ChainCentre.base Z)
local notation "moves" => DomainSeq.exists_complexAverage_eq_of_two_moves hr₁ hG₁
  (Scales.L (CubeSystem.toScales C))
local notation "inside" => expMul (C.spacing 0 : ℂ) I W₂

/-- The input `hmove` of `third_link_centre` from the sizes of the second
field over the reference field and the inner move of `eq:third-objects`.
The two bounds are used only on bonds in the third domain. -/
theorem third_centre_move (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hU : IsReferenceField 𝔖₁ hG₁ α U₁)
    (hα : 0 ≤ α) (hα' : α ≤ (moves).choose)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : a + t ≤ (moves).choose)
    (hη : (moves).choose_spec.2.choose * (a + t) ≤ η)
    (hW : EqOnBondsIn (𝔖₁).Y W₂ (expMul (C.spacing 0 : ℂ) A Z.base.toConfig))
    (hA : ∀ b ∈ bondsIn (𝔖₁).Y, A b.1 b.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt b.2 * ‖A b.1 b.2‖ ≤ a)
    (hI : ∀ b ∈ bondsIn (𝔖₁).Y, I b.1 b.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt b.2 * ‖I b.1 b.2‖ ≤ t)
    (i : ℕ) (hi : i ≤ C.k) :
    G.IsMoveOn ((𝔖₁).D'.layerBonds i hi ∩ C.bondsWithin i hi (𝔖₁).Y)
      ((V₀).toComplex i) η (C.complexAverages inside i) := by
  intro b hb
  obtain ⟨hl, hy⟩ := mem_inter.1 hb
  have hcell := third_cells hc hl hy
  have hb' := Scales.bondsMeeting_mono ((𝔖₁).Ω_subset i)
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hl).1)
  obtain ⟨-, B, hB, hn, he⟩ := (moves).choose_spec.2.choose_spec.2 (S := C.toScales)
    rfl C.two_le_mT ℓ.toDomainSeq C.two_mul_L_le_mul_pow_eM hα hα' hU.mem_regularFields
    ha ht hs hA hI (hW.expMul (C.spacing 0 : ℂ) I) hi hb' (hcell.trans (𝔖₁).Y_subset_X) hcell
  refine ⟨B, hB, hn.trans hη, ?_⟩
  rw [Scales.complexAverages_of_le _ hi, Data.toComplex_apply, Data.averages_apply_of_le _ _ hi]
  exact he


variable {c₁ c₂ : Config N C.size} {d₂ : Form1 N C.size}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F K₂ d₂ χ aX
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "block" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F)
  (ThirdSurfaceFields.v F) χ kX k₂
local notation "V₁" => Data.averages hr₁ (ChainCentre.field₁ Z)
local notation "avg" W:arg => Scales.complexAverages (CubeSystem.toScales C) W
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] [CompactSpace G.carrier] in
/-- At zero source a boundary row is unchanged. Both averaging cells
miss the supports of the inner move (`prop:third-configuration`). -/
theorem third_centre_boundary (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hχ : ∀ X ∈ 𝒳, ∀ z, χ X z ≠ 0 → z ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂)) :
    (avg c₂).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 = (avg W₁) i b.1 b.2 := by
  have he := fun {x} (hx : x ∈ C.bondCells hi b) ↦
    thirdTransformAt_boundary (F := F) (kX := kX) (k₂ := k₂) hY hc hχ hb hy hx
  have hsub := third_cells hc (mem_sdiff.1 (mem_inter.1 hb).1).1 hy
  have hz : EqOnBondsIn (C.bondCells hi b) W₁ W₂ := by
    intro c h
    have hx := (mem_bondsIn.1 h).1
    obtain ⟨hf, hs, -⟩ := third_boundary_cells hY hc hb hy hx
    have hcut (X) (hX : X ∈ 𝒳) : χ X c.2 = 0 :=
      by_contra fun hn ↦ hs X hX (hχ X hX _ hn)
    rw [expMul, thirdInner_eq_zero hθ (fun hh ↦ hf (siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9))) hh)) hcut,
      smul_zero, expU_zero, one_mul]
  rw [ComplexData.transform, dite_eq_left hi, inv_inv, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr (hW.mono hsub), Scales.complexAverage_gauge, Config.gauge,
    Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr hz,
    he (C.centre_mem_bondCells_left hi b), he (C.centre_mem_bondCells_right hi b)]
  exact (show ∀ a b c : Matˣ, a⁻¹ * (a * c * b⁻¹) * b = c by intros; group) _ _ _

/-- The input `hrow` to `third_link_centre` at vanishing source. The only
nonzero logarithms come from the comparisons of part (ii). Here `c₁` is
the third configuration at the real pair, identified by `thirdConfig_centre`. -/
theorem third_centre_row (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y) (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hW : EqOnBondsIn (𝔖₁).Y c₂ (W₂.gauge k₂))
    (hu : EqOnBondsIn K₂ c₁ ((expMul (C.spacing 0 : ℂ) F.field 1).gauge F.gauge))
    (hw : EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge F.v) (expMul (C.spacing 0 : ℂ) F.field 1))
    (hχ : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hη : 0 ≤ η) (hs : η ≤ 1) (hlog : η ≤ (exists_bondRows_mem_lieC G).choose)
    (he : c₁ = Z.field₁.toConfig) (hav : (𝔖₁).D'.AveragesAgree hr₁ (𝔖₁).Y Z.field₁)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (hbdy : b ∈ (𝔖₁).boundaryBonds n D₁ i hi → (avg c₁) i b.1 b.2 = (avg c₂) i b.1 b.2)
    (hcomp : h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t, 68 * t ≤ η ∧
      IsThirdRowComparison G t ((avg c₁).transform (fun x ↦ ((block) x)⁻¹) i b.1 b.2)
        ((avg W₁) i b.1 b.2))
    (hstage : b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (avg c₁) i b.1 b.2 = (avg cX) i b.1 b.2 ∧ EqOnBondsIn (C.bondCells hi b) cX
        ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hplain : b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (avg c₁) i b.1 b.2 = (avg c₂) i b.1 b.2) :
    ∃ E : Mat, ‖E‖ ≤ η ∧ (V₁).toComplex.transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 =
      expU (Complex.I • E) * (avg W₁) i b.1 b.2 := by
  have hcongr (c : Config N C.size)
      (h : (avg c₁) i b.1 b.2 = (avg c) i b.1 b.2) :
      (V₁).toComplex.transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 =
        (avg c).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2 := by
    rw [ComplexData.transform, ComplexData.transform, dite_eq_left hi, dite_eq_left hi,
      ← h, he, Scales.complexAverages_toConfig_apply (hav i hi b hb hy)]
  by_cases hd : b ∈ (𝔖₁).boundaryBonds n D₁ i hi
  · refine ⟨0, by simpa using hη, ?_⟩
    rw [smul_zero, expU_zero, one_mul, hcongr c₂ (hbdy hd)]
    refine third_centre_boundary hY hc hθ ?_ hd hy hW
    intro X hX y hy
    obtain ⟨z, hz, h⟩ := hχ X hX y hy
    exact (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz h (x := y) (by simp)).1
  rw [hcongr c₁ rfl, thirdTransformAt_nonboundary hY h1 hn hone hb hy hd]
  by_cases hex : h𝒳.IsThirdExponentBond hL χ i hi b
  · obtain ⟨t, ht, H⟩ := hcomp hex
    obtain ⟨-, hn, h⟩ := IsThirdRowComparison.exponent (h := block) (V := avg c₁) (W := W₁)
      hex H (by linarith) (by linarith)
    exact ⟨_, hn.trans ht, h.symm⟩
  refine ⟨0, by simpa using hη, ?_⟩
  rw [smul_zero, expU_zero, one_mul]
  by_cases hl : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · exact third_rest hY h1 hn hc hθ hW hu hw hχ hone hb hy hd hex (hstage hl) (hplain hl)
  exact third_other_row hY h1 hn hb hy hd hl hu hw


variable {ν : FlowNumbers} {Kd : BackgroundFieldNumbers} {ε ϑf B₃ : ℝ}
  {h₀₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "Zr" => MinimiserCentre.mk V₁
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * ε) (BackgroundFieldNumbers.B₆ Kd)
local notation "ref" => thirdReference h𝒳 hL h₀₃ (ThirdSurfaceFields.v F)
local notation "real₁" => GField.toConfig (ChainCentre.field₁ Z)
local notation "real₂" => GField.toConfig (ChainCentre.field₂ Z)

omit [NeZero N] in
/-- The boundary datum at the real pair, computed from the layer data of
the original centre (`def:chain-pair` (v), `prop:third-configuration`).
The outer source is zero in `ChainCentre.arguments`. -/
theorem third_centre_outer (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hav : (𝔖₁).D'.AveragesAgree hr₁ (𝔖₁).Y Z.field₁)
    {W : Finset (Site C.size)} (hW₁ : (𝔖₁).Y ⊆ W)
    (hav₂ : (loc).AveragesAgree hr₁ W Z.field₂)
    (hdata : (V₁).EqOnLayers loc W (Z₁).data)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y) :
    (avg real₁) i b.1 b.2 = (avg real₂) i b.1 b.2 := by
  obtain ⟨hl, hn⟩ := mem_sdiff.1 (mem_inter.1 hb).1
  have hloc : b ∈ (loc).layerBonds i hi := by
    refine (DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ mem_thirdSetting_iff_labelSeqOn
      (third_boundary_cells hY hc hb hy (x := x) ?_).1 j).1 hl
    rcases hx with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  have hy' : b ∈ C.bondsWithin i hi W := Scales.bondsWithin_mono hW₁ hy
  obtain ⟨hl', hr'⟩ := Scales.mem_bondsWithin.1 hy'
  rw [Scales.complexAverages_toConfig_apply (hav i hi b hl hy),
    Scales.complexAverages_toConfig_apply (hav₂ i hi b hloc hy'), Data.toComplex_apply,
    Data.toComplex_apply, hdata.layer i hi b hloc hl' hr', thirdLink, DomainSeq.realLinkData]
  exact congrArg Subtype.val (Data.piecewise_apply_of_notMem hi hn)

local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

variable {Cfl cg τ s : ℝ} {Cβ : ℝ → ℝ} {Z₂ : MinimiserCentre G C.toScales}
  {J : FlowArgument N C.toScales} {y₂ : Form1 N C.size}
  {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "pre" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config (FlowArgument.toFlowBase J))
local notation "cost" => (1 + Cfl * s) * τ + Cfl * s

omit [CompactSpace G.carrier] in
/-- The second field over the reference field, measured in the units of
the label on the whole third domain. The source bound here is that of
the second flow, as in `prop:third-configuration` (c). -/
theorem third_prelink_move (hsub : Y₁ ⊆ Y₂)
    (hf : (𝔖₂).IsCollarFlow hG₁ ν Cfl cg Cβ U₂ Z₂ α τ J y₂ g₂)
    (hs : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig J.move x +
      (𝔖₂).dataNorm ν.rate J.exponent x ≤ s) :
    ∃ A, EqOnBondsIn (𝔖₁).Y pre (expMul (C.spacing 0 : ℂ) A Z.base.toConfig) ∧
      ∀ b ∈ bondsIn (𝔖₁).Y, A b.1 b.2 ∈ G.lieC ∧
        ℓ.toDomainSeq.spacingAt b.2 * ‖A b.1 b.2‖ ≤ cost := by
  obtain ⟨A, hm, he, hn, -⟩ := hf.exists_form
  have hy : (𝔖₁).Y ⊆ (𝔖₂).Y := fun _ hx ↦
    mem_sdiff.2 ⟨unionSites_mono hsub (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩
  have hx := hy.trans (𝔖₂).Y_subset_X
  refine ⟨A, fun b hb ↦ ?_, fun b hb ↦ ⟨hm b (bondsIn_mono hx hb), ?_⟩⟩
  · have hu := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1
    exact (he b (bondsIn_mono hx hb)).trans
      (hu.expMul (C.spacing 0 : ℂ) A b (bondsIn_mono hx hb))
  have hle : ℓ.toDomainSeq.spacingAt b.2 ≤ (𝔖₂).D.spacingAt b.2 :=
    DomainSeq.spacingAt_le_of_Ω_subset (D := old) (D' := ℓ.toDomainSeq)
      (fun i ↦ h𝒳.Ω_subset_chainOldΩ i) _
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
    ((mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos _).le b.1).trans
      (hn s hs _ (hy (mem_bondsIn.1 hb).1)).1)

/-- The link centre in `prop:third-configuration` from the comparisons
at the real pair. The only inputs on individual rows are the local data
of the unchanged and prescribed layers and the exceptional comparisons.
The size `η` bounds the three errors of the centre calculation. -/
theorem third_link_centre_of_comparisons
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hreg : (𝔖₁).D'.IsRegularCentre hr₁ hG₁ (𝔖₁).Y ν.a₀v ν.a₁v Zr)
    (hρ : ν.radius ≤ Kd.Cd * ε) (hbd : Kd.B₆ = ν.bound)
    (hmin : (𝔖₁).D'.MinimiserUniquenessHyp hr₁ (𝔖₁).Y hG₁ ν.a₀v ν.a₁v B₃)
    (hB : 0 ≤ B₃) (he : 0 ≤ ε) (he' : ε ≤ ν.a₁v)
    (hdata : IsRegularData hr₁ (𝔖₁).D' (𝔖₁).Y V₁ ε)
    (hsmall : B₃ * ε ≤
      (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose)
    {W : Finset (Site C.size)} (hW₁ : (𝔖₁).Y ⊆ W)
    (hav₂ : (loc).AveragesAgree hr₁ W Z.field₂)
    (hmin₀ : (loc).MinimiserUniquenessHyp hr₁ W hG₁ ν.a₀v ν.a₁v B₃)
    (hreg₀ : (loc).IsRegularCentre hr₁ hG₁ W ν.a₀v ν.a₁v Z₁)
    (hv : ∀ x, F.v x ∈ G.carrier) (h₃ : ∀ x, h₀₃ x ∈ G.carrier)
    (hη : 0 ≤ η) (hs : 8 * η ≤ 1 / 16)
    (hlog : η ≤ (exists_bondRows_mem_lieC G).choose)
    (hsup : 64 * η ≤ (G.exists_isMoveOn_of_mem_sup).choose) (ht : 128 * η ≤ ϑf)
    (herr : ∀ x ∈ (𝔖₁).Y, ‖((h₁ * (ref)⁻¹) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ η)
    (hU : IsReferenceField 𝔖₁ hG₁ α U₁)
    (hα : 0 ≤ α) (hα' : α ≤ (moves).choose)
    (ha : 0 ≤ a) (ht₀ : 0 ≤ t) (hst : a + t ≤ (moves).choose)
    (hm : (moves).choose_spec.2.choose * (a + t) ≤ η)
    (hsub : Y₁ ⊆ Y₂)
    (hf : (𝔖₂).IsCollarFlow hG₁ ν Cfl cg Cβ U₂ Z₂ α τ J y₂ g₂)
    (hsource : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig J.move x +
      (𝔖₂).dataNorm ν.rate J.exponent x ≤ s)
    (hcost : cost ≤ a) (hpre : W₂ = pre)
    (hI : ∀ b ∈ bondsIn (𝔖₁).Y, (inner₁) b.1 b.2 ∈ G.lieC ∧
      ℓ.toDomainSeq.spacingAt b.2 * ‖(inner₁) b.1 b.2‖ ≤ t)
    (hθ : IsHoleCutoff C.toScales mc hₛ hole F.θ)
    (hW : EqOnBondsIn (𝔖₁).Y real₂ (W₂.gauge k₂))
    (hu : EqOnBondsIn K₂ real₁ ((expMul (C.spacing 0 : ℂ) F.field 1).gauge F.gauge))
    (hw : EqOnBondsIn (D₁ ∩ strip) ((W₁).gauge F.v) (expMul (C.spacing 0 : ℂ) F.field 1))
    (hχ : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hcomp : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t, 68 * t ≤ η ∧
      IsThirdRowComparison G t ((avg real₁).transform (fun x ↦ ((block) x)⁻¹) i b.1 b.2)
        ((avg W₁) i b.1 b.2))
    (hstage : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ hi' : i < n, hₛ ≤ i → ∀ X ∈ 𝒳,
      b ∈ ℓ.stageFineBonds P.toOperationParams X i hi' →
      ∃ cX, (avg real₁) i b.1 b.2 = (avg cX) i b.1 b.2 ∧ EqOnBondsIn (C.bondCells hi b) cX
        ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hplain : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (avg real₁) i b.1 b.2 = (avg real₂) i b.1 b.2) :
    (𝔖₁).IsLinkCentre hr₁ hG₁ ν ϑf U₁ ref Zr := by
  have hav : (𝔖₁).D'.AveragesAgree hr₁ (𝔖₁).Y Z.field₁ :=
    (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose_spec.2
      rfl hmin hc hB he he' hsmall hdata hreg.restrict_field
  have hbase : (V₁).EqOnLayers loc W (Z₁).data := by
    refine hmin₀.containsLayerBlocks.averages_eqOnLayers_of_restrict_mem ?_
    change SupportField.restrict W (Z₁).field ∈ _
    rw [hreg₀.restrict_field]
    exact (hmin₀.isMinimal_axialMinimiser _ hreg₀.isRegularData).1.2
  obtain ⟨A, hWA, hA⟩ := third_prelink_move hsub hf hsource
  rw [← hpre] at hWA
  refine third_link_centre hreg hρ hbd hc hv h₃ hη hs hsup ht herr
    (third_centre_move hc hU hα hα' ha ht₀ hst hm hWA
      (fun b hb ↦ ⟨(hA b hb).1, (hA b hb).2.trans hcost⟩) hI) ?_
  intro i hi b hb hy
  exact third_centre_row hY h1 hn hc hθ hW hu hw hχ hone hη (by linarith) hlog rfl hav hb hy
    (fun hd ↦ third_centre_outer hY hc hav hW₁ hav₂ hbase hd hy)
    (hcomp i hi b hb hy) (hstage i hi b hb hy) (hplain i hi b hb hy)

end Label.AreSmallOld

end CoreLean.WilsonLoop

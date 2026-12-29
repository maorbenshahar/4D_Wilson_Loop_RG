module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPairFirst
public import CoreLean.WilsonLoop.Core.ChainFirstOutput

/-!
# First configuration and second field at a pair — Core, `prop:boundary-fields`

`MinimiserConstants.exists_second_boundary` applies `prop:first-configuration` with the
source bound of the first field. Its output is a configuration with a frame, and for every
admissible second entry in that frame, the small constraint and `eq:boundary-field-condition`
for the second field. Admissibility here is the input from `lem:first-frame-admissible`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks Transports
open scoped Label

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {W : LocalisationWalkConstants L}
  {B : BoundaryFieldNumbers}

namespace BoundaryScale

variable {M : ℝ} {n : ℕ} (S : BoundaryScale B W M n)

/-- The individual summands needed by `lem:boundary-field-second` are bounded by `ς₃`. -/
theorem le_link :
    S.t ≤ S.link ∧ S.τ ≤ S.link ∧ S.tΛ ≤ S.link ∧ B.C₂₄ * M ^ 7 * S.ε ≤ S.link := by
  have hε := S.move.boxes
  have hM := S.move.block
  have h₁ : 0 ≤ B.C₂₄ * M ^ 7 * S.ε := by positivity
  have h₂ : 0 ≤ 32000 * (B.B₈ : ℝ) * M ^ 7 * S.ε := by positivity
  unfold link BoundaryFieldNumbers.link
  rw [add_mul, add_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [h₁, h₂, S.move.radius, S.move.base, S.move.form, S.move.gauge]

/-- The two smallness tests of `lem:boundary-field-second`. -/
theorem second_small :
    M * S.link ≤ S.d ∧
    16 * 16 * Real.exp (112 * S.κ) * (B.K𝔟 * (M * S.link)) ≤ W.c₁₂ := by
  have h := S.mul_link_le
  have h₀ := mul_nonneg (zero_le_one.trans S.move.block) (S.move.base.trans S.le_link.1)
  exact ⟨by linarith only [h, h₀, S.bounds.links], le_trans (by gcongr) S.bounds.second⟩

end BoundaryScale

namespace MinimiserConstants

/-- The first configuration and the second field of `prop:boundary-fields`. The inputs on
the base and boxes are those of `IsFirstArgument` before the numerical test. The form
`A.form₃` and source estimate are supplied by `SuppliesFirstBoundary`, whose conclusion also makes
`A.form₃` small on the collar (`LocalisedSetting.IsBoundarySmall.isSmallForm_collarBonds`). -/
def SuppliesSecondBoundary (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (W : LocalisationWalkConstants L) (ν : FlowNumbers)
    (Kd : BackgroundFieldNumbers) (eMc : ℕ)
    (c₉ B₈ C₂₄ Cfl Cl a a₁ c C₃ K₁ K𝔟 C₃₇ : ℝ) : Prop :=
  ∀ {B : BoundaryFieldNumbers}, (B.B₈ : ℝ) = B₈ → (B.C₂₄ : ℝ) = C₂₄ →
    (B.K𝔟 : ℝ) = K𝔟 → (B.C₃₇ : ℝ) = C₃₇ →
    ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
    eMc ≤ C.eM₂ → ∀ 𝔱 : RetainedGauge.TransportRule,
    𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Wp : Finset (Site C.size)},
    1 ≤ n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃ →
    (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).HasCollar
      ((C.pi n ℓ.ord_le).unionSites Y₃) →
    ∀ (S : BoundaryScale B W C.M n), S.d ≤ c → 0 < S.ε →
    (C.M : ℝ) ^ 16 * S.ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * S.ε ≤ c →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G},
    h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z S.t →
    Zr.bound * Zr.radius ≤ a → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a₁ →
    ∀ {V : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size} {A : ℓ.ChainArguments N} {β : ℝ},
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).IsFlowBase 𝔫.cubeTest.hG ν
        (SupportField.restrict _ Z.base) Zr S.τ V →
    C.toScales.IsSmallForm (bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).X) (1 / 2048) V.form →
    C.toScales.IsSmallForm (bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).X) (1 / 2048) 𝔄 →
    C.toScales.IsSmallForm ((h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).collarBonds n ((C.pi n ℓ.ord_le).unionSites Y₃))
        (1 / 2048) A.form₃ →
    (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃)),
      𝔄 b.1 b.2 ∈ G.lieC) → (∀ μ x, A.form₃ μ x ∈ G.lieC) →
    (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₃), A' b.1 b.2 ∈ G.lieC) →
    A.config = expMul (C.spacing 0 : ℂ) 𝔄 V.config →
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₃) A.config
      (expMul (C.spacing 0 : ℂ) A' Z.base.toConfig) →
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ S.ε Y₃ Z.base A' z →
    (∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.boxField b.1 b.2 =
      ℓ.boxPairBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
        (C.complexAverages A.config n) b.1 b.2) →
    (∀ X ∈ 𝒳, X ⊆ Y₃ → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) →
    (∀ X ∈ 𝒳, X ⊆ Y₃ → ∃ v A₀, IsBoxFrame C.toScales G n β S.tΛ
      (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A₀) →
    (∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
        (C.complexAverages A.config n) n b.1 b.2) →
    h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 A.form₃ (2 * S.ρ n) →
    ∃ h₀ y₃ k₃, h𝒳.IsFirstOutput hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Z Wp Cfl Cl
      (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) K₁ (C₂₄ * (C.M : ℝ) ^ 7 * S.ε) S.τ S.link V 𝔄 A h₀ y₃ k₃ ∧
    ∀ {hw : W.w ≤ 𝔫.toBoundaryParams.eMc}
      {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n S.κ},
    W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E →
    ∀ (J : SecondEntryForms N C.size) (s₂ : (C.pi n ℓ.ord_le).Idx → ℂ),
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (V.pairFrame y₃ k₃ J) (Cubes.shrink 1 Y₃) →
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (V.pairFrame y₃ k₃ J) 16
      (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw A.cutReference A.config
        (V.pairFrame y₃ k₃ J).pairConfig) ∧
    ∀ {e' R' : ℕ} {he' : e' ≤ C.mT}
      (D : LocalisedSetting (hw.trans 𝔫.toBoundaryParams.heMc)
        (27 * C.L ^ (𝔫.toBoundaryParams.eMc - W.w)) he' R'),
    D.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] →
    D.IsBoundarySmall E.β Z.base.toConfig
      (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E A.cutReference A.config
        (V.pairFrame y₃ k₃ J))) ((C.pi n ℓ.ord_le).unionSites Y₂)
      (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n S.b S.ρ

/-- **The second field near the boundary, at any first configuration** (Core,
`prop:boundary-fields`, "The second field"): the second conclusion for every field `𝔶₃` and
transformation `k₃` with the conclusions of `prop:first-configuration` (`IsFirstOutput`), at the
number `ς₃` of the scale.  So it applies to the first configuration of the maps of
`MinimiserConstants.exists_areSecondConfigMaps_with_first`, which the links of
`prop:membership-moves` use. -/
def SuppliesSecondBoundaryAt (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (W : LocalisationWalkConstants L) (ν : FlowNumbers) (eMc : ℕ)
    (C₂₄ a₁ c K₁ K𝔟 C₃₇ : ℝ) : Prop :=
  ∀ {B : BoundaryFieldNumbers}, (B.C₂₄ : ℝ) = C₂₄ → (B.K𝔟 : ℝ) = K𝔟 → (B.C₃₇ : ℝ) = C₃₇ →
    ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Wp : Finset (Site C.size)},
    ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃ →
    (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).HasCollar
      ((C.pi n ℓ.ord_le).unionSites Y₃) →
    ∀ (S : BoundaryScale B W C.M n), S.d ≤ c → 0 ≤ S.ε →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G},
    h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Zr Z S.t → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a₁ →
    ∀ {Cfl Cl e : ℝ} {V : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
    h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K₁ (C₂₄ * (C.M : ℝ) ^ 7 * S.ε) S.τ S.link
      V 𝔄 A h₀ y₃ k₃ →
    (∀ X ∈ 𝒳, X ⊆ Y₃ → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) →
    ∀ {β : ℝ}, (∀ X ∈ 𝒳, X ⊆ Y₃ → ∃ v A₀, IsBoxFrame C.toScales G n β S.tΛ
      (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A₀) →
    (∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2) →
    ∀ {hw : W.w ≤ 𝔫.toBoundaryParams.eMc}
      {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n S.κ},
    W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E →
    ∀ (J : SecondEntryForms N C.size) (s₂ : (C.pi n ℓ.ord_le).Idx → ℂ),
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (V.pairFrame y₃ k₃ J) (Cubes.shrink 1 Y₃) →
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (V.pairFrame y₃ k₃ J) 16
      (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw A.cutReference A.config
        (V.pairFrame y₃ k₃ J).pairConfig) ∧
    ∀ {e' R' : ℕ} {he' : e' ≤ C.mT}
      (D : LocalisedSetting (hw.trans 𝔫.toBoundaryParams.heMc)
        (27 * C.L ^ (𝔫.toBoundaryParams.eMc - W.w)) he' R'),
    D.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] →
    D.IsBoundarySmall E.β Z.base.toConfig
      (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E A.cutReference A.config
        (V.pairFrame y₃ k₃ J))) ((C.pi n ℓ.ord_le).unionSites Y₂)
      (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n S.b S.ρ

/-- **The second field at any first configuration** (Core, `prop:boundary-fields`), for every
constant `K₁ ≥ 1` of the first configuration.  The bound `a₁` of the centres depends on `G`, `r` and
`L` only. -/
theorem exists_second_boundary_at (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : LocalisationWalkConstants L) :
    ∃ a₁ > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∃ K𝔟 ≥ (0 : ℝ), ∃ C₃₇ ≥ (0 : ℝ),
    ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers} {C₂₄ : ℝ}, ν.a₀v = K.a₀v →
      K.SuppliesSecondBoundaryAt hr hG W ν eMc C₂₄ a₁ c K₁ K𝔟 C₃₇ := by
  -- The lemma has an extra implicit cube system in a proof of an index inequality.
  -- Its inner universal quantifier supplies the actual lattice.
  let C₀ : CubeSystem := {
    L := 3, odd_L := by decide, three_le_L := le_rfl
    k := 0, mT := 2, one_le_mT := by decide
    eM := 2, eM₂ := 0, eR := fun _ ↦ 0
    eM₂_add_two_le := le_rfl
    eR_succ_le := fun _ _ ↦ le_rfl
    eR_le_succ := fun _ _ ↦ Nat.zero_le _
    fits := fun j hj ↦ Nat.add_le_add_left hj _ }
  obtain ⟨a₁, ha₁, H'⟩ :=
    Label.AreSmallOld.exists_secondField_boundary_firstConfig (C := C₀) hr hG L
  refine ⟨a₁, ha₁, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c₀, hc₀, K𝔟, hK𝔟, H'⟩ := H' hK₁
  obtain ⟨C₃₇, hC₃₇, H'⟩ := H' W.C₁₉ (W.δ / 4) W.C₁₉_nonneg
  refine ⟨c₀, hc₀, K𝔟, hK𝔟, C₃₇, hC₃₇, ?_⟩
  intro K eMc ν C₂₄ hν B h24 hb h37 C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL Y₃ Y₂ Wp hD hcol S hd hε R s z Zr Z hZ hZ₀
    hpol Cfl Cl e V 𝔄 y₃ A h₀ k₃ hF hout β hframe href hw E hE J s₂ hdef
  obtain ⟨ht', hτ, hΛ, hϑ⟩ := S.le_link
  rw [h24] at hϑ
  have htest := S.second_small.2
  rw [hb] at htest
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  obtain ⟨hsmall, hdec⟩ := H' h𝔫.L_eq hmT h𝔫.r_eq hD hcol (hν ▸ K.a₀v_pos.le) hZ₀ hpol
    hZ hF hout hframe href (by rw [← h24]; positivity) S.move.form S.move.gauge ht' hϑ hτ hΛ
    (S.second_small.1.trans hd) E hE.C₁₉_eq hE.θ_eq (by rw [hE.β_eq]; norm_num)
      S.rooms.distance J s₂ hdef 16 (by norm_num) (by rw [hE.c₁₂_eq]; exact htest)
  refine ⟨hsmall, fun D hD' ↦ (hdec _ _ _ D hD').1.isBoundarySmall ?_
    S.growth S.nonneg S.hb.1 ?_⟩
  · rw [hD']
    exact (h𝒳.isSourceRegion_outerWalkSeq hL 𝔫.toBoundaryParams hw).Ω_succ
  · rw [mul_right_comm C₃₇, ← h37]
    exact S.rooms.second_le _ S.move.link_le

/-- **The second field after the first configuration** (Core, `prop:boundary-fields`).
The two bounds on the centres are chosen before the minimiser constants. -/
theorem exists_second_boundary (hr : G.IsLogRadius r) (hG : G.LieInput)
    (W : LocalisationWalkConstants L) :
    ∃ a > (0 : ℝ), ∃ a₁ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
    K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → K.a₀v ≤ a → ν.a₀v = K.a₀v →
    ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
    K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
    K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl → 0 < c₁₀ → 0 < c₁₄ →
    K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ), ∃ K𝔟 ≥ (0 : ℝ), ∃ C₃₇ ≥ (0 : ℝ),
      K.SuppliesSecondBoundary hr hG W ν Kd eMc c₉ B₈ C₂₄ Cfl Cl a a₁ c C₃ K₁ K𝔟 C₃₇ := by
  obtain ⟨a, ha, H⟩ := exists_isFirstOutput hr hG L
  obtain ⟨a₁, ha₁, H'⟩ := exists_second_boundary_at hr hG W
  refine ⟨a, ha, a₁, ha₁, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc haK hν hν' hδ hBd hc
    hfl hl h10 h14 hbox
  obtain ⟨ϑ₁, hϑ₁, c, hc', C₃, hC₃, K₁, hK₁, H⟩ :=
    H hK hMc haK hν hν' hδ hBd hc hfl hl h10 hbox
  obtain ⟨c₀, hc₀, K𝔟, hK𝔟, C₃₇, hC₃₇, H'⟩ := H' hK₁
  refine ⟨min c (min ϑ₁ (min c₁₄ c₀)), by positivity, C₃, hC₃, K₁, hK₁, K𝔟, hK𝔟, C₃₇, hC₃₇, ?_⟩
  intro B h8 h24 hb h37 C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y₃ Y₂ Wp hn hD hcol S hd hε h16 h5
    R z Zr Z hZ hZr hZ₀ hpol V 𝔄 A' A β hV hVs h𝔄s hH₃s h𝔄 hmem hA'
    hcfg hmove hboxes hfield hout hframe href hm
  simp only [le_min_iff] at hd h16 h5
  obtain ⟨hsrc, hboxle, hlink⟩ := S.move.first_small S.bounds
  rw [h8] at hsrc
  rw [h24] at hboxle
  have ht := S.le_link.1.trans (hlink.trans hd.2.1)
  obtain ⟨χ, hχ⟩ := (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    ((C.pi n ℓ.ord_le).unionSites Y₃)).exists_isBoundaryCutoff (by omega)
      (h𝔫.M₁_le (K.eM₁_le_of_mul_le hMc)) 𝔫.one_le_eMc ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y₃)
  obtain ⟨y, g, 𝒜, E₀, υ, h₀, -, -, -, H⟩ := H C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y₃ Y₂ Wp
    hn hD S.ε hε h16.1 h5.1 (hboxle.trans hd.2.2.1) R S.t z Zr Z ht hZ hZr χ hχ
  have hF := H S.τ S.link V 𝔄 A' A {
    isFlowBase := hV
    fluctuation_mem := h𝔄
    form_mem := fun b _ ↦ hmem b.1 b.2
    move_mem := hA'
    config_eq := hcfg
    config_eq_move := hmove
    isBoxArgument := hboxes
    boxField_eq := hfield
    base_small := hVs
    fluctuation_small := h𝔄s
    boundary_small := hH₃s
    exists_le := ⟨_, hm, hsrc.trans (hlink.trans hd.2.1)⟩ }
    (fun X hX hXY ↦ href X hX (hXY.trans hD.second_subset_first)) _ hm
    (le_trans (by linarith only [S.move.base]) hsrc) (hlink.trans hd.2.1) 7 (.inl rfl)
  exact ⟨h₀, _, _, hF, H' hν h24 hb h37 h𝔫 hD hcol S hd.2.2.2 hε.le hZ hZ₀ hpol hF hout hframe href⟩

end MinimiserConstants

end CoreLean.WilsonLoop

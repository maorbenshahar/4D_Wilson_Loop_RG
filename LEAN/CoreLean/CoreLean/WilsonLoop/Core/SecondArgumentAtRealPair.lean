module

public import CoreLean.WilsonLoop.Core.LinkRepairCollar
public import CoreLean.WilsonLoop.Core.BodyDataSecondArgument
public import CoreLean.WilsonLoop.Core.BodySecondField
public import CoreLean.WilsonLoop.Core.ChainSecondTrivial
public import CoreLean.WilsonLoop.Core.SecondFieldAtRealPair

/-!
# The hypotheses of the second link of the body at a real pair

`prop:second-configuration` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) has hypotheses on the
pair beyond those of `prop:first-configuration`: the base `W₀` is a base for the setting of the
second link too, the field `𝐇₂` has its values in `𝔤ᶜ`, and the number `ς` of `eq:second-smallness`
bounds the sizes of all data, with that of `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` near the boundary of `𝖻_X^{∼1}`.  By
`lem:boundary-field-second` the last size is at most the number `ς₃` of the first link, so that
`ς = 2ς₃` suffices.  Here this is proved for the body of a component at a real pair.

## Main definitions

* `Label.AreSmallOld.IsRealSecondBase`: the base of the first link is a base for the second link,
  with a real transformation (`def:chain-base`(iii)).
* `Label.HasRealSecondForm`: the field `𝐇₂` has its values in `𝔤`.

## Main statements

* `Label.AreSmallOld.isRealSecondBase_one`: the conditions on the base can be met.
* `MinimiserConstants.exists_isSecondArgument_of_isRealSecondBase`: the hypotheses of
  `prop:second-configuration` for the field `𝐇₂` of the chain.

## References

* Core, `prop:second-configuration`, `eq:second-smallness`, `def:chain-base`,
  `lem:boundary-field-second`, `eq:first-link-smallness`, `def:chain-fields`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SupportField

open scoped Label

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The conditions on the base and on the field -/

/-- **The field `𝐇₂` of the body has its values in `𝔤`** (Core, `def:chain-fields`: the fields are
real at real parameters), on the bonds of `𝖻_X^{∼2}`, where `prop:second-configuration` reads it.

For the fields of the chain this is still a hypothesis: here they are only known to have their
values in `𝔤ᶜ` (`DomainSeq.paramCubeField_mem_lieC`).  In the Core it holds at a real pair for real
parameters `s₂`, as the terms of the walk families are real at real quadruples
(`lem:real-walk-families`); this is to be proved for the function of the fluctuation with
parameters.  It holds for `𝐇₂ = 0`, the field at the trivial pair
(`Label.AreSmallOld.bodySecondField_one`). -/
def Label.HasRealSecondForm (G : GaugeGroup N) {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (H₂ : Form1 N C.size) : Prop :=
  ∀ b ∈ bondsIn (ℓ.bodyDomain X 2), H₂ b.1 b.2 ∈ G.lie

variable [NeZero N] [CompactSpace G.carrier]

/-- **The base of the first link is a base for the second link** (Core, `def:chain-base`(iii),
`prop:second-configuration`), at a real pair, for the domains `Y₃` and `Y₂` of the two links: with a
real transformation `g₂` of its own the base `W₀` is one of the size `τ₀` for the setting of the
second link on `Y₂`, which satisfies the hypothesis of `lem:collar-flow`; and `N(𝐒₀) ≤ τ₀` also at
the sites next to `Y₃`. -/
structure Label.AreSmallOld.IsRealSecondBaseOn {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (ν : FlowNumbers) (Y₃ Y₂ : Finset (Site C.size)) (Zr₂ : MinimiserCentre G C.toScales)
    (Z : ℓ.ChainCentre G) (τ₀ : ℝ) (B : FlowBase N C.toScales)
    (g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- The base for the second link. -/
  isFlowBase : (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).IsFlowBase
    𝔫.cubeTest.hG ν (restrict _ Z.base) Zr₂ τ₀ ⟨B.config, B.form, g₂⟩
  /-- The bound of the form of the base at the sites next to `Y₃`. -/
  unitNorm_form_le : ∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL Y₃).plusSites,
    unitNorm ((restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL Y₃).X Z.base).extend 1).toConfig
      B.form ((h𝒳.firstSetting 𝔫.toBoundaryParams hL Y₃).D.spacingAt x) x ≤ τ₀
  /-- The transformation is real. -/
  gauge_mem : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL Y₂).Y, g₂ x ∈ G.carrier

/-- **The base of the first link of the body is a base for the second link** (Core,
`def:chain-base`(iii), `prop:second-configuration`): `IsRealSecondBaseOn` for the domains `𝖻_X^{∼2}`
and `𝖻_X^{∼1}`.  The conditions can be met (`Label.AreSmallOld.isRealSecondBase_one`). -/
abbrev Label.AreSmallOld.IsRealSecondBase {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (ν : FlowNumbers) (X : Finset (C.pi n ℓ.ord_le).Idx) (Zr₂ : MinimiserCentre G C.toScales)
    (Z : ℓ.ChainCentre G) (τ₀ : ℝ) (B : FlowBase N C.toScales)
    (g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  h𝒳.IsRealSecondBaseOn hL 𝔫 ν (ℓ.bodyDomain X 2) (ℓ.bodyDomain X 1) Zr₂ Z τ₀ B g₂

variable {r : ℝ} {L : ℕ}

/-- **The conditions on the base of the second link can be met** (Core, `def:chain-base`(iii)): the
trivial base `W₀ = 1`, `𝐒₀ = 0` satisfies them at the trivial centre, with every `τ₀ ≥ 0`, in the
setting of `thm:minimiser`, where the trivial configuration is a base of the background field, as
under `thm:background-field` (`HasSupportMovedMinimiser.isSupportBackgroundBase_one`). -/
theorem Label.AreSmallOld.isRealSecondBase_one {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v)
    (hρ₀ : 0 ≤ ν.radius) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (hbase : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      (ℓ.bodyDomain X 1)).D'.IsSupportBackgroundBase 𝔫.cubeTest.hG
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Y ν.a₀v 1 1 ν.radius ν.bound)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    h𝒳.IsRealSecondBase hL 𝔫 ν X ⟨1, 1, ν.radius, ν.bound⟩ (.trivial ℓ G ν) τ₀ ⟨1, 0, 1⟩ 1 := by
  have hD := (h𝒳.areConfigDomains_bodyCubes hX).second
  have H := hS.isMinimalOrbit.minimiserHyp_secondSetting hS.toUsesMinimiserConstants
    (hS.L_eq ▸ hS.R₂_mul_M₁_le) h𝒳 hL (h𝒳 X hX).isActive.one_le_oldOrder (h𝒳 X hX).oldOrder_lt
      hD.isConn hD.subset_of_nonempty_inter
  rw [← hν₀, ← hν₁] at H
  exact {
    isFlowBase := (LocalisedSetting.isFlowArgument_one
      (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1))
      (Z := ⟨1, 1, ν.radius, ν.bound⟩) rfl rfl H.two_mul_L_le H.hasCollar hbase hρ₀ hτ₀
        le_rfl).isFlowBase
    unitNorm_form_le := fun _ _ ↦ by rwa [unitNorm_zero]
    gauge_mem := fun _ _ ↦ one_mem _ }

/-- **The hypotheses of `prop:second-configuration` for the field `𝐇₂` of the body at a real pair**
(Core, `lem:boundary-field-second`, `prop:second-configuration`).

For given numbers `A` of `lem:argument-admissible` there is `a > 0`, which depends on `G`, `r_G` and
`L` only; for the constant `K₁` of the first link there are `c > 0` and `K_𝔟`; and for the numbers
`C₁₉` and `δ₅ = θ/2` of `prop:parameter-field` there is a number `C₃₇`, chosen before the numbers of
`thm:minimiser`, the block size, the label and the fields, with the following property.

Let the pair with the configuration `V` have a real base for the first link with the number `ς₃`
(`Label.AreSmallOld.IsRealFirstBase`), let `(y₃, k₃)` be the first configuration with its frame, as
`prop:first-configuration` gives it (`Label.AreSmallOld.IsFirstOutput`), with `k₃ ∈ G`, and let
`Mς₃ ≤ c`.  Let the first configuration be on `𝖻_X^{∼2}` the gauge field `F₃`, regular there with a
constant `t'` which is small for the families of the field.  Let `𝐇₂` be the second field of the
chain, formed in the frame `(F₃, 0, 0, J(F₃); 1)`, with parameters which live on the cubes of
`(𝖻_X^{∼2})⁻`, and let `2⁸ e^{112κ₁}K_𝔟Mς₃ ≤ c₁₂`.  Then

* `𝐇₂` has its values in `𝔤ᶜ`;
* near the boundary of `𝖻_X^{∼1}` the field `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` satisfies
  `N(𝐇'₂; y) + [𝐇'₂]_β(y) ≤ C₃₇ e^{112κ₁ - δ₅M} Mς₃ 4^{-(n-m)}` (`eq:boundary-field-second`);
* if the base of the first link is one for the second link (`Label.AreSmallOld.IsRealSecondBase`)
  and `C₃₇Me^{112κ₁ - δ₅M} ≤ 1`, then the hypotheses of `prop:second-configuration` on the pair hold
  with `ς = 2ς₃`, for every form `𝐇₁`; and the arguments are real if `𝐇₂` has its values in `𝔤`
  (`Label.HasRealSecondForm`).

The bound `eq:boundary-field-condition` of `𝐇'₂` follows from the second item and
`eq:boundary-room-second` by `LocalisedSetting.DecaysNearBoundary.isBoundarySmall_of_isAdmissible`.
The numbers can be met together: `ς₃` is small when the couplings are small, after `κ₁` and `M`, and
`C₃₇Me^{112κ₁ - δ₅M}` is small for a large `M`. -/
theorem MinimiserConstants.exists_isSecondArgument_of_isRealSecondBase [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {A : ArgumentNumbers} (hA : A.Supplies hG L) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∃ K𝔟 ≥ (0 : ℝ),
      ∀ C₁₉ θ : ℝ, 0 ≤ C₁₉ → ∃ C₃₇ ≥ (0 : ℝ),
      ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}, K.IsMinimalOrbit hr hG →
        K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → 0 ≤ ν.rate → 0 ≤ ν.bound →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
        {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
        {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {Zr Zr₂ : MinimiserCentre G C.toScales}
        {c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε ς₃ β tΛ τ₀ m Cfl Cl e : ℝ} {V : Config N C.size}
        {H₃ 𝔄 A' y₃ : Form1 N C.size} {B : FlowBase N C.toScales}
        {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      -- the first link at the pair
      0 ≤ C₂₄ → 0 ≤ B₈ → 0 ≤ ε →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
        (𝒵.chainAt (f X)) t → (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v a →
      h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε ς₃ V H₃ β tΛ τ₀ m B 𝔄 A' →
      h𝒳.IsFirstOutput hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) 𝒵.box Zr
        (𝒵.chainAt (f X)) ℓ.supportPlus Cfl Cl e K₁ (C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς₃ B 𝔄
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 H₃) h₀ y₃ k₃ →
      (∀ x ∈ ℓ.bodyDomain X 2, k₃ x ∈ G.carrier) → C.M * ς₃ ≤ c →
      ∀ {F₃ : GField G C.size} {t' : ℝ},
      EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
        (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 H₃)) F₃.toConfig →
      restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
          𝔫.toBoundaryParams.hG t' →
      -- the families and the field
      ∀ {κ βd : ℝ} {𝒟 : Label.FieldDomains C}
      {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}, E.outer.IsPairFunction →
        A.AdmitsArguments outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] E.outer βd t' 0
          ((C.L : ℝ) ^ 3 * t') →
        E.outer.C₁₉ = C₁₉ → E.outer.θ = θ → 2 ≤ θ / 2 * C.M →
      ∀ {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ},
        CubeSystem.IsCubeParameters κ
          (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
            (Cubes.shrink 1 (ℓ.bodyCubes X 2)) s₂ →
        16 * 16 * Real.exp (112 * κ) * (K𝔟 * (C.M * ς₃)) ≤ E.outer.c₁₂ →
      ∀ {H₂ : Form1 N C.size}, H₂ = h𝒳.secondField hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 2) s₂
        E.outer (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f 0 0 0).cutReference V
          (.ofPair F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG F₃.toConfig)) →
      (∀ μ x, H₂ μ x ∈ G.lieC) ∧
      (∀ {e' R' : ℕ} {he' : e' ≤ C.mT}
        (𝔖 : LocalisedSetting (E.eW_le.trans 𝔫.toBoundaryParams.heMc)
          (27 * C.L ^ (𝔫.toBoundaryParams.eMc - E.eW)) he' R'),
        𝔖.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le] →
        𝔖.DecaysNearBoundary E.outer.β (𝒵.chainAt (f X)).base.toConfig (AdF1 k₃⁻¹ H₂)
          (ℓ.bodyDomain X 1) (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n
            (C₃₇ * Real.exp (112 * κ - θ / 2 * C.M) * C.M * ς₃)) ∧
      ∀ {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
      C₃₇ * C.M * Real.exp (112 * κ - θ / 2 * C.M) ≤ 1 → ∀ H₁ : Form1 N C.size,
        h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1)
          𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) (2 * ς₃) B g₂ 𝔄
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f H₁ H₂ H₃) k₃ ∧
        (ℓ.HasRealSecondForm G X H₂ →
          h𝒳.IsRealArgument hL 𝔫 (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) B g₂ 𝔄
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 V f H₁ H₂ H₃)) := by
  obtain ⟨a, ha, Hnear⟩ :=
    MinimiserConstants.exists_isFirstConfigNearBoxes_body (G := G) hr hG L
  refine ⟨a, ha, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c₁, hc₁, K₀, hK₀, Hnear⟩ := Hnear hK₁
  have hK₁₀ : 0 < K₁ := zero_lt_one.trans_le hK₁
  obtain ⟨c₂, hc₂, K𝔟, hK𝔟, H⟩ :=
    Label.AreSmallOld.exists_secondField_ofPair_decaysNearBoundary hG L (zero_le_one.trans hK₀)
  refine ⟨min (min c₁ c₂) (min (1 / (2 * K₁)) (1 / 2048)), by positivity, K𝔟, hK𝔟,
    fun C₁₉ θ hC₁₉ ↦ ?_⟩
  obtain ⟨C₃₇, hC₃₇, H⟩ := H C₁₉ θ hC₁₉
  refine ⟨C₃₇, hC₃₇, ?_⟩
  intro K eMc ν hK hMc hν₀ hδ hBd C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL X hX R 𝒵 f Zr Zr₂ c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε ς₃
    β tΛ τ₀ m Cfl Cl e V H₃ 𝔄 A' y₃ B k₃ h₀ hC₂₄ hB₈ hε hZ hsm hB hF hk hς F₃ t' hF₃ hreg κ βd 𝒟 E
    hE hEA hE₁₉ hEθ hθM s₂ hs₂ hc₁₂ H₂ hH₂
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₂⟩, hς₃, hς₄⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hς₃
  have hD := h𝒳.areConfigDomains_bodyCubes hX
  have hne := hD.first.isConn.nonempty
  have hA₁ := hB.isFirstArgument
  -- the numbers are nonnegative
  have ht₀ := hZ.nonneg hne
  have hτ₀ := hA₁.nonneg hne
  have hm₀ := hB.isSourceBound.nonneg hne
  have htΛ := hB.tΛ_nonneg
  have hle := hB.le
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hsum : (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε =
      C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by ring
  have hς₀ : 0 ≤ ς₃ := by linarith
  have hςM : ς₃ ≤ C.M * ς₃ := le_mul_of_one_le_left hς₀ C.one_le_cast_M
  have hmove : K₁ * (τ₀ + ς₃) ≤ 1 := by
    have : K₁ * (τ₀ + ς₃) ≤ K₁ * (2 * (C.M * ς₃)) := by
      gcongr
      linarith
    linarith
  -- the first configuration is near the trivial one in the box
  have hnear := (Hnear hK hMc hν₀ hBd h𝔫 hX hZ hsm hA₁ hF
    ⟨β, tΛ, htΛ, by linarith, hB.exists_isBoxFrame⟩ he₁ hτ₀ (by linarith) (by linarith)
      (by linarith) hς₁).congr hF₃.symm
  -- the field is defined in every real gauge
  have hA' : A.Supplies hG C.L := h𝔫.L_eq.symm ▸ hA
  have hdef (k : Site C.size → G.carrier) :
      outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le].IsCubeFieldDefined E.outer
        (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2)) s₂
          (.ofPairGauge F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG F₃.toConfig)
            fun x ↦ k x) (Cubes.shrink 1 (ℓ.bodyCubes X 2)) := by
    rw [PairFrame.ofPairGauge_current]
    exact DomainSeq.isCubeFieldDefined_withGauge.2
      (h𝒳.isCubeFieldDefined_bodySecond hX hA' hEA hs₂ (gauge_mem_regularFields hreg k⁻¹))
  obtain ⟨hmem, hdec⟩ := H h𝔫.L_eq hD hF.isFirstFrame hmove
    (hF₃.symm.trans hF.isFirstConfig.eq_gauge) hk hς₀ hς₂ hnear hE hE₁₉ hEθ
      (hEA.β_le.trans hEA.βd_lt_one.le) hθM hdef hc₁₂ hH₂
  refine ⟨hmem, hdec, fun {g₂} hB₂ hroom H₁ ↦ ⟨?_, fun hreal ↦ ?_⟩⟩
  swap
  · exact {
      config_mem := fun b hb ↦ (hB.real b (Label.enlargeSites_bodyDomain (k := 2) (l := 1) ▸ hb)).1
      gauge_mem := hB.gauge_mem
      second_gauge_mem := hB₂.gauge_mem
      fluctuation_mem := fun b hb ↦
        (hB.real b (Label.enlargeSites_bodyDomain (k := 2) (l := 1) ▸ hb)).2.1
      form₃_mem := fun b hb ↦
        (hB.real b (Label.enlargeSites_bodyDomain (k := 2) (l := 1) ▸ hb)).2.2
      form₂_mem := fun b hb ↦ hreal b (Label.enlargeSites_bodyDomain (k := 1) (l := 1) ▸ hb) }
  · have hside : 2 ≤ (C.pi n ℓ.ord_le).side * 1 := by
      have h₁ := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
      have h₂ : 0 < C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n :=
        Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
      rw [mul_assoc] at h₁
      omega
    have hdec₂ := hdec (he' := E.eW_le.trans 𝔫.toBoundaryParams.heMc)
      { D := outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le]
        D' := outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, E.eW_le]
        Y := ∅
        X := ∅
        Ω_subset := fun _ ↦ subset_rfl
        unitCube_subset := fun x hx ↦ absurd hx (notMem_empty x) } rfl
    have hbound := hdec₂.unitNormOn_boundarySites_le
      (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)) (by positivity) hδ
      (fun y h₁ h₂ ↦ h𝒳.sc_outerWalkSeq (hw := E.eW_le) hD.second.subset_of_nonempty_inter h₁ h₂)
        (eqOnBondsIn_toConfig_extend_restrict _ _ 1)
          (((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _).trans'
            (siteNbhd_mono subset_rfl hside))
    have hm₂ : C₃₇ * Real.exp (112 * κ - θ / 2 * C.M) * C.M * ς₃ ≤ ς₃ := by
      calc _ = C₃₇ * C.M * Real.exp (112 * κ - θ / 2 * C.M) * ς₃ := by ring
        _ ≤ ς₃ := mul_le_of_le_one_left hς₀ hroom
    exact {
      isFlowBase := hB₂.isFlowBase
      unitNorm_form_le := hB₂.unitNorm_form_le
      form_mem := fun b _ ↦ hmem b.1 b.2
      cutReference_eq := fun X' hX' _ b hb ↦ Label.AreSmallOld.cutReference_pairArguments hX' hb
      boundary_small := hdec₂.isSmallForm_collarBonds (by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
        (by positivity) (by linarith)
      exists_le := ⟨m, _, hB.isSourceBound, by positivity, fun x _ ↦ hbound x, by linarith⟩ }

end CoreLean.WilsonLoop

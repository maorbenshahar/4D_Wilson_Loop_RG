module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsBase
public import CoreLean.WilsonLoop.Core.MembershipMovesPair
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsLinks
public import CoreLean.WilsonLoop.Core.ThirdConfigPairsNumbers

/-!
# The first two links of the moves with the third field as the only input — Core,
`prop:membership-moves`

`Label.AreSmallOld.IsFirstOutputMap.hasMoveSources` forms the first two boundary fields and the
first configuration at a pair of the constructions.  Here the second configuration follows: with the
bounds of the two fields the number `ς` of `eq:second-smallness` is at most `2ς₃`, so that
`Mς ≤ ϑ₄` by the numbers of `prop:boundary-fields`, and the maps of the first two links may be
evaluated.  The result has the form in which
`Label.AreSmallOld.HasThirdAtPair.inside_of_moveSmallness` uses the first two links, and its only
hypothesis on a boundary field is `eq:boundary-field-condition` for the third one.

## Main statements

* `Label.AreSmallOld.HasMoveSources.chainSecondSize_le_two_mul_link`: `ς ≤ 2ς₃`.
* `Label.AreSmallOld.AreSecondConfigMaps.links_of_scale`: the second configuration and the first two
  links from the sources of the moves.
* `Label.AreSmallOld.AreSecondConfigMaps.exists_forms_firstTwoLinks`: the composition at a pair of
  the constructions of `𝔈_n(Y; θρ)`.

## References

* Core `prop:membership-moves`, `prop:boundary-fields`, `prop:second-configuration`,
  `eq:second-smallness`, `eq:first-link-smallness`, `eq:boundary-field-condition`,
  `lem:base-current`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid RetainedSmallField SequenceIndex SmallFieldBlocks Transports
open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {B : BoundaryFieldNumbers} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}

namespace Label.AreSmallOld

omit [NeZero N] [CompactSpace G.carrier] in
/-- **`ς ≤ 2ς₃`** (Core, the proof of `prop:boundary-fields`: "the number `ς` of
`eq:second-smallness` is at most `2ς₃`"): for sources of the moves (`HasMoveSources`) with the
radius `ρ_{0,n}` of the scale, the number `ς` with the actual suprema is at most twice the number
`ς₃` of the scale. -/
theorem HasMoveSources.chainSecondSize_le_two_mul_link {L : ℕ} {W : LocalisationWalkConstants L}
    (S : BoundaryScale B W C.M n) {χ₁ χ₂ χ₃ : Site C.size → ℝ}
    {J₁ J₂ J₃ : LinkArgument N C.toScales} {f : ℕ → ℝ} {ν₁ : ℝ}
    (hm : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ f ν₁) (hν₁ : ν₁ ≤ 6)
    (hf : f n = S.ρ n) :
    h𝒳.chainSecondSize hL 𝔫 ν Y₂ Y₃ Z J₂ J₃ S.t S.τ S.tΛ
      (B.C₂₄ * (C.M : ℝ) ^ 7 * S.ε + 32000 * B.B₈ * (C.M : ℝ) ^ 7 * S.ε) ≤ 2 * S.link := by
  refine (hm.chainSecondSize_le_add hν₁).trans ?_
  have hl : S.t + S.τ + S.tΛ + 2 * S.ρ n + (B.C₂₄ * (C.M : ℝ) ^ 7 * S.ε +
      32000 * B.B₈ * (C.M : ℝ) ^ 7 * S.ε) = S.link := by
    unfold BoundaryScale.link BoundaryFieldNumbers.link
    ring
  have hM := S.move.block
  have hε := S.move.boxes
  have hbox : 0 ≤ B.C₂₄ * (C.M : ℝ) ^ 7 * S.ε + 32000 * B.B₈ * (C.M : ℝ) ^ 7 * S.ε := by positivity
  rw [hf]
  linarith only [hl, hbox, S.move.radius, S.move.base, S.move.form, S.move.gauge]

variable {K : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {𝒬 : ThirdExistsNumbers} {c₉ B₈ : ℝ} {Zr : MinimiserCentre G C.toScales}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- **The second configuration and the first two links with the numbers of `prop:boundary-fields`**
(Core `prop:membership-moves`, `prop:boundary-fields`, "The second configuration and the sources of
the second link"): let the maps of the first two configurations have the numbers `𝒬` of
`lem:third-exists`, let the pair have the hypotheses of these configurations over the base, and let
the links with the data of the maps have the sources of the moves.  Then `prop:second-configuration`
applies at the number `ς` of `eq:second-smallness`, `Mς` is at most the threshold of the scale, and,
with the boxes at the pair (`IsFirstBoxes`), the first two links are links of the chain, with the
bounds of `𝒜°` and of the functions `E°`. -/
theorem AreSecondConfigMaps.links_of_scale {L : ℕ} {W : LocalisationWalkConstants L}
    (S : BoundaryScale B W C.M n) (hB₈ : (B.B₈ : ℝ) = B₈) (hC₂₄ : (B.C₂₄ : ℝ) = 𝒬.boxMove)
    {M₃ M₂ : LinkMaps N C.toScales G}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {v g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ 𝔄 A' : Form1 N C.size}
    {θ : Site C.size → ℝ} {V : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
    (hmaps : h𝒳.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Zr Z
      ℓ.supportPlus 𝔫.cubeTest.hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm S.t S.tΛ S.ε
      𝒬.mapRef (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) 𝒬.mapSize
      𝒬.flowConst 𝒬.linkConst (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) 𝒬.mapConst 𝒬.flowSmall
      𝒬.linkFlowSmall 𝒬.linkSmall 𝒬.diffConst 𝒬.holderConst M₃ M₂ h₀ v A₀ θ)
    (hQ : 𝒬.IsFor K 𝔫.cubeTest.hr 𝔫.cubeTest.hG 𝔫.cubeTest.eMc ν)
    (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃) (hn : 1 ≤ n) (hd : S.d ≤ 𝒬.mapSize)
    (hd' : S.d ≤ 𝒬.linkSmall) (hρn : S.ρ n ≤ 1 / 2048)
    (hp : h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Zr Zr 𝔫.cubeTest.hr c₉ B₈
      (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm S.τ S.ε V g₂ 𝔄 A' A)
    (hA : h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z 𝔫.cubeTest.hr c₉ B₈
      (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm S.t S.τ S.ε 𝒬.mapRef V 𝔄 A' A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s' sℝ : Set E} {F : E → Form1 N C.size}
    (hbase : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).IsChainBaseAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν s' sℝ
        Z.base F S.t S.τ) {x : E} (hx : x ∈ s') (hF : V.form = F x)
    {y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hy₃ : y₃ = M₃.firstField ℓ P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z V 𝔄 A.form₃)
    (hk₃ : k₃ = M₃.firstGauge h𝒳 hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ z V 𝔄 A.form₃)
    {J₁ J₂ J₃ : LinkArgument N C.toScales}
    (hJ₃ : J₃ = ℓ.firstLinkArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z V 𝔄 A.form₃)
    (hJ₂ : J₂ = ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₂ v A₀ θ V g₂ A y₃ k₃)
    {χ₁ χ₂ χ₃ : Site C.size → ℝ} {f : ℕ → ℝ} {ν₁ : ℝ}
    (hm : h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ f ν₁) (hν₁ : ν₁ ≤ 6)
    (hf : f n = S.ρ n) {ς : ℝ}
    (hς : ς = h𝒳.chainSecondSize hL 𝔫 ν Y₂ Y₃ Z J₂ J₃ S.t S.τ S.tΛ
      (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε)) :
    h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Z S.t S.τ S.tΛ
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) ς V g₂ 𝔄 A k₃ ∧
      C.M * ς ≤ S.d ∧
      ∀ {u : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {s₃ : ℝ},
        ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ z Z A.config
          (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) s₃ u →
        (∃ m, h𝒳.HasFirstTwoLinks hL 𝔫 ν Y₂ Y₃ Z (M₂.eval S.τ 𝒬.linkSmall J₂) (M₃.eval S.τ m J₃)
          𝔫.cubeTest.hr 𝔫.cubeTest.hG 𝒬.flowSmall 𝒬.linkFlowSmall 𝒬.linkSmall 𝒬.linkConst
          𝒬.flowConst 𝒬.diffConst 𝒬.holderConst) ∧
        h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z 𝒬.mapConst ς J₂
          (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z v A k₃)
          (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃) h₀ v) ∧
        ∀ b, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₃)).exponentSource J₃.exponent b ≤
            𝒬.mapConst * C.M * ς := by
  subst hy₃ hk₃ hJ₃ hJ₂ hς
  have hsize := hm.chainSecondSize_le_two_mul_link S hν₁ hf
  rw [hC₂₄, hB₈] at hsize
  have hMς := (mul_le_mul_of_nonneg_left hsize (zero_le_one.trans S.move.block)).trans
    S.second_link_small.2
  have hfn : ν₁ / 1368 * f n ≤ 1 / 2048 := by
    rw [hf]
    exact (mul_le_of_le_one_left S.move.radius (by linarith only [hν₁])).trans hρn
  have hA₂ := hp.isSecondArgument (tΛ := S.tΛ) (ϑ₂ := 𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε)
    (e₃ := 32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) hm rfl rfl rfl hbase hx hF hfn
  refine ⟨hA₂, hMς, fun hb ↦ ?_⟩
  exact hmaps.firstTwoLinks hQ hD hn hm.profile.rate (hB₈ ▸ B.B₈.coe_nonneg) S.move.boxes
    S.move.base S.move.gauge hA hA₂ (hMς.trans (le_min hd hd')) hb

/-- **The moves of `prop:membership-moves` with the third boundary field as the only input** (Core).
Let `q = (e^{ia₀𝔄}W₀, 𝐉)` be a pair of the constructions of the small set `𝔈_n(Y; θρ)` for the new
sequence over `U`, with `Y₃^∼ ⊆ Y`, where `U` and `W₀` form a base for the chain and the field `𝔄`
of the move satisfies `eq:move-condition` with `96L⁴σ ≤ ν₁`.  Let the numbers of
`prop:boundary-fields` be formed at the numbers `𝒬` of the maps of the first two configurations
(`MinimiserConstants.exists_boundary_fields_at`), and let the scale be below their thresholds.  Then
the pair has a representation `A'`, `F₁` and the current of its base has forms `F₀` on `Y₃`, such
that for the fields `𝐇₃`, `𝐇₂` of `def:chain-fields` formed with them, and for the first
configuration `𝔶₃`, `k₃` of the maps, at the arguments of the chain:

* if `𝐇'₁` satisfies `eq:boundary-field-condition` with `c_∂ν₁`, the links `J₃`, `J₂` of the chain
  have the sources of the moves;
* the hypotheses of the first and of the second configuration hold, the latter at the number `ς` of
  `eq:second-smallness`, with `Mς` at most the threshold of the scale;
* with the boxes at the pair, `J₃` and `J₂` give the first two links of the chain, and the bounds
  of `𝒜°` and `E°` hold.

This is the form in which `Label.AreSmallOld.HasThirdAtPair.inside_of_moveSmallness` uses them. -/
theorem AreSecondConfigMaps.exists_forms_firstTwoLinks [ConnectedSpace G.carrier]
    {W : LocalisationWalkConstants C.L} {a₁ c₁ c₂ c : ℝ}
    (H₁ : K.SuppliesFirstBoundary 𝔫.cubeTest.hr 𝔫.cubeTest.hG 𝔫.cubeTest.eMc c₉ B₈ W c₁ B.C₃ B.C₃₆)
    (H₂ : K.SuppliesSecondBoundaryAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W ν 𝔫.cubeTest.eMc B.C₂₄ a₁ c₂
      𝒬.mapConst B.K𝔟 B.C₃₇)
    (hB₈ : (B.B₈ : ℝ) = B₈) (hB₃ : 1 ≤ (B.C₃ : ℝ)) (hframe : 𝒬.mapConst ≤ B.frame)
    (hC₂₄ : (B.C₂₄ : ℝ) = 𝒬.boxMove)
    (hC₂₆ : 5125 * (N : ℝ) ≤ B.C₂₆)
    (h𝔫 : 𝔫.UsesMinimiserConstants K 𝔫.cubeTest.hr 𝔫.cubeTest.hG 𝔫.cubeTest.eMc)
    (heMc : 𝔫.cubeTest.eMc ≤ C.eM₂)
    {T : Finset (Site C.size)} (hn : 1 ≤ n) (hD : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hsub : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (hcol : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).HasCollar
      ((C.pi n ℓ.ord_le).unionSites Y₃))
    -- the numbers
    (S : BoundaryScale B W C.M n) {ρ : EvaluationRadii} {ν₁ σ : ℝ}
    (hS : S.IsMoveScale N ρ c (regAvgUniformConst G 𝔫.cubeTest.r) (B.C₃ * 𝒬.mapForm))
    (hcc₁ : c ≤ c₁) (hcc₂ : c ≤ c₂) (h16 : (C.M : ℝ) ^ 16 * S.ε ≤ c)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * S.ε ≤ c)
    (hb : S.b ≤ ν₁ / 1368) (hν₁ : 0 ≤ ν₁) (hν₁' : ν₁ ≤ 6)
    (hprof : HasMoveProfile C n ν.rate ρ.ρ₀) (hσ : 0 ≤ σ) (hσν : 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁)
    (hβ : ν.βd = 1 / 2) (hA : S.A.Supplies 𝔫.cubeTest.hG C.L)
    (hwalk₃ : S.A.IsWalkFor (h𝒳.chainNewSeq hL) n (200 * C.L) W.w)
    (hwalk₂ : S.A.IsWalkFor outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] n (200 * C.L) W.w)
    -- the centres and the base
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z S.t)
    (hZ₀ : 0 ≤ Z.bound) (hpol : Z.HasSmallPolydisc ν.a₀v a₁)
    (hz : ∀ X ∈ 𝒳, X ⊆ Y → 𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈
      (Kd.trivialRadius K.a₁v) Kd.B₆ S.ε (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base))
    (hU : SupportField.restrict _ Z.base ∈
      regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Y) 𝔫.cubeTest.hG S.t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s' sℝ : Set E} {F : E → Form1 N C.size}
    {KΛ : ℝ}
    (hbase : h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν Y₁ Y₂ Y₃ T s' sℝ Z.base F KΛ S.t S.τ)
    (hKΛ : KΛ * C.M * S.t ≤ S.tΛ) {x : E} (hx : x ∈ s') {V : FlowBase N C.toScales}
    {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hF : V.form = F x)
    (hV₃ : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsFlowBase
      𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr S.τ V)
    (hV₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsFlowBase
      𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr S.τ ⟨V.config, V.form, g₂⟩)
    -- the pair and the field of the move
    {Ps : PairSpaceParams N C G} (hPs : Ps.βd = ν.βd)
    {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
    {κ : ConstructionKind} {q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)} {𝔄 : Form1 N C.size}
    (hq : IsConstructionPair Ps D ρ 𝓚 o κ (h𝒳.chainNewSeq hL).Ω n ((C.pi n ℓ.ord_le).unionSites Y) q
      (SupportField.restrict _ Z.base) 𝔄)
    (hqs : HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω ρ κ n q (SupportField.restrict _ Z.base) 𝔄)
    (h𝓚 : 𝓚.HasRootCurrents Ps) (hρ : ρ.IsValidForBaseCurrent Ps.β C.L C.k)
    (hqV : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) q.toConfig
      (expMul (C.spacing 0 : ℂ) 𝔄 V.config))
    {ι : Type*} {f : ι → Form1 N C.size} {l : List ι}
    (h𝔄 : IsFactorField G ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X f l n
          (fun i ↦ σ * (1 / 2) ^ (n - i) * ρ.ρ₀ i) 𝔄)
    -- the maps of the first two configurations
    (hQ : 𝒬.IsFor K 𝔫.cubeTest.hr 𝔫.cubeTest.hG 𝔫.cubeTest.eMc ν)
    {M₃ M₂ : LinkMaps N C.toScales G}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
    (hmaps : h𝒳.AreSecondConfigMaps hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z
      ℓ.supportPlus 𝔫.cubeTest.hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm S.t S.tΛ S.ε
      𝒬.mapRef (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) 𝒬.mapSize
      𝒬.flowConst 𝒬.linkConst (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) 𝒬.mapConst 𝒬.flowSmall
      𝒬.linkFlowSmall 𝒬.linkSmall 𝒬.diffConst 𝒬.holderConst M₃ M₂ h₀ v A₀ θ)
    (hmap : h𝒳.IsFirstOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Zr Z ℓ.supportPlus
      𝔫.cubeTest.hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm S.t S.tΛ S.ε 𝒬.mapRef
      (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) 𝒬.mapSize 𝒬.flowConst
      𝒬.linkConst (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) 𝒬.mapConst M₃ h₀)
    (hcQ : c ≤ min 𝒬.mapRef (min 𝒬.mapSize 𝒬.linkSmall))
    (hχ₃ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₃) M₃.cutoff)
    (hχ₂ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₂) M₂.cutoff)
    -- the first two fields
    {hw₃ : W.w ≤ C.eM}
    {E₃ : ParameterFamilies newWalkSeq[h𝒳, hL, hw₃].toSeqDom 𝔫.cubeTest.hG C.eM n S.κ}
    (hE₃ : W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E₃) {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs₃ : CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      (Cubes.shrink 1 Y) s₃) {hw₂ : W.w ≤ 𝔫.toBoundaryParams.eMc}
    {E₂ : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw₂].toSeqDom
      𝔫.cubeTest.hG C.eM n S.κ}
    (hE₂ : W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E₂) {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs₂ : CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃)
      (Cubes.shrink 1 Y₃) s₂) :
    ∃ (A' : Form1 N C.size) (F₁ F₀ : SecondEntryForms N C.size),
      IsLayerPairRep C G Ps.βd Ps.Br (h𝒳.chainNewSeq hL).Ω n (ρ.scaledBounds Ps.β n) q
        (SupportField.restrict _ Z.base) A' F₁ ∧
      F₀.IsFormOf G (C.spacing 0 : ℂ)
        ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
        ((C.pi n ℓ.ord_le).unionSites Y₃)
        (fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG V.config b.1.1 b.1.2) ∧
      ∀ {fc : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {H H' H'' y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      H'' = h𝒳.firstField hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box Y s₃ E₃
        (q.frame (C.spacing 0) F₁ ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))) →
      y₃ = M₃.firstField ℓ P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box V 𝔄 H'' →
      k₃ = M₃.firstGauge h𝒳 hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ 𝒵.box V 𝔄 H'' →
      ∀ {A : ℓ.ChainArguments N},
      A = h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵
        (expMul (C.spacing 0 : ℂ) 𝔄 V.config) fc H H' H'' →
      H' = h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E₂ A.cutReference A.config
        (V.pairFrame y₃ k₃ (V.movedForms 𝔫.cubeTest.hG ((SupportField.restrict (h𝒳.firstSetting
          𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig y₃
            F₀
            ((C.pi n ℓ.ord_le).unionSites Y₃))) →
      ∀ {χ₁ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales},
      J₃ = ℓ.firstLinkArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box V 𝔄 A.form₃ →
      J₂ = ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box Y₂ v A₀ θ V g₂ A y₃ k₃ →
      h𝒳.BoundaryProfile hL 𝔫 ν ρ.ρ₀ ν₁ Y₁
        (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁))
        ((SupportField.restrict (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₁)).X Z.base).extend 1).toConfig χ₁ J₁.outer →
      ∀ {ς : ℝ}, ς = h𝒳.chainSecondSize hL 𝔫 ν Y₂ Y₃ Z J₂ J₃ S.t S.τ S.tΛ
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) →
      h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ M₂.cutoff M₃.cutoff J₁ J₂ J₃ ρ.ρ₀ ν₁ ∧
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ 𝒵.box Zr Z 𝔫.cubeTest.hr c₉ B₈
        (Kd.trivialRadius K.a₁v) Kd.B₆ 𝒬.mapForm S.t S.τ S.ε 𝒬.mapRef V 𝔄 A' A ∧
      h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ 𝒵.box Zr Z S.t S.τ S.tΛ
        (𝒬.boxMove * (C.M : ℝ) ^ 7 * S.ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * S.ε) ς V g₂ 𝔄 A k₃ ∧
      C.M * ς ≤ S.d ∧
      ∀ {u : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)} {s₃ : ℝ},
        ℓ.IsFirstBoxes P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y₃ 𝒵.box Z A.config
          (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) s₃ u →
        (∃ m, h𝒳.HasFirstTwoLinks hL 𝔫 ν Y₂ Y₃ Z (M₂.eval S.τ 𝒬.linkSmall J₂) (M₃.eval S.τ m J₃)
          𝔫.cubeTest.hr 𝔫.cubeTest.hG 𝒬.flowSmall 𝒬.linkFlowSmall 𝒬.linkSmall 𝒬.linkConst
          𝒬.flowConst 𝒬.diffConst 𝒬.holderConst) ∧
        h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z 𝒬.mapConst ς J₂
          (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵.box v A k₃)
          (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃) h₀ v) ∧
        ∀ b, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₃)).exponentSource J₃.exponent b ≤
            𝒬.mapConst * C.M * ς := by
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₃ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hsub
  obtain ⟨A', F₁, hrep⟩ := hqs.1
  obtain ⟨F₀, hF₀, hs₀⟩ := hq.exists_forms (hG := 𝔫.cubeTest.hG) hqs h𝓚 hρ hqV hYY ℓ.ord_le
  rw [hPs] at hs₀
  rw [← hC₂₄] at hmap
  refine ⟨A', F₁, F₀, hrep, hF₀, ?_⟩
  intro fc H H' H'' y₃ k₃ hH₃ hy₃ hk₃ A hArg hH₂ χ₁ J₁ J₂ J₃ hJ₃ hJ₂ third ς hς
  have hcQ₁ := hcQ.trans (min_le_left _ _)
  have hcQ₂ := hcQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcQ₃ := hcQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hp, hA₁, -, hm⟩ := IsFirstOutputMap.hasMoveSources H₁ H₂ hB₈ hB₃
    (zero_le_one.trans hQ.one_le_mapConst) hframe hC₂₆ h𝔫 heMc hD hY hsub hcol S
    hQ.one_le_mapForm hS hcc₁ hcc₂ h16 h5 hb hν₁ hν₁' hprof hσ hσν hβ hA hwalk₃ hwalk₂ hZ hZ₀
    hpol hz hU hbase hKΛ hx hF hV₃ hV₂ hF₀ hs₀ hPs hrep hqV h𝔄 hmap hcQ₁ hcQ₂ hE₃ hs₃ hE₂ hs₂ hH₃
    hy₃ hk₃ hArg hH₂
  have hm := hm (χ₁ := χ₁) (J₁ := J₁) (J₂ := J₂) (J₃ := J₃) hχ₃ hχ₂ (by rw [hJ₃]; rfl)
    (by rw [hJ₃]; rfl) (by rw [hJ₂]; rfl) third
  have hform : A.form₃ = H'' := by rw [hArg]; rfl
  exact ⟨hm, hA₁, hmaps.links_of_scale S hB₈ hC₂₄ hQ hD hn (hS.scale_le.trans hcQ₂)
    (hS.scale_le.trans hcQ₃) (by rw [hS.radii]; exact hS.radius_le) hp hA₁ hbase.first hx hF
    (hform ▸ hy₃) (hform ▸ hk₃) hJ₃ hJ₂ hm hν₁' (by rw [hS.radii]) hς⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop

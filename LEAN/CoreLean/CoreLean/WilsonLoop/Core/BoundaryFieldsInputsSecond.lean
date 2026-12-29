module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPair
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsFrame
public import CoreLean.WilsonLoop.Core.LinkRepairNumbers

/-!
# The second field near the boundary, at the pairs of the moves

`MinimiserConstants.SuppliesSecondBoundary` is the second conclusion of `prop:boundary-fields`
(Core).  Here its hypotheses are derived from the data of `prop:membership-moves`: the pair of the
first two configurations (`Label.AreSmallOld.IsMovePair`), a base for the chain
(`Label.AreSmallOld.IsChainBase`), a factor field as the field `𝔄` of the move, the conclusions of
the first field for `𝐇₃`, and the divergence form of the current of the base (`lem:base-current`).
The hypothesis of the second conclusion that the function of the field is defined in the frame of
the first configuration is `lem:first-frame-admissible`(iii), which
`Label.AreSmallOld.IsFirstOutput.isCubeFieldDefined_second` proves from
`lem:argument-admissible`(ii); the latter stays a hypothesis, `ArgumentNumbers.Supplies`.

## Main statements

* `Label.AreSmallOld.IsFirstOutput.isCubeFieldDefined_of_scale`: the function of the second field is
  defined at the first configuration, with the numbers of the scale.
* `MinimiserConstants.SuppliesSecondBoundary.of_isMovePair`: the first configuration exists at the
  pair, the second field is defined in its frame, its constraint field is small, and it has
  `eq:boundary-field-condition`.

## References

* Core `prop:boundary-fields`, `prop:membership-moves`, `lem:boundary-field-second`,
  `lem:first-frame-admissible`, `lem:argument-admissible`, `def:chain-base`, `lem:base-current`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks Transports
open scoped Label

variable {L N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A frame of a box with a larger constant. -/
theorem IsBoxFrame.mono_const {S : Scales} {n : ℕ} {β t t' : ℝ} {Λ : Finset (Site S.size)}
    {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}
    (h : IsBoxFrame S G n β t Λ U v A) (ht : t ≤ t') : IsBoxFrame S G n β t' Λ U v A :=
  { h with
    norm_le := fun b hb ↦ (h.norm_le b hb).trans ht
    unitNorm_le := fun x hx ↦ (h.unitNorm_le x hx).trans ht
    gradIncrement_le := fun x z γ hx hz hγ hd ↦
      (h.gradIncrement_le x z γ hx hz hγ hd).trans (by gcongr) }

omit [NeZero N] in
/-- **`eq:boundary-field-condition` makes the field small on the collar** (Core,
`prop:membership-moves`), for a sequence whose layers near the boundary have a scale of at most `n`
and numbers `ρ_{0,i} ≤ c`, `i ≤ n`, and `b ≤ 1`. -/
theorem LocalisedSetting.IsBoundarySmall.isSmallForm_collarBonds_of_sc_le {S : Scales}
    {e e' f f' R R' T T' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
    {𝔖 : LocalisedSetting he R he' R'} {𝔗 : LocalisedSetting hf T hf' T'} {β b c : ℝ}
    {U : Config N S.size} {H : Form1 N S.size} {Y : Finset (Site S.size)} {d n : ℕ} {ρ₀ : ℕ → ℝ}
    (h : 𝔗.IsBoundarySmall β U H Y d n b ρ₀) (hd : 6 * S.L ^ e' * S.L ^ n ≤ d)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hn : ∀ y, 𝔗.D.toDomSeq.sc y ≤ n) (hρ₀ : ∀ i ≤ n, 0 ≤ ρ₀ i)
    (hc : ∀ i ≤ n, ρ₀ i ≤ c) : S.IsSmallForm (𝔖.collarBonds n Y) c H :=
  isSmallForm_collarBonds_of_unitNorm_le (fun _ ↦ S.spacing_monotone (Nat.zero_le _)) hd
    fun y h₁ h₂ ↦ (le_add_of_nonneg_right unitHolder_nonneg).trans <| (h y h₁ h₂).trans <|
      (mul_le_of_le_one_left (hρ₀ _ (hn y)) ((mul_le_of_le_one_left (by positivity) hb.2).trans
        (pow_le_one₀ (by norm_num) (by norm_num)))).trans (hc _ (hn y))

variable [ConnectedSpace G.carrier] {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **`τ₀ ≤ 1/2048`** for the numbers of `prop:boundary-fields` (Core), if the scale is at most
`c₂₆ = (512L²√N)⁻¹` of `lem:first-frame-admissible`. -/
theorem BoundaryScale.form_le_of_frame {B : BoundaryFieldNumbers}
    {W : LocalisationWalkConstants L} {M : ℝ} {n L' : ℕ} (S : BoundaryScale B W M n)
    (hL : 28 ≤ L') (hd : 512 * (L' : ℝ) ^ 2 * Real.sqrt N * S.d ≤ 1) : S.τ ≤ 1 / 2048 := by
  have hL' : (28 : ℝ) ≤ L' := by exact_mod_cast hL
  have hN : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hl : 0 ≤ S.link := S.move.base.trans S.le_link.1
  have hτd : S.τ ≤ S.d := by
    have h₁ := le_mul_of_one_le_left (mul_nonneg zero_le_two hl) S.move.block
    linarith only [h₁, hl, S.le_link.2.1, S.second_link_small.2]
  have h : 2048 * S.d ≤ 512 * (L' : ℝ) ^ 2 * Real.sqrt N * S.d := by
    refine mul_le_mul_of_nonneg_right ?_ (S.move.form.trans hτd)
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  linarith

/-- **The function of the second field is defined at the first configuration, with the numbers of
`prop:boundary-fields`** (Core `lem:first-frame-admissible`(iii)): let `U` be a reference field with
the constant `t` of the scale, let the first configuration have the constant `K₁` and the number
`ς₃`, and let the forms `F₀` of the current of the base have the bounds of (E4) for the small set
(`lem:base-current`(ii)).  Then the function is defined at the frame of the first configuration, for
all parameters which live on the cubes of `Y₃⁻`.  The coefficient `C₂₆` is `5125N`, and
`c₂₆ = (512L²√N)⁻¹`. -/
theorem Label.AreSmallOld.IsFirstOutput.isCubeFieldDefined_of_scale
    {W : LocalisationWalkConstants L} {ν : FlowNumbers} {B : BoundaryFieldNumbers} {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (hframe : K₁ ≤ B.frame) (hC₂₆ : 5125 * (N : ℝ) ≤ B.C₂₆) {C : CubeSystem}
    {𝔫 : StageNumbers C G} (hCL : C.L = L) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Wp : Finset (Site C.size)}
    (hY₃ : Cubes.IsUnionOfComponents 𝒳 Y₃) (S : BoundaryScale B W C.M n)
    (hd' : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * S.d ≤ 1)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
    {Z : ℓ.ChainCentre G} (hU : IsReferenceField (h𝒳.firstSetting
      𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)) 𝔫.cubeTest.hG S.t
        (SupportField.restrict _ Z.base))
    {Cfl Cl e ϑ : ℝ} {V : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hout : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K₁ ϑ S.τ S.link V 𝔄 A h₀ y₃ k₃)
    (hρ₀ : ∀ i ≤ n, S.ρ i ≤ S.ρ n) (hA : S.A.Supplies hG C.L)
    (hwalk : S.A.IsWalkFor outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] n (200 * L) W.w)
    (hβ : 1 / 2 ≤ ν.βd) (hβ' : ν.βd < 1) {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ)
      ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
      ((C.pi n ℓ.ord_le).unionSites Y₃)
      fun b ↦ current (C.spacing 0 : ℂ) hG V.config b.1.1 b.1.2)
    (hs₀ : ∀ m ≤ n, F₀.IsOfSizeOn
      ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
      ((C.pi n ℓ.ord_le).unionSites Y₃)
      (layerOf (h𝒳.chainNewSeq hL).Ω n ((C.pi n ℓ.ord_le).unionSites Y₃) m) m ν.βd (S.ρ m))
    {hw : W.w ≤ 𝔫.toBoundaryParams.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n S.κ}
    (hE : W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E) {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃)
      (Cubes.shrink 1 Y₃) s₂) :
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (V.pairFrame y₃ k₃ (V.movedForms hG
        ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig y₃ F₀
            ((C.pi n ℓ.ord_le).unionSites Y₃))) (Cubes.shrink 1 Y₃) := by
  have hlink : 0 ≤ S.link := S.move.base.trans S.le_link.1
  have hρn₀ := S.move.radius
  have hνς : K₁ * S.link ≤ B.frame * S.link := by gcongr
  obtain ⟨h₁, -, h₃⟩ := S.first_frame_small hνς hνς le_rfl
  have hν₀ : 0 ≤ K₁ * S.link := by positivity
  have hUU := (SupportField.eqOnBondsIn_toConfig_extend_restrict
    ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base 1).trans
      ((SupportField.eqOnBondsIn_toConfig_extend_restrict _ Z.base 1).mono
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).Y_subset_X).symm
  have hγ := S.nonneg n le_rfl
  have hsm : S.A.IsSmall C.L (200 * L) W.w (min W.cE (1 / 48)) (W.c₁₂ * Real.exp (-(112 * S.κ)))
      S.t (16 * (S.τ + K₁ * S.link)) (S.ρ n + B.C₂₆ * (K₁ * S.link)) := by
    rw [hCL]
    exact h₃
  have hs₀' : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) ((SupportField.restrict (h𝒳.firstSetting
      𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig
        ((C.pi n ℓ.ord_le).unionSites Y₃) ν.βd (S.ρ n) :=
    (SecondEntryForms.isOfUnitSizeOn_iff_forall_layerOf (n := n) (by linarith)
      (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ])).2 fun m hm ↦
        (SecondEntryForms.IsOfSizeOn.congr hUU (hm.trans ℓ.ord_le) (hs₀ m hm)).mono_const
          (hρ₀ m hm)
  have hαs : 5 * (K₁ * S.link + S.τ) ≤ 16 * (S.τ + K₁ * S.link) := by linarith [S.move.form]
  exact hout.isCubeFieldDefined_second hY₃
    hU hA (by linarith) (by linarith)
    (S.A.admitsArguments_of_isSupplied hE hwalk (mul_pos W.c₁₂_pos (Real.exp_pos _)) hβ hβ'
      S.move.base (by positivity) (hsm.mono hαs (by gcongr)))
    ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hd')
    (SecondEntryForms.IsFormOf.congr hUU hF₀)
    hs₀' hs

/-- **The first configuration and the second field near the boundary, at a pair of the moves**
(Core, `prop:boundary-fields`, "The number `ς_3`" and "The second field").  Let the pair have the
data of the first two configurations (`IsMovePair`) over a base for the chain (`IsChainBase`), let
the field `𝔄` of the move be a factor field, and let `𝐇₃` have the conclusions of the first field
(`SuppliesFirstBoundary.of_explicitConditions`).  Let the forms `F₀` of the current of the base have
the bounds of (E4) for the small set (`lem:base-current`(ii), `HasBaseCurrentConditions`).  Then the
first configuration exists, with a field `𝔶₃` and a transformation `k₃`; in its frame, with the
forms of the current of `W₃ = e^{ia₀𝔶₃}W₀`, the function of the second field is defined for all
parameters which live on the cubes of `Y₃⁻`, its constraint field is small, and
`𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` satisfies `eq:boundary-field-condition` near the boundary of `Y₂`.

The coefficient `C₂₆` of `lem:first-frame-admissible` is `5125N`, and `c₂₆ = (512L²√N)⁻¹`. -/
theorem MinimiserConstants.SuppliesSecondBoundary.of_isMovePair
    {W : LocalisationWalkConstants L} {ν : FlowNumbers} {Kd : BackgroundFieldNumbers}
    {c₉ B₈ C₂₄ Cfl Cl a a₁ c C₃ K₁ K𝔟 C₃₇ : ℝ}
    (H : K.SuppliesSecondBoundary hr hG W ν Kd eMc c₉ B₈ C₂₄ Cfl Cl a a₁ c C₃ K₁ K𝔟 C₃₇)
    {B : BoundaryFieldNumbers} (hB₈ : (B.B₈ : ℝ) = B₈) (hC₂₄ : (B.C₂₄ : ℝ) = C₂₄)
    (hK𝔟 : (B.K𝔟 : ℝ) = K𝔟) (hC₃₇ : (B.C₃₇ : ℝ) = C₃₇) (hK₁ : 0 ≤ K₁) (hframe : K₁ ≤ B.frame)
    (hC₂₆ : 5125 * (N : ℝ) ≤ B.C₂₆) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (heMc : eMc ≤ C.eM₂)
    {𝔱 : RetainedGauge.TransportRule} (h𝔱 : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱)
    {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
    {Y₃ Y₂ Y₁ : Finset (C.pi n ℓ.ord_le).Idx} {Wp T : Finset (Site C.size)} (hn : 1 ≤ n)
    (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃)
    (hcol : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).HasCollar
      ((C.pi n ℓ.ord_le).unionSites Y₃))
    (S : BoundaryScale B W C.M n) (hd : S.d ≤ c)
    (hd' : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * S.d ≤ 1) (hε : 0 < S.ε)
    (h16 : (C.M : ℝ) ^ 16 * S.ε ≤ c) (h5 : (C.M : ℝ) ^ 5 * C.R n * S.ε ≤ c)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr Zr₂ : MinimiserCentre G C.toScales}
    {Z : ℓ.ChainCentre G}
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z S.t)
    (hZr : Zr.bound * Zr.radius ≤ a) (hZ₀ : 0 ≤ Z.bound) (hpol : Z.HasSmallPolydisc ν.a₀v a₁)
    {V : FlowBase N C.toScales} {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {𝔄 A' : Form1 N C.size} {A : ℓ.ChainArguments N}
    (hp : h𝒳.IsMovePair hL 𝔫 ν Y₂ Y₃ Z R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Zr Zr₂ hr c₉ B₈
      (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ S.τ S.ε V g₀ 𝔄 A' A)
    (href : ∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
        (C.complexAverages A.config n) n b.1 b.2)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {s sℝ : Set E'}
    {F : E' → Form1 N C.size} {KΛ : ℝ}
    (hbase : h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν Y₁ Y₂ Y₃ T s sℝ Z.base F KΛ S.t S.τ)
    (hKΛ : KΛ * C.M * S.t ≤ S.tΛ) {x : E'} (hx : x ∈ s) (hF : V.form = F x)
    {ι : Type*} {f : ι → Form1 N C.size} {l : List ι} {U : Config N C.size} {ρ' : ℕ → ℝ}
    (h𝔄 : IsFactorField G U (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).X f l n ρ' 𝔄) (hρ' : ρ' n ≤ 1 / 2048)
    {β₃ : ℝ} (hH₃ : ∀ μ y, A.form₃ μ y ∈ G.lieC)
    (hbd : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundarySmall β₃ Z.base.toConfig A.form₃
        ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ eMc * C.L ^ n)) n S.b S.ρ)
    (hsrc : h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 A.form₃ (2 * S.ρ n))
    (hρ₀ : ∀ i ≤ n, S.ρ i ≤ S.ρ n) (hρn : S.ρ n ≤ 1 / 2048)
    (hA : S.A.Supplies hG C.L)
    (hwalk : S.A.IsWalkFor outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] n (200 * L) W.w)
    (hβ : 1 / 2 ≤ ν.βd) (hβ' : ν.βd < 1) {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ)
      ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
      ((C.pi n ℓ.ord_le).unionSites Y₃)
      fun b ↦ current (C.spacing 0 : ℂ) hG V.config b.1.1 b.1.2)
    (hs₀ : ∀ m ≤ n, F₀.IsOfSizeOn
      ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
      ((C.pi n ℓ.ord_le).unionSites Y₃)
      (layerOf (h𝒳.chainNewSeq hL).Ω n ((C.pi n ℓ.ord_le).unionSites Y₃) m) m ν.βd (S.ρ m)) :
    ∃ h₀ y₃ k₃, h𝒳.IsFirstOutput hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ Y₂ z Zr Z Wp Cfl Cl
      (6400 * B₈ * (C.M : ℝ) ^ 7 * S.ε) K₁ (C₂₄ * (C.M : ℝ) ^ 7 * S.ε) S.τ S.link V 𝔄 A h₀ y₃ k₃ ∧
    ∀ {hw : W.w ≤ 𝔫.toBoundaryParams.eMc}
      {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n S.κ},
    W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E →
    ∀ {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ},
    CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃)
      (Cubes.shrink 1 Y₃) s₂ →
    ∀ {Φ : PairFrame N C.size}, Φ = V.pairFrame y₃ k₃ (V.movedForms hG
      ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig y₃ F₀
          ((C.pi n ℓ.ord_le).unionSites Y₃)) →
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ Φ (Cubes.shrink 1 Y₃) ∧
    outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ Φ 16
      (h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw A.cutReference A.config Φ.pairConfig) ∧
    ∀ {e' R' : ℕ} {he' : e' ≤ C.mT}
      (D : LocalisedSetting (hw.trans 𝔫.toBoundaryParams.heMc)
        (27 * C.L ^ (𝔫.toBoundaryParams.eMc - W.w)) he' R'),
    D.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] →
    D.IsBoundarySmall E.β Z.base.toConfig
      (AdF1 k₃⁻¹ (h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E A.cutReference A.config Φ))
      ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n
        S.b S.ρ := by
  have hτ := S.form_le_of_frame hL hd'
  have hd₇ : 6 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n ≤ 7 * (C.L ^ eMc * C.L ^ n) := by
    rw [show 𝔫.toBoundaryParams.eMc = eMc from h𝔫.eMc_eq, mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  obtain ⟨h₀, y₃, k₃, hout, H'⟩ := H hB₈ hC₂₄ hK𝔟 hC₃₇ h𝔫 heMc 𝔱 h𝔱 hn hD hcol S hd hε h16 h5 hZ
    hZr hZ₀ hpol (β := (1 + ν.βd) / 2) hp.isFlowBase₃ (hF ▸ hbase.first.isSmallForm hτ hx)
    (h𝔄.isSmallForm hρ')
    (hbd.isSmallForm_collarBonds_of_sc_le hd₇ S.hb
      (h𝒳.sc_le_of_Ω_subset hL (D := h𝒳.chainNewSeq hL) fun _ ↦ subset_rfl) S.nonneg
      fun i hi ↦ (hρ₀ i hi).trans hρn)
    hp.fluctuation_mem hH₃ hp.move_mem hp.config_eq hp.config_eq_move hp.isBoxArgument
    hp.boxField_eq (fun X hX hXY ↦ by
      obtain rfl := h𝔫.r_eq
      exact hp.isBoxArgument.outer_eq hX hXY)
    (fun X hX hXY ↦ by
      obtain ⟨tΛ, ht, v, A₀, h⟩ := hbase.boxes X hX hXY
      exact ⟨v, A₀, h.mono_const (ht.trans hKΛ)⟩) href hsrc
  refine ⟨h₀, y₃, k₃, hout, fun {hw E} hE {s₂} hs {Φ} hΦ ↦ ?_⟩
  subst hΦ
  have hdef := hout.isCubeFieldDefined_of_scale hK₁ hframe hC₂₆ h𝔫.L_eq
    hD.first.subset_of_nonempty_inter S hd' hbase.first.reference hρ₀ hA hwalk hβ hβ' hF₀ hs₀ hE hs
  exact ⟨hdef, H' hE _ s₂ hdef⟩

end CoreLean.WilsonLoop

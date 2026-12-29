module

public import CoreLean.WilsonLoop.Core.BodyConfigsAtRealPair
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterAtRealFields

/-!
# The conditions of the Wilson tail on the arguments of a real pair

`lem:component-hypotheses`(ii) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) is proved at the
real pairs whose arguments satisfy `Label.AreSmallOld.IsWilsonTailArgumentAt`: the hypotheses of
`prop:first-configuration` and `prop:second-configuration` with the transformation `k₃` of the first
configuration, a small form `𝐇₁` with values in `𝔤`, and that `c₁` is defined.  Here this property
is proved for the fields of the chain of the body.  What is asked of the pair is a base for the two
links (`Label.AreSmallOld.IsRealFirstBase`, `Label.AreSmallOld.IsRealSecondBase`), that `𝐇₂` and
`𝐇₁` have their values in `𝔤`, and that `c₁` is defined.

## Main definitions

* `Label.HasRealThirdForm`: the field `𝐇₁` has its values in `𝔤`.

## Main statements

* `LocalisationWalkConstants.eventually_boundaryRoom_le`: `eq:boundary-room-second` for `M` large.
* `MinimiserConstants.exists_areBodyConfigsReal_of_isRealFirstBase` supplies both real minimisers
  before the size of `𝐇₁` is known.
* `MinimiserConstants.exists_isWilsonTailArgumentAt`: `IsWilsonTailArgumentAt` for the couplings up
  to `γ₀`, at every order of every admissible system.
* `MinimiserConstants.exists_hasWilsonBodyOuterBound_of_isRealFirstBase`: the bound of `ω'_T`
  (`prop:lumped-real`) without a hypothesis `IsWilsonTailArgumentAt`.

## Implementation notes

* **The order of the constants.**  The numbers are chosen as follows, each after those before it.
  1. From `G`, `r_G` and `L`: the numbers `A` of `lem:argument-admissible`, and the bound `aᵥ` of
     the numbers of the centres.
  2. The numbers of `thm:minimiser`, `prop:free-data`, `prop:box-pair`, `lem:collar-flow` and
     `lem:chain-link`, and from them `ϑ₁`, `C'₃` and `K₁` of the first configuration and `C₂₉` of
     its regularity.
  3. The numbers `W` of the walks, which contain `C₁₉` and `δ₅`, the bound `κ₀` of `κ₁`, and the
     size `c_E` of the arguments of the families; then `C₃₇`, from `K₁`, `C₁₉` and `δ₅`.
  4. `a_⋆` and the bound `c` of the Wilson tail, and then the bound `c₀` of `Mς`.
  5. The block size `M`, with `C₃₇Me^{112κ₁ - δ₅M} ≤ 1` (`eq:boundary-room-second`).
  6. `γ₀`, which makes the powers of `M` times `ε = ĝ_n^{1/2}` small.
* **The number `ς`.**  The number `ς₃` of the first link bounds the constants `t`, `t_Λ` of the
  reference field, the sizes of the base and of the arguments, and a multiple of `M⁷ε`.  The second
  link has `ς = 2ς₃`, by `lem:boundary-field-second`.
* **The size of `𝐇₁`** follows from its decay, which uses that the first two configurations are real
  (`AdmissibleConstants.eventually_spacing_mul_norm_bodyThirdField_le`).  Their reality follows from
  `exists_areBodyConfigsReal_of_isRealFirstBase`. The map used to prove reality can differ from
  that of the Wilson tail. The latter is used with `exists_isArgument_of_isBodyFirstMap`.

## References

* Core, `lem:component-hypotheses`(ii), `lem:argument-admissible`, `prop:first-configuration`,
  `prop:second-configuration`, `lem:boundary-field-second`, `eq:boundary-room-second`,
  `prop:lumped-real`, `def:chain-base`, `def:chain-fields`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField

open scoped Label

variable {N : ℕ} {G : GaugeGroup N}

/-- **The field `𝐇₁` of the body has its values in `𝔤`** (Core, `def:chain-fields`: the fields are
real at real parameters), on the bonds of `𝖻_X ∖ X^{∼1}`, where `lem:wilson-tail` reads it.

As for `𝐇₂` (`Label.HasRealSecondForm`) this is a hypothesis for the fields of the chain; in the
Core it holds at a real pair for real parameters, by the reality of the walk families
(`lem:real-walk-families`).  It holds for `𝐇₁ = 0`. -/
def Label.HasRealThirdForm (G : GaugeGroup N) {C : CubeSystem} {n : ℕ} (ℓ : Label C n)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (H₁ : Form1 N C.size) : Prop :=
  ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1), H₁ b.1 b.2 ∈ G.lie

/-- **The room at the boundary of the second link** (Core, `eq:boundary-room-second`): for every
number `D` and every bound `κ₀` of `κ₁`, `D M e^{112κ₁ - δ₅M} ≤ 1` if the block size `M` is
large. -/
theorem LocalisationWalkConstants.eventually_boundaryRoom_le {L : ℕ}
    (W : LocalisationWalkConstants L) {D : ℝ} (hD : 0 ≤ D) (κ₀ : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ κ ≤ κ₀, D * M * Real.exp (112 * κ - W.rates.δ₅ * M) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 W.rates.δ₅ W.rates.δ₅_pos).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D * Real.exp (112 * κ₀))
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds one_pos)] with M hM κ hκ
  simp only [Function.comp_apply, Real.rpow_one] at hM
  calc D * M * Real.exp (112 * κ - W.rates.δ₅ * M)
      ≤ D * M * Real.exp (112 * κ₀ - W.rates.δ₅ * M) := by gcongr
    _ = D * Real.exp (112 * κ₀) * (M * Real.exp (-W.rates.δ₅ * M)) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
    _ ≤ 1 := hM

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

/-- **The conditions of the Wilson tail on the arguments of a real pair** (Core,
`lem:component-hypotheses`(ii)), for the couplings up to `γ₀`, at every order of every admissible
system.  See the module docstring for the order of the constants.

Let the fields of the chain of the body be defined at a pair with the gauge field `F`
(`Label.AreSmallOld.AreRealBodyFields`), the second one in the frame `(F₃, 0, 0, J(F₃); 1)` of the
first configuration, which is regular with the constant `C₂₉ς`, and let `C₃₇Me^{112κ₁ - δ₅M} ≤ 1`.
Let the pair have a real base for the two links, with `Mς ≤ c₀`.  If

* `𝐇₂` and `𝐇₁` have their values in `𝔤` (`Label.HasRealSecondForm`, `Label.HasRealThirdForm`),
* `c₁` is defined at the pair (`Label.AreSmallOld.IsBodyConfigDefined`, in the Core by
  `prop:membership-operation`),

then `Label.AreSmallOld.IsWilsonTailArgumentAt` holds with the number `c`, for every function `k₃`
with the property `Label.AreSmallOld.IsBodyFirstMap`.  The base is asked with numbers `ϑ₂` and `D₃`
which serve for this function and for that of
`Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument`. -/
theorem exists_isWilsonTailArgumentAt [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL₀ : 0 < L) {A : ArgumentNumbers} (hA : A.Supplies hG L) :
    ∃ aᵥ₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
    ∀ (W : LocalisationWalkConstants L) (κ₀ : ℝ) {cE ϑ₁ C₃ K₁ C₂₉ : ℝ}, 0 < cE → 0 < ϑ₁ →
      1 ≤ K₁ → 1 ≤ C₂₉ →
    ∃ ϑ₂ > (0 : ℝ), ∃ D₃ : ℝ, ∃ C₃₇ ≥ (0 : ℝ), ∀ {c : ℝ}, 0 < c → ∃ c₀ > (0 : ℝ),
    ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      2 ≤ W.rates.δ₅ * S.M →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳},
    ∀ {κ γ : ℝ} {𝒟 : Label.FieldDomains S.toCubeSystem}
    {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}, κ ≤ κ₀ →
      C₃₇ * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 → E.IsSupplied W γ →
      E.outer.IsPairFunction → E.AdmitsSmallArguments A cE →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {aᵥ εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales} {U₀ : GField G S.size}
      {y₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Form1 N S.size}
      {k₃ : FlowBase N S.toScales → Form1 N S.size → Form1 N S.size → Site S.size →
        (Matrix (Fin N) (Fin N) ℂ)ˣ}, aᵥ ≤ aᵥ₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
      h𝒳.IsBodyFirstMap hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) ν X 𝒵 f Zr hr c₉ B₈ C₂₄
        (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ K₁ t √(ĝ n) ϑ₁ y₃ k₃ →
    -- the pair, the fields of the chain and the first configuration
    ∀ {𝔓 : PairFrame N S.size} {τ : ℓ.ChainParameters} {𝔣 : Label.ChainFrames N S.size}
      {F F₃ : GField G S.size} {ς : ℝ},
      h𝒳.AreRealBodyFields hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 F →
      CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)) τ.s₂ →
      𝔣.first = .ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig) →
      SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
          𝔫.cubeTest.hG (C₂₉ * ς) →
    ∀ {H₁ H₂ H₃ : Form1 N S.size},
      H₁ = h𝒳.bodyThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
      H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
      H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
    -- the base of the pair
    ∀ {β τ₀ m : ℝ} {B : FlowBase N S.toScales} {𝔄 A' : Form1 N S.size}
      {g₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ ϑ₂ D₃ t
        √(ĝ n) ς F.toConfig H₃ β tΛ τ₀ m B 𝔄 A' → S.M * ς ≤ c₀ →
      h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
    -- the reality of the fields, and `c₁`
      ℓ.HasRealSecondForm G X H₂ → ℓ.HasRealThirdForm G X H₁ →
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ →
      h𝒳.IsWilsonTailArgumentAt hL 𝔫 R (X := X) 𝒵 f K Kd ν c₉ B₈ hr C₂₄ C₃ ϑ₁ c √(ĝ n) t tΛ
        Zr Zr₂ k₃ F.toConfig H₁ H₂ H₃ := by
  obtain ⟨a₁, ha₁, Harg⟩ := exists_isArgument_of_isBodyFirstMap (G := G) hr hG hA
  obtain ⟨a₂, ha₂, Hconf⟩ := exists_areBodyConfigsReal_of_isRealFirstBase (G := G) hr hG hL₀ hA
  refine ⟨min a₁ a₂, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hc₁₄ hC₂₄ hbox hfl hl W κ₀ cE ϑ₁ C₃ K₁ C₂₉ hcE hϑ₁ hK₁ hC₂₉
  have hL28 := W.hL
  have hB₈ : 0 ≤ B₈ := zero_le_one.trans hc.one_le
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
  obtain ⟨ϑ₂, hϑ₂, D₃, D, -, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hc₁₄ hC₂₄ hbox hfl hl
  obtain ⟨c₃, hc₃, C₃₇, hC₃₇, Harg₁⟩ := Harg W κ₀ hcE hK₁ hC₂₉
  obtain ⟨C₃₇', -, c₄, hc₄, Hconf⟩ := Hconf W κ₀ hcE hC₂₉
  refine ⟨min ϑ₁ ϑ₂, by positivity, max C₃ D₃, max C₃₇ C₃₇', le_max_of_le_left hC₃₇,
    fun {c} hc₀ ↦ ?_⟩
  refine ⟨min (min c₃ c₄) (min ϑ₁ (c / 2)), by positivity, fun aₛ M ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, Hconf⟩ := Hconf aₛ M
  obtain ⟨γ₂, hγ₂, hsize⟩ := (eventually_mem_nhdsWithin.and
    (aₛ.eventually_spacing_mul_norm_bodyThirdField_le (N := N) (G := G) W hc₀)).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX κ γ 𝒟 E hκ hroom hE hEp hEA R f 𝒵 aᵥ εs t tΛ Zr
    Zr₂ U₀ y₃ k₃ haᵥ hZ hmap 𝔓 τ 𝔣 F F₃ ς hfields hs₂ h𝔣 hreg H₁ H₂ H₃ hH₁ hH₂ hH₃ β τ₀ m B 𝔄 A' g₂
    hB hς hB₂ hreal₂ hreal₁ hdef
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hg
  have hCL : S.L = L := h𝔫.L_eq
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₃, hς₄⟩, hςϑ₁, hςc⟩ := hς
  -- the first configuration is `F₃`
  have hV : 𝔓.pairConfig = F.toConfig := hfields.pairConfig_eq
  have hF₃ := hfields.areBodyFrames.first_config.symm
  rw [h𝔣, PairFrame.pairConfig_ofPair, Label.AreSmallOld.bodyFirstConfig, hV, ← hH₃,
    ← Label.AreSmallOld.firstConfig_chainAt _ _ (f X)] at hF₃
  have hH₂' := hH₂
  rw [Label.AreSmallOld.bodySecondField, hV, h𝔣] at hH₂'
  have hroom' {D : ℝ} (hD : D ≤ max C₃₇ C₃₇') :
      D * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 := le_trans (by gcongr) hroom
  have hsm₁ := hZ.hasSmallNumbers.mono (haᵥ.trans (min_le_left _ _))
  obtain ⟨hς₀, F₂, hconf⟩ := Hconf hS hSM hg₁ hδM h𝔫 h𝔱 hκ (hroom' (le_max_right _ _)) hE hEp hEA
    (haᵥ.trans (min_le_right _ _)) hZ (hB.mono (le_max_right _ _) (min_le_right _ _)) hς₄ hB₂
      hF₃ hreg hs₂ hH₂' hreal₂
  have hςM : ς ≤ S.M * ς := le_mul_of_one_le_left hς₀ S.one_le_cast_M
  obtain ⟨h₁, h₂, h₃⟩ := Harg₁ hK hMc' hν₀ hδ hBd h𝔫.toUsesMinimiserConstants hδM hX hκ
    (hroom' (le_max_left _ _)) hE hEp hEA hC₂₄ hB₈ (Real.sqrt_nonneg _) hZ.isFirstCentre
      hsm₁.toHasSmallPolydisc hmap (hB.mono (le_max_left _ _) (min_le_left _ _)) (hςM.trans hςϑ₁)
        hς₃ hB₂ hF₃ hreg hs₂ hH₂' hreal₂ H₁
  specialize hconf H₁
  refine ⟨hdef, ⟨τ₀, 2 * ς, B, g₂, 𝔄, A', h₁, h₂, h₃, by linarith⟩, fun b hb ↦
    ⟨hreal₁ b hb, ?_⟩⟩
  rw [hH₁, hH₂, hH₃] at hconf
  rw [hH₁]
  exact hsize hS hCL hg₂ hX hE hfields hconf b hb

/-- **The bound of `ω'_T` at the real pairs of the constructions, from a base of the pair** (Core,
`prop:lumped-real`, `lem:component-hypotheses`(ii)): the theorem
`exists_hasWilsonBodyOuterBound_of_isRealThirdField`, where the conditions
`Label.AreSmallOld.IsRealFirstArgument` and `Label.AreSmallOld.IsWilsonTailArgumentAt` on the
arguments follow from a base of the pair (`exists_isWilsonTailArgumentAt`). The conclusion
also gives the real fields in this same frame, for use in proving that `c₁` is defined.

What is left to ask at a pair is a real base for the two links with `Mς ≤ c₀` (`def:chain-base`,
`lem:argument-admissible`), the frame of the third field (`Label.AreSmallOld.IsRealThirdField`),
that `𝐇₂` and `𝐇₁` have their values in `𝔤` (`def:chain-fields`), and that `c₁` is defined
(`prop:membership-operation`). -/
theorem exists_hasWilsonBodyOuterBound_of_isRealFirstBase [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies hG L)
    (W : LocalisationWalkConstants L) :
    ∃ cd : ℝ, 0 < cd ∧ ∀ K : MinimiserConstants G r L, ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {Q : LocalisedBackgroundConstants} {cA : ℝ}, Cs ≤ Q.Cs → 0 < cA → ∃ A : ℝ, 0 ≤ A ∧
    ∀ {eMc : ℕ} {Kd' : BackgroundFieldNumbers}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd' Q → K.TwoAveragesComparison hr hG eMc Kd' Q cA →
    ∃ a₀ > (0 : ℝ), ∀ {ν : FlowNumbers} {Kd : BackgroundFieldNumbers}
      {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
    ∀ {a ϑ₁' C₃' C₂₉ : ℝ}, K.IsBodyFieldsBound hr hG Kd eMc ν c₉ B₈ C₂₄ A₀ a ϑ₁' C₃' C₂₉ →
      0 < ϑ₁' →
    ∀ (κ₀ : ℝ) {cE ϑ₁ C₃ K₁ : ℝ}, 0 < cE → 0 < ϑ₁ → 1 ≤ K₁ →
    ∃ ϑ₂ > (0 : ℝ), ∃ D₃ : ℝ, ∃ C₃₇ ≥ (0 : ℝ),
    ∀ {aStar c : ℝ}, 0 < aStar → aStar ≤ a₀ → 0 < c → ∃ c₀ > (0 : ℝ),
    ∀ (aₛ : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ), ∀ {aᵥ γ₁ : ℝ}, aᵥ ≤ cd → aᵥ ≤ a →
      K.IsWilsonTailBound hr hG Kd eMc ν c₉ B₈ C₂₄ C₃ K₁ ϑ₁ aᵥ aStar c aₛ M γ₁ →
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible aₛ ĝ → S.M = M → ĝ S.k ≤ min γ₀ γ₁ →
      2 ≤ W.rates.δ₅ * S.M →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth aₛ ĝ n → (∀ i ≤ n, P.δ' i = aₛ.opThreshold ĝ i) →
    ∀ {κ γ : ℝ} {𝒟 : Label.FieldDomains S.toCubeSystem}
    {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟}, κ ≤ κ₀ →
      C₃₇ * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 → E.IsSupplied W γ →
      E.outer.IsPairFunction → E.AdmitsSmallArguments A₀ cE →
    ∀ {Y : Finset (Site S.size)} (hY : ℓ.bodyDomain X 3 ⊆ Y) {U₀ : GField G S.size}
      {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
    ∀ {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales}, t ≤ c₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    ∀ {Ps : PairSpaceParams N S.toCubeSystem G} {Rρ : EvaluationRadii} {κ' : ConstructionKind}
      {q : PairOn N Y} {𝔄₀ : Form1 N S.size}, 1 / 2 ≤ Ps.βd →
      HasScaledConditions Ps (h𝒳.chainNewSeq hL).Ω Rρ κ' n q U 𝔄₀ →
      (∀ i ≤ n, Rρ.ρ₀ i ≤ S.α₀ i) → (∀ i ≤ n, Rρ.ρ₁ i ≤ S.α₁ i) →
    ∀ {F : GField G S.size}, (q.restrict hY).toConfig = F.toConfig →
    ∃ Φ : SecondEntryForms N S.size,
      Φ.IsFormOf G (S.spacing 0) (U.extend 1).toConfig Y q.J ∧
      ∀ {𝔓 : PairFrame N S.size}, 𝔓 =
          (q.restrict hY).frame (S.spacing 0) Φ (ℓ.bodyFieldSites X) →
      ∀ {τ : ℓ.ChainParameters}, ℓ.IsChainParameters P.toOperationParams 𝒳 κ (ℓ.bodyCubes X 3)
        (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) τ.s₃ τ.s₂ τ.s₁ →
      ∀ {H₃ : Form1 N S.size},
        H₃ = h𝒳.bodyFirstField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 τ →
      -- the base of the pair
      ∀ {ς β τ₀ m : ℝ} {B : FlowBase N S.toScales} {𝔄 A' : Form1 N S.size}
        {g₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
        h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ ϑ₂ D₃ t
          √(ĝ n) ς F.toConfig H₃ β tΛ τ₀ m B 𝔄 A' → S.M * ς ≤ c₀ →
        h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
      ∃ F₃ : GField G S.size,
        EqOnBondsIn (ℓ.bodyDomain X 2)
          (h𝒳.bodyFirstConfig hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ) F₃.toConfig ∧
        SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
          (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
            𝔫.cubeTest.hG (C₂₉ * ς) ∧
        ∀ {𝔣 : Label.ChainFrames N S.size}, 𝔣.first =
            .ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig) →
          h𝒳.IsRealThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
        h𝒳.AreRealBodyFields hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 F ∧
        ∀ {H₁ H₂ : Form1 N S.size},
          H₁ = h𝒳.bodyThirdField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
          H₂ = h𝒳.bodySecondField hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 E 𝔓 f τ 𝔣 →
          ℓ.HasRealSecondForm G X H₂ → ℓ.HasRealThirdForm G X H₁ →
          h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ →
          h𝒳.HasWilsonBodyOuterBound hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ A
            Q.δ₂ W.rates.δ₅ aStar (2 * (L : ℝ) ^ 2 * K.B₃ * aStar) := by
  have hL28 := W.hL
  obtain ⟨aᵥ₀, haᵥ₀, Harg⟩ := exists_isWilsonTailArgumentAt (G := G) hr hG
    (by omega : 0 < L) hA₀
  obtain ⟨cd, hcd, H⟩ := exists_hasWilsonBodyOuterBound_of_isRealThirdField (N := N) hr hG W
  refine ⟨min cd aᵥ₀, by positivity, fun K ↦ ?_⟩
  obtain ⟨Cs, hCs, H⟩ := H K
  refine ⟨Cs, hCs, fun hCsQ hcA ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H hCsQ hcA
  refine ⟨A, hA, fun hMc hmin hav ↦ ?_⟩
  obtain ⟨a₀, ha₀, H⟩ := H hMc hmin hav
  refine ⟨a₀, ha₀, ?_⟩
  intro ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hc₁₄ hC₂₄
    hbox hfl hl a ϑ₁' C₃' C₂₉ hfields hϑ₁' κ₀ cE ϑ₁ C₃ K₁ hcE hϑ₁ hK₁
  obtain ⟨ϑ₂, hϑ₂, D₃, C₃₇, hC₃₇, Harg⟩ := Harg hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hc₁₄ hC₂₄
    hbox hfl hl W κ₀ (C₃ := C₃) hcE hϑ₁ hK₁ hfields.one_le_C₂₉
  refine ⟨min ϑ₂ ϑ₁', by positivity, max D₃ C₃', C₃₇, hC₃₇, fun {aStar c} ha hale hc₀ ↦ ?_⟩
  obtain ⟨c₁, hc₁, H⟩ := H hfields κ₀ hcE
  obtain ⟨c₂, hc₂, Harg⟩ := Harg hc₀
  refine ⟨min c₁ c₂, by positivity, fun aₛ M ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, H⟩ := H ha hale aₛ M
  obtain ⟨γ₃, hγ₃, Harg⟩ := Harg aₛ M
  refine ⟨min γ₂ γ₃, lt_min hγ₂ hγ₃, ?_⟩
  intro aᵥ γ₁ haᵥ haᵥ' hbd S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' κ γ 𝒟 E hκ
    hroom hE hEp hEA Y hY U₀ U hU R f 𝒵 εs t tΛ Zr Zr₂ htc hZ
  simp only [le_min_iff] at hg
  obtain ⟨y₃, k₃, hmap, H⟩ := H (haᵥ.trans (min_le_left _ _)) hbd hS hSM (le_min hg.1.1 hg.2) hδM
    h𝔫 h𝔱 hPa hdep hδ' hκ hE hEA hY hU (htc.trans (min_le_left _ _)) hZ
  intro Ps Rρ κ' q 𝔄₀ hβd hq hρ₀ hρ₁ F hF
  obtain ⟨Φ, hΦ, H⟩ := H hβd hq hρ₀ hρ₁ hF
  refine ⟨Φ, hΦ, fun {𝔓} h𝔓 {τ} hτ {H₃} hH₃ {ς β τ₀ m B 𝔄 A' g₂} hB hς hB₂ ↦ ?_⟩
  obtain ⟨F₃, hF₃, hreg, H⟩ := H h𝔓 hτ hH₃ ⟨hZ.isFirstCentre, hZ.hasSmallNumbers.mono haᵥ',
    β, tΛ, τ₀, m, B, 𝔄, A', hB.mono (le_max_right _ _) (min_le_right _ _)⟩
      (hς.trans (min_le_left _ _))
  refine ⟨F₃, hF₃, hreg, fun {𝔣} h𝔣 h₃ ↦ ?_⟩
  obtain ⟨hareal, H⟩ := H h𝔣 h₃
  refine ⟨hareal, fun {H₁ H₂} hH₁ hH₂ hreal₂ hreal₁ hdef ↦ ?_⟩
  exact H hH₁ hH₂ (Harg hS hSM hg.1.2 hδM h𝔫 h𝔱 hκ hroom hE hEp hEA (haᵥ.trans (min_le_right _ _))
    hZ hmap hareal hτ.parameters₂ h𝔣 hreg hH₁ hH₂ hH₃
      (hB.mono (le_max_left _ _) (min_le_left _ _)) (hς.trans (min_le_right _ _)) hB₂ hreal₂ hreal₁
        hdef)

end MinimiserConstants

end CoreLean.WilsonLoop

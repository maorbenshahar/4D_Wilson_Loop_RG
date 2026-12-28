module

public import CoreLean.WilsonLoop.Core.SecondArgumentAtRealPair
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
* `MinimiserConstants.exists_isArgument_of_isBodyFirstMap`: the hypotheses of the two propositions
  at a real pair, for every pair of functions `(𝔶₃, k₃)` with the property
  `Label.AreSmallOld.IsBodyFirstMap`.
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
  (`AdmissibleConstants.eventually_spacing_mul_norm_bodyThirdField_le`).  The hypotheses of
  `lem:wilson-tail` give this only after the size of `𝐇₁` is known.  So it is taken from
  `Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument`, whose function `k₃` need not be
  that of the Wilson tail; this is why the first theorem is for every such function.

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

/-- The conditions on the base of a real pair with a smaller number `C'₃` and a larger bound
`ϑ₁`. -/
theorem Label.AreSmallOld.IsRealFirstBase.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ν : FlowNumbers}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
    {Zr : MinimiserCentre G C.toScales} {hr : G.IsLogRadius r}
    {c₉ B₈ C₂₄ ρ B₆ ϑ₁ ϑ₁' C₃ C₃' t ε ς β tΛ τ₀ m : ℝ} {V : Config N C.size}
    {H₃ 𝔄 A' : Form1 N C.size} {B : FlowBase N C.toScales}
    (h : h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε ς V H₃ β tΛ τ₀ m B 𝔄 A')
    (hC : C₃' ≤ C₃) (hϑ : ϑ₁ ≤ ϑ₁') :
    h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ ϑ₁' C₃' t ε ς V H₃ β tΛ τ₀ m B 𝔄 A' :=
  { h with isFirstArgument := h.isFirstArgument.mono hC hϑ }

namespace MinimiserConstants

/-- **The hypotheses of `prop:first-configuration` and `prop:second-configuration` for the body at a
real pair** (Core, `lem:boundary-field-second`, `prop:second-configuration`), for every pair of
functions `(𝔶₃, k₃)` with the property `Label.AreSmallOld.IsBodyFirstMap`.

For given numbers `A` of `lem:argument-admissible` there is `a > 0`, which depends on `G`, `r_G` and
`L` only; for the numbers `W` of the walks, the bound `κ₀` of `κ₁`, the size `c_E` of the arguments
of the families, the constant `K₁` of the first configuration and the constant `C₂₉` of its
regularity there are `c > 0` and `C₃₇ ≥ 0`, chosen before the numbers of `thm:minimiser`, the block
size, the label and the fields, with the following property.

Let the pair with the gauge field `F` have a real base for the first link with the number `ς₃ ≤ ϑ₁`
and `Mς₃ ≤ c`, which is also one for the second link, and let `C₃₇Me^{112κ₁ - δ₅M} ≤ 1`.  Let the
first configuration be the gauge field `F₃`, regular with the constant `C₂₉ς₃`, and let `𝐇₂` be the
second field of the chain, formed in the frame `(F₃, 0, 0, J(F₃); 1)`, with values in `𝔤`.  Then for
every form `𝐇₁` the base satisfies the hypotheses of the two propositions, of the second one with
`ς = 2ς₃` and the transformation `k₃` at the pair, and the arguments are real. -/
theorem exists_isArgument_of_isBodyFirstMap [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {A : ArgumentNumbers} (hA : A.Supplies hG L) :
    ∃ a > (0 : ℝ), ∀ (W : LocalisationWalkConstants L) (κ₀ : ℝ) {cE K₁ C₂₉ : ℝ}, 0 < cE →
      1 ≤ K₁ → 1 ≤ C₂₉ → ∃ c > (0 : ℝ), ∃ C₃₇ ≥ (0 : ℝ),
      ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}, K.IsMinimalOrbit hr hG →
        K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → 0 ≤ ν.rate → 0 ≤ ν.bound →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        2 ≤ W.rates.δ₅ * C.M →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
        {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
        {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ →
        C₃₇ * C.M * Real.exp (112 * κ - W.rates.δ₅ * C.M) ≤ 1 → E.IsSupplied W γ →
        E.outer.IsPairFunction → E.AdmitsSmallArguments A cE →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {Zr Zr₂ : MinimiserCentre G C.toScales} {c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε : ℝ}
        {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
        {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
          (Matrix (Fin N) (Fin N) ℂ)ˣ},
      0 ≤ C₂₄ → 0 ≤ B₈ → 0 ≤ ε →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
        (𝒵.chainAt (f X)) t → (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v a →
      h𝒳.IsBodyFirstMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ C₃ K₁ t ε ϑ₁
        y₃ k₃ →
      ∀ {ς₃ β tΛ τ₀ m : ℝ} {F F₃ : GField G C.size} {H₃ 𝔄 A' : Form1 N C.size}
        {B : FlowBase N C.toScales} {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε ς₃ F.toConfig H₃ β tΛ τ₀ m
        B 𝔄 A' → ς₃ ≤ ϑ₁ → C.M * ς₃ ≤ c →
      h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
      EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
        (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f 0 0 H₃)) F₃.toConfig →
      restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
          𝔫.toBoundaryParams.hG (C₂₉ * ς₃) →
      ∀ {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ},
        CubeSystem.IsCubeParameters κ
          (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
            (Cubes.shrink 1 (ℓ.bodyCubes X 2)) s₂ →
      ∀ {H₂ : Form1 N C.size}, H₂ = h𝒳.secondField hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 2) s₂
        E.outer (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f 0 0 0).cutReference
          F.toConfig
          (.ofPair F₃.toConfig (current (C.spacing 0 : ℂ) 𝔫.toBoundaryParams.hG F₃.toConfig)) →
      ℓ.HasRealSecondForm G X H₂ → ∀ H₁ : Form1 N C.size,
        h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f H₁ H₂ H₃) ∧
        h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1)
          𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) (2 * ς₃) B g₂ 𝔄
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f H₁ H₂ H₃)
                (k₃ B 𝔄 H₃) ∧
        h𝒳.IsRealArgument hL 𝔫 (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) B g₂ 𝔄
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f H₁ H₂ H₃) := by
  obtain ⟨a, ha, H⟩ := exists_isSecondArgument_of_isRealSecondBase (G := G) hr hG hA
  refine ⟨a, ha, fun W κ₀ {cE K₁ C₂₉} hcE hK₁ hC₂₉ ↦ ?_⟩
  obtain ⟨c₁, hc₁, K𝔟, hK𝔟, H⟩ := H hK₁
  obtain ⟨C₃₇, hC₃₇, H⟩ := H W.C₁₉ (W.δ / 4) W.C₁₉_nonneg
  have hL28 := W.hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hW := W.c₁₂_pos
  have hC₂₉₀ : 0 < C₂₉ := by linarith
  set e := Real.exp (112 * κ₀)
  have he : 0 < e := Real.exp_pos _
  refine ⟨min c₁ (min (cE / ((L : ℝ) ^ 3 * C₂₉)) (W.c₁₂ / (16 * 16 * e * (K𝔟 + 1)))),
    by positivity, C₃₇, hC₃₇, ?_⟩
  intro K eMc ν hK hMc hν₀ hδ hBd C 𝔫 h𝔫 hδM n ℓ P 𝒳 h𝒳 hL X hX κ γ E hκ hroom hE hEp hEA R 𝒵 f Zr
    Zr₂ c₉ B₈ C₂₄ ρ B₆ ϑ₁ C₃ t ε y₃ k₃ hC₂₄ hB₈ hε hZ hsm hmap ς₃ β tΛ τ₀ m F F₃ H₃ 𝔄 A' B g₂ hB
    hςϑ hς hB₂ hF₃ hreg s₂ hs₂ H₂ hH₂ hreal H₁
  have hne := (h𝒳.areConfigDomains_bodyCubes hX).first.isConn.nonempty
  have hA₁ := hB.isFirstArgument
  have hle := hB.le
  have ht₀ := hZ.nonneg hne
  have hτ₀ := hA₁.nonneg hne
  have hm₀ := hB.isSourceBound.nonneg hne
  have htΛ := hB.tΛ_nonneg
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hsum : (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε =
      C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by ring
  have hς₀ : 0 ≤ ς₃ := by linarith
  have hςM : ς₃ ≤ C.M * ς₃ := le_mul_of_one_le_left hς₀ C.one_le_cast_M
  simp only [le_min_iff] at hς
  obtain ⟨hς₁, hςE, hςK⟩ := hς
  rw [le_div_iff₀ (by positivity)] at hςE hςK
  -- the first configuration with its frame, and its reality
  obtain ⟨h₀, hout⟩ := hmap.exists_isFirstOutput
  have hF := hout hA₁ hB.isSourceBound (by linarith) hςϑ
  have h₃ : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.bodyDomain X 2) = ℓ.bodyDomain X 3 :=
    Label.enlargeSites_bodyDomain (k := 2) (l := 1)
  have hk : ∀ x ∈ ℓ.bodyDomain X 2, k₃ B 𝔄 H₃ x ∈ G.carrier :=
    (hmap.isFirstConfigMap.real B 𝔄 H₃ ⟨τ₀, A', _, rfl, hA₁⟩ (fun b hb ↦ (hB.real b (h₃ ▸ hb)).1)
      hB.gauge_mem fun b hb ↦ (hB.real b (h₃ ▸ hb)).2).2
  -- the numbers of the families
  have ht' : 0 ≤ C₂₉ * ς₃ := by positivity
  have htE : (L : ℝ) ^ 3 * (C₂₉ * ς₃) ≤ cE := by
    calc (L : ℝ) ^ 3 * (C₂₉ * ς₃) = ς₃ * ((L : ℝ) ^ 3 * C₂₉) := by ring
      _ ≤ C.M * ς₃ * ((L : ℝ) ^ 3 * C₂₉) := by gcongr
      _ ≤ _ := hςE
  have hCL : C.L = L := h𝔫.L_eq
  have heκ : Real.exp (112 * κ) ≤ e := Real.exp_le_exp.2 (by linarith)
  obtain ⟨-, -, H⟩ := H hK hMc hν₀ hδ hBd h𝔫 hX hC₂₄ hB₈ hε hZ hsm hB hF hk hς₁ hF₃ hreg hEp
    (hEA (βd := 1 / 2) (α := 0) le_rfl (by norm_num) ht'
      ((le_mul_of_one_le_left ht' (one_le_pow₀ hL1)).trans htE) hcE.le (by positivity)
        (hCL ▸ htE)).2 hE.outer.C₁₉_eq hE.outer.θ_eq hδM hs₂ (by
      rw [hE.outer.c₁₂_eq]
      calc 16 * 16 * Real.exp (112 * κ) * (K𝔟 * (C.M * ς₃))
          ≤ 16 * 16 * e * ((K𝔟 + 1) * (C.M * ς₃)) := by
            gcongr
            linarith
        _ = C.M * ς₃ * (16 * 16 * e * (K𝔟 + 1)) := by ring
        _ ≤ _ := hςK) hH₂
  obtain ⟨hA₂, hA₃⟩ := H hB₂ hroom H₁
  exact ⟨{ hA₁ with }, hA₂, hA₃ hreal⟩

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
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ →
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
  obtain ⟨a₂, ha₂, Hconf⟩ := Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument
    (G := G) hr hG hL₀
  refine ⟨min a₁ a₂, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hc₁₄ hC₂₄ hbox hfl hl W κ₀ cE ϑ₁ C₃ K₁ C₂₉ hcE hϑ₁ hK₁ hC₂₉
  have hL28 := W.hL
  have hB₈ : 0 ≤ B₈ := zero_le_one.trans hc.one_le
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
  obtain ⟨ϑ₂, hϑ₂, ϑ₄, hϑ₄, c₂, hc₂, D₃, -, K₂, hK₂, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  obtain ⟨c₃, hc₃, C₃₇, hC₃₇, Harg₁⟩ := Harg W κ₀ hcE hK₁ hC₂₉
  obtain ⟨c₄, hc₄, C₃₇', -, Harg₂⟩ := Harg W κ₀ hcE hK₂ hC₂₉
  refine ⟨min ϑ₁ ϑ₂, by positivity, max C₃ D₃, max C₃₇ C₃₇', le_max_of_le_left hC₃₇,
    fun {c} hc₀ ↦ ?_⟩
  refine ⟨min (min c₃ c₄) (min (min ϑ₁ ϑ₂) (min (c / 2) (ϑ₄ / 2))), by positivity,
    fun aₛ M ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hsm⟩ := aₛ.exists_isWilsonPartMoveSmall (by omega : 1 < L) M (c₁₀ := c₂ / 5)
    (c := c₁₄) (Kc := 1) (C₂₄ := C₂₄) (δ := 1) (Cd := 0) (by positivity) hc₁₄ le_rfl hC₂₄ one_pos
      le_rfl 0 0 0 0 0 0
  obtain ⟨γ₂, hγ₂, hsize⟩ := (eventually_mem_nhdsWithin.and
    (aₛ.eventually_spacing_mul_norm_bodyThirdField_le (N := N) (G := G) W hc₀)).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX κ γ E hκ hroom hE hEp hEA R f 𝒵 aᵥ εs t tΛ Zr
    Zr₂ U₀ y₃ k₃ haᵥ hZ hmap 𝔓 τ 𝔣 F F₃ ς hfields hs₂ h𝔣 hreg H₁ H₂ H₃ hH₁ hH₂ hH₃ β τ₀ m B 𝔄 A'
    g₂ hB hς hB₂ hreal₂ hreal₁ hdef
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hg
  have hCL : S.L = L := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hsm := hsm hS hCL hSM hg₁
    ⟨S.depth aₛ ĝ n, (Nat.le_add_left _ _).trans CubeSystem.depthStart_succ_le_depth, 3, le_rfl⟩ n
    hn rfl le_rfl le_rfl le_rfl (by simp [couplingThreshold]) le_rfl (by simp [couplingThreshold])
  have h16 := hsm.pow_mul_le
  have h5 := hsm.pow_mul_R_le
  rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)] at h16 h5
  have hε : 0 < √(ĝ n) := hsm.rc_pos
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained S.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  -- the number `ς`
  have hne := (h𝒳.areConfigDomains_bodyCubes hX).first.isConn.nonempty
  have ht₀ := hZ.isFirstCentre.nonneg hne
  have hτ₀ := hB.isFirstArgument.nonneg hne
  have hm₀ := hB.isSourceBound.nonneg hne
  have htΛ := hB.tΛ_nonneg
  have hle := hB.le
  have he : 0 ≤ (C₂₄ + 32000 * B₈) * (S.M : ℝ) ^ 7 * √(ĝ n) := by positivity
  have hς₀ : 0 ≤ ς := by linarith
  have hςM : ς ≤ S.M * ς := le_mul_of_one_le_left hς₀ S.one_le_cast_M
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₃, hς₄⟩, ⟨hςϑ₁, hςϑ₂⟩, hςc, hςϑ₄⟩ := hς
  -- the first configuration is `F₃`
  have hV : 𝔓.pairConfig = F.toConfig := hfields.pairConfig_eq
  have hF₃ := hfields.areBodyFrames.first_config.symm
  rw [h𝔣, PairFrame.pairConfig_ofPair, Label.AreSmallOld.bodyFirstConfig, hV, ← hH₃,
    ← Label.AreSmallOld.firstConfig_chainAt _ _ (f X)] at hF₃
  have hH₂' := hH₂
  rw [Label.AreSmallOld.bodySecondField, hV, h𝔣] at hH₂'
  -- the arguments, for the two functions `k₃`
  have hroom' {D : ℝ} (hD : D ≤ max C₃₇ C₃₇') :
      D * S.M * Real.exp (112 * κ - W.rates.δ₅ * S.M) ≤ 1 := le_trans (by gcongr) hroom
  have hsm₁ := hZ.hasSmallNumbers.mono (haᵥ.trans (min_le_left _ _))
  have hsm₂ := hZ.hasSmallNumbers.mono (haᵥ.trans (min_le_right _ _))
  obtain ⟨h₁, h₂, h₃⟩ := Harg₁ hK hMc' hν₀ hδ hBd h𝔫.toUsesMinimiserConstants hδM hX hκ
    (hroom' (le_max_left _ _)) hE hEp hEA hC₂₄ hB₈ hε.le hZ.isFirstCentre hsm₁.toHasSmallPolydisc
      hmap (hB.mono (le_max_left _ _) (min_le_left _ _)) (hςM.trans hςϑ₁) hς₃ hB₂ hF₃ hreg hs₂ hH₂'
        hreal₂ H₁
  obtain ⟨y₃', k₃', hmap', Hconf⟩ := Hconf h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ h𝔱' hX hε h16
    h5 hsm.box_le (by linarith) htΛ hZ.isFirstCentre hZ.isSecondCentre hsm₂
  obtain ⟨h₁', h₂', h₃'⟩ := Harg₂ hK hMc' hν₀ hδ hBd h𝔫.toUsesMinimiserConstants hδM hX hκ
    (hroom' (le_max_right _ _)) hE hEp hEA hC₂₄ hB₈ hε.le hZ.isFirstCentre hsm₁.toHasSmallPolydisc
      hmap' (hB.mono (le_max_right _ _) (min_le_right _ _)) (hςM.trans hςϑ₂) hς₄ hB₂ hF₃ hreg hs₂
        hH₂' hreal₂ H₁
  -- the first two configurations are real, which gives the size of `𝐇₁`
  obtain ⟨-, F₃', F₂, hconf⟩ := Hconf h₁' h₂' h₃' (by linarith)
  refine ⟨hdef, ⟨τ₀, 2 * ς, B, g₂, 𝔄, A', h₁, h₂, h₃, by linarith⟩, fun b hb ↦
    ⟨hreal₁ b hb, ?_⟩⟩
  rw [hH₁, hH₂, hH₃] at hconf
  rw [hH₁]
  exact hsize hS hCL hg₂ hX hE hfields hconf b hb

/-- **The bound of `ω'_T` at the real pairs of the constructions, from a base of the pair** (Core,
`prop:lumped-real`, `lem:component-hypotheses`(ii)): the theorem
`exists_hasWilsonBodyOuterBound_of_isRealThirdField`, where the conditions
`Label.AreSmallOld.IsRealFirstArgument` and `Label.AreSmallOld.IsWilsonTailArgumentAt` on the
arguments follow from a base of the pair (`exists_isWilsonTailArgumentAt`).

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
    ∀ {κ γ : ℝ} {E : Label.ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ}, κ ≤ κ₀ →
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
  intro aᵥ γ₁ haᵥ haᵥ' hbd S ĝ hS hSM hg hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep hδ' κ γ E hκ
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
  refine ⟨F₃, hF₃, hreg, fun {𝔣} h𝔣 h₃ {H₁ H₂} hH₁ hH₂ hreal₂ hreal₁ hdef ↦ ?_⟩
  obtain ⟨hareal, H⟩ := H h𝔣 h₃
  exact H hH₁ hH₂ (Harg hS hSM hg.1.2 hδM h𝔫 h𝔱 hκ hroom hE hEp hEA (haᵥ.trans (min_le_right _ _))
    hZ hmap hareal hτ.parameters₂ h𝔣 hreg hH₁ hH₂ hH₃
      (hB.mono (le_max_left _ _) (min_le_left _ _)) (hς.trans (min_le_right _ _)) hB₂ hreal₂ hreal₁
        hdef)

end MinimiserConstants

end CoreLean.WilsonLoop

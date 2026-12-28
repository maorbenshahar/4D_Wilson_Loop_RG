module

public import CoreLean.WilsonLoop.Core.BodyFirstField
public import CoreLean.WilsonLoop.Core.SecondArgumentAtRealPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtConstructionPairs

/-!
# The first two configurations of the body at a real pair

## Main statements

* `MinimiserConstants.exists_isArgument_of_isBodyFirstMap` gives the hypotheses of the two
  configuration propositions for every first map of the body.
* `MinimiserConstants.exists_areBodyConfigsReal_of_isRealFirstBase` gives the two real minimisers
  for the second field formed in the frame of the first configuration.

## Implementation notes

The first field `𝐇₃` can be any form satisfying the base hypotheses. The second field depends on
the first configuration and its current. Neither minimiser reads `𝐇₁`, so one can form the glued
pair before choosing the third field. The choice of first map for the proof of reality belongs
to `Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument`.

## References

Core, `def:chain-base`, `lem:boundary-field-second`, `prop:first-configuration`,
`prop:second-configuration`, `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField

open scoped Label

variable {N : ℕ} {G : GaugeGroup N}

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

/-- **The first two configurations at a real pair, from the bases of the two links** (Core,
`prop:first-configuration`, `prop:second-configuration`, `lem:boundary-field-second`).

Suppose the base has size `ς` and `Mς ≤ c₀`. Let `F₃` represent the first configuration, regular
with constant `C₂₉ς`. Form `𝐇₂` in its frame with transformation one. If `𝐇₂` has values in `𝔤` and
`C₃₇Me^{112κ₁ - δ₅M} ≤ 1`, the second link has size `2ς`. The two configurations are represented
by this same `F₃` and a single `F₂` for every `𝐇₁`, with plaquette bound `D · M · (2ς)` in layer
units. The number `D` is chosen before the walks, `c₀` before `M` and `γ₀` after `M`. -/
theorem exists_areBodyConfigsReal_of_isRealFirstBase [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL₀ : 0 < L) {A : ArgumentNumbers}
    (hA : A.Supplies hG L) :
    ∃ aᵥ₀ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 < c₁₄ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
    ∃ ϑ₂ > (0 : ℝ), ∃ D₃ : ℝ, ∃ D ≥ (1 : ℝ),
    ∀ (W : LocalisationWalkConstants L) (κ₀ : ℝ) {cE C₂₉ : ℝ}, 0 < cE → 1 ≤ C₂₉ →
    ∃ C₃₇ ≥ (0 : ℝ), ∃ c₀ > (0 : ℝ),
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
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ϑ₁ aᵥ εs t tΛ : ℝ}
      {Zr Zr₂ : MinimiserCentre G S.toScales} {U₀ : GField G S.size}, aᵥ ≤ aᵥ₀ →
      h𝒳.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ √(ĝ n) εs t tΛ Zr Zr₂ U₀ →
    ∀ {F F₃ : GField G S.size} {ς : ℝ} {H₃ : Form1 N S.size},
    -- the base of the pair
    ∀ {β τ₀ m : ℝ} {B : FlowBase N S.toScales} {𝔄 A' : Form1 N S.size}
      {g₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      h𝒳.IsRealFirstBase hL 𝔫 R ν X 𝒵 f Zr hr c₉ B₈ C₂₄ (Kd.trivialRadius K.a₁v) Kd.B₆ ϑ₂ D₃ t
        √(ĝ n) ς F.toConfig H₃ β tΛ τ₀ m B 𝔄 A' → S.M * ς ≤ c₀ →
      h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂ →
      EqOnBondsIn (ℓ.bodyDomain X 2) (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
        (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f 0 0 H₃)) F₃.toConfig →
      SupportField.restrict (ℓ.bodyDomain X 2) F₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2)
          𝔫.cubeTest.hG (C₂₉ * ς) →
    ∀ {s₂ : (S.pi n ℓ.ord_le).Idx → ℂ},
      CubeSystem.IsCubeParameters κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 (ℓ.bodyCubes X 2))
        (Cubes.shrink 1 (ℓ.bodyCubes X 2)) s₂ →
    ∀ {H₂ : Form1 N S.size}, H₂ = h𝒳.secondField hL 𝔫.toBoundaryParams (ℓ.bodyCubes X 2) s₂
      E.outer (h𝒳.pairArguments hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f 0 0 0).cutReference
        F.toConfig (.ofPair F₃.toConfig (current (S.spacing 0 : ℂ) 𝔫.cubeTest.hG F₃.toConfig)) →
      ℓ.HasRealSecondForm G X H₂ →
      0 ≤ ς ∧ ∃ F₂ : GField G S.size, ∀ H₁ : Form1 N S.size,
        h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ F₃ F₂
          (D * (S.M * (2 * ς))) := by
  obtain ⟨a₁, ha₁, Harg⟩ := exists_isArgument_of_isBodyFirstMap (G := G) hr hG hA
  obtain ⟨a₂, ha₂, Hconf⟩ := Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument
    (G := G) hr hG hL₀
  refine ⟨min a₁ a₂, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hc₁₄ hC₂₄ hbox hfl hl
  obtain ⟨ϑ₂, hϑ₂, ϑ₄, hϑ₄, c₂, hc₂, D₃, -, K₂, hK₂, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  refine ⟨ϑ₂, hϑ₂, D₃, K₂, hK₂, fun W κ₀ {cE C₂₉} hcE hC₂₉ ↦ ?_⟩
  obtain ⟨c₄, hc₄, C₃₇, hC₃₇, Harg⟩ := Harg W κ₀ hcE hK₂ hC₂₉
  refine ⟨C₃₇, hC₃₇, min c₄ (min ϑ₂ (ϑ₄ / 2)), by positivity, fun aₛ M ↦ ?_⟩
  have hL28 := W.hL
  have hB₈ : 0 ≤ B₈ := zero_le_one.trans hc.one_le
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
  obtain ⟨γ₁, hγ₁, hsm⟩ := aₛ.exists_isWilsonPartMoveSmall (by omega : 1 < L) M (c₁₀ := c₂ / 5)
    (c := c₁₄) (Kc := 1) (C₂₄ := C₂₄) (δ := 1) (Cd := 0) (by positivity) hc₁₄ le_rfl hC₂₄ one_pos
      le_rfl 0 0 0 0 0 0
  refine ⟨γ₁, hγ₁, ?_⟩
  intro S ĝ hS hSM hg₁ hδM hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX κ γ E hκ hroom hE hEp hEA R f 𝒵 ϑ₁ aᵥ εs t
    tΛ Zr Zr₂ U₀ haᵥ hZ F F₃ ς H₃ β τ₀ m B 𝔄 A' g₂ hB hς hB₂ hF₃ hreg s₂ hs₂ H₂ hH₂ hreal₂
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
  obtain ⟨hς₄, hςϑ₂, hςϑ₄⟩ := hς
  have hsm₁ := hZ.hasSmallNumbers.mono (haᵥ.trans (min_le_left _ _))
  have hsm₂ := hZ.hasSmallNumbers.mono (haᵥ.trans (min_le_right _ _))
  obtain ⟨y₃', k₃', hmap', Hconf⟩ := Hconf h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ h𝔱' hX hε h16
    h5 hsm.box_le (by linarith) htΛ hZ.isFirstCentre hZ.isSecondCentre hsm₂
  obtain ⟨h₁, h₂, h₃⟩ := Harg hK hMc' hν₀ hδ hBd h𝔫.toUsesMinimiserConstants hδM hX hκ
    hroom hE hEp hEA hC₂₄ hB₈ hε.le hZ.isFirstCentre hsm₁.toHasSmallPolydisc hmap' hB
      (hςM.trans hςϑ₂) hς₄ hB₂ hF₃ hreg hs₂ hH₂ hreal₂ 0
  obtain ⟨-, F₃', F₂, hconf⟩ := Hconf h₁ h₂ h₃ (by linarith)
  -- Replace the extension of the first minimiser by the one used to form 𝐇₂.
  have heq := hF₃.mono (inter_subset_left (s₂ := ℓ.chainNewSupport 𝒳))
  have heq' := heq.symm.trans hconf.first.eq
  refine ⟨hς₀, F₂, fun H₁ ↦ ⟨⟨hconf.first.defined, heq, ?_⟩, hconf.second⟩⟩
  intro j hj p hp
  rw [plaqDev_congr (heq'.mono ((mem_plaquettesIn.1 hp).2.trans inter_subset_left))]
  exact hconf.first.plaqDev_le j hj p hp

end MinimiserConstants

end CoreLean.WilsonLoop

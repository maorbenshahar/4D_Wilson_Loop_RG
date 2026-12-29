module

public import CoreLean.WilsonLoop.Core.ThirdExistsApplyFrame
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesLink

/-!
# The functions of `prop:second-configuration`, and the second configuration at the centre

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration` and the proof of
`lem:third-exists`.  The functions `𝔶₃`, `k₃`, `𝔶₂`, `k₂` of the first two configurations are chosen
before the pair.  `lem:third-exists` is about the transformation `k₂` of the chain at hand, so it is
needed for any functions with the conclusions of the proposition at all its pairs, and not for some
which exist.  These conclusions are the predicate `IsSecondOutputMap` here.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondOutputMap`: functions with the conclusions of
  `prop:second-configuration` at every pair with its hypotheses.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isFramedMoveOn_of_isSecondOutputMap`: for such
  functions the second configurations at the pair and at the centre are transforms of small moves of
  the reference field by transformations near one function with values in `G`.

## References

* Core, `lem:third-exists`, `prop:second-configuration`, `def:chain-pair`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Map

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **Functions with the conclusions of `prop:second-configuration`** (Core): the field `y₃` and the
transformation `k₃` of the first configuration as functions of `W₀`, `𝔄` and `𝐇₃`, the
transformations `h₀` and `v` of the boxes with the form `A₀` and the cut-off `θ`, and the maps `𝒜`,
`E`, `υ` of `lem:chain-link` and `y₂`, `g₂` of `lem:collar-flow` in the second setting, such that at
every pair which satisfies the hypotheses of the two propositions at a number `ς` with `Mς ≤ ϑ₄` the
conclusions of the second one hold for the data `J` and the transformation `h` of the second link
and for `k₂ = h̄ῡg₂⁻¹` (`IsSecondOutput`).  The proposition is that such functions exist, for
numbers `ϑ₁`, `ϑ₄`, `C₃` and `C₂₈` (`MinimiserConstants.exists_isSecondConfig`,
`MinimiserConstants.exists_isBasedLinkChain`). -/
def IsSecondOutputMap (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Zr Zr₂ : MinimiserCentre G C.toScales)
    (Z : ℓ.ChainCentre G) (Wp : Finset (Site C.size)) {r : ℝ} (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ t tΛ ε ϑ₁ ϑ₂ e₃ ϑ₄ Cfl Cl e C₂₈ ϑcol ϑf ϑ cg : ℝ) (Cβ : ℝ → ℝ)
    (χ₂ : Site C.size → ℝ)
    (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
    (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
      (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n))
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A₀ : Form1 N C.size) (θ : Site C.size → ℝ)
    (𝒜 : LinkArgument N C.toScales → Form1 N C.size)
    (E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
    (υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (y₂ : FlowArgument N C.toScales → Form1 N C.size)
    (g₂ : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  ∀ ⦃τ₀ ς : ℝ⦄ ⦃B : FlowBase N C.toScales⦄ ⦃g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄
    ⦃𝔄 A' : Form1 N C.size⦄ ⦃A : ℓ.ChainArguments N⦄,
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A →
    h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ₂ e₃ ς B g₀ 𝔄 A (k₃ B 𝔄 A.form₃) →
    C.M * ς ≤ ϑ₄ →
    ∀ (J : LinkArgument N C.toScales) (h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A (y₃ B 𝔄 A.form₃) (k₃ B 𝔄 A.form₃) →
      h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A (k₃ B 𝔄 A.form₃) →
      h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ
        (ℓ.referenceTransform P 𝒳 𝔫 R s z A.config) (y₃ B 𝔄 A.form₃) (k₃ B 𝔄 A.form₃) χ₂ J h (𝒜 J)
        (E J) (υ J) (y₂ ⟨J.toFlowBase, 𝒜 J, E J⟩) (g₂ ⟨J.toFlowBase, 𝒜 J, E J⟩)
        (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g₂ J h)

variable {h𝒳 hL 𝔫}

/-- A real base for the first two links with a smaller constant `C₃` of the boxes. -/
theorem IsCentreBase.mono {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Z : ℓ.ChainCentre G}
    {Zr Zr₂ : MinimiserCentre G C.toScales} {r : ℝ} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ C₃' t τ₀ ε : ℝ} {B : FlowBase N C.toScales}
    {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : h𝒳.IsCentreBase hL 𝔫 R s ν Y Y₂ z Z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ t τ₀ ε B g₂) (hC : C₃' ≤ C₃) :
    h𝒳.IsCentreBase hL 𝔫 R s ν Y Y₂ z Z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃' t τ₀ ε B g₂ :=
  { h with exists_isFirstArgument :=
      let ⟨ϑ₁, 𝔄, A', A, hA⟩ := h.exists_isFirstArgument
      ⟨ϑ₁, 𝔄, A', A, hA.mono hC le_rfl⟩ }

end Map

/-- **The second configurations at a pair and at the centre as moves of the reference field, for
given functions of `prop:second-configuration`** (Core, the proof of `lem:third-exists`):
`exists_isFramedMoveOn_secondConfig` for any functions with the conclusions of the proposition, with
numbers `ϑ₁'`, `ϑ₄'`, `C₃'`, `C₂₈` (`IsSecondOutputMap`).  There are `ϑ₁, ϑ₄, c > 0` and
`C₃, C₂₉ ≥ 1`, which depend also on these four numbers, with the following property, for a union `T`
of cells of `T^{(n)}` at the distance `(7M_c + 3)a_n` from the complement of `Y₂` which does not
meet the sets `X^{∼-2}`.  At a pair with the hypotheses of the two propositions at a number `ς` with
`Mς ≤ ϑ₄`, when there is a real base over the reference field `U` with a constant at most `ς` whose
transformation in the second link is on `T` within `ς` of that of the base of the pair,

* the fields `c₃^r`, `c₂^r` of the centre are the first two configurations at `U` and vanishing
  forms, with plaquettes at most `C₂₉Mς`;
* on `T` the second configuration at the pair and `c₂^r` are both of the form
  `(e^{ia₀F}U)^k`, with `F` in `𝔤^c`, `a_i‖F‖ ≤ C₂₉Mς`, and `k` within `C₂₉Mς` of one function with
  values in `G`. -/
theorem exists_isFramedMoveOn_of_isSecondOutputMap {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL₀ : 0 < L) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
      ∀ {ϑ₁' ϑ₄' C₃' C₂₈ : ℝ}, 0 < ϑ₁' → 0 < ϑ₄' → 0 ≤ C₂₈ →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ), C₃' ≤ C₃ ∧
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, 1 ≤ P.oldOrder n →
        P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y →
        (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ ℓ.supportPlus →
        ∀ {T : Finset (Site C.size)}, (C.cells n ℓ.ord_le).IsUnion T →
        DistGE ((7 * C.L ^ 𝔫.toBoundaryParams.eMc + 3) * C.L ^ n) T
          ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ →
        (∀ x ∈ T, ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
          {Z : ℓ.ChainCentre G} {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y 𝒵.box Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ 𝒵.box Zr₂ Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∀ {e : ℝ} {χ₂ : Site C.size → ℝ}
          {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
          {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN}
          {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
          {v : Site C.size → GLN} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}
          {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
          {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
          {υ : LinkArgument N C.toScales → Site C.size → GLN}
          {yM : FlowArgument N C.toScales → Form1 N C.size}
          {gM : FlowArgument N C.toScales → Site C.size → GLN},
          0 ≤ e → e ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε →
          h𝒳.IsSecondOutputMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ 𝒵.box Zr Zr₂ Z ℓ.supportPlus hr
            c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃' t tΛ ε ϑ₁' (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ϑ₄' Cfl Cl e C₂₈ ϑcol ϑf ϑl cg Cβ χ₂ y₃ k₃ h₀ v A₀ θ 𝒜
              E υ yM gM →
          ∀ {τ₀ ς : ℝ} {B : FlowBase N C.toScales} {g₂ : Site C.size → GLN} {𝔄 A' : Form1 N C.size}
            {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size},
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y 𝒵.box Zr
            Z hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃' t τ₀ ε ϑ₁' B 𝔄 A'
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y
            Y₂ 𝒵.box Zr₂ Z t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
              (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
                (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) (k₃ B 𝔄 H₃) →
          ∀ {τ₁ : ℝ} {B₁ : FlowBase N C.toScales} {g₁ : Site C.size → GLN},
          h𝒳.IsCentreBase hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ 𝒵.box Z Zr Zr₂ hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₁ ε B₁ g₁ → τ₁ ≤ ς →
          (∀ x ∈ T, AnchorBound (g₂ x * (g₁ x)⁻¹) ς) →
          C.M * ς ≤ ϑ₄ →
          h𝒳.AreConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f Z.base.toConfig 0 0 0
            ((C.pi n ℓ.ord_le).unionSites Y) ((C.pi n ℓ.ord_le).unionSites Y₂) Z Z.field₃ Z.field₂
                (C₂₉ * (C.M * ς)) ∧
          ∃ κ : Site C.size → GLN, (∀ x ∈ T, κ x ∈ G.carrier) ∧
            ℓ.toDomainSeq.IsFramedMoveOn G T Z.base κ
              (C₂₉ * (C.M * ς)) (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
                ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z
                  (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃)) ∧
            ℓ.toDomainSeq.IsFramedMoveOn G T Z.base κ
              (C₂₉ * (C.M * ς)) Z.field₂.toConfig := by
  obtain ⟨a, ha, Hconf⟩ := exists_isFramedMoveOn_secondConfig (G := G) hr hG hL₀
  obtain ⟨c₁, hc₁, Harg⟩ := exists_isArgument_base (G := G) hr hG hL₀
  refine ⟨a, ha, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl ϑ₁' ϑ₄' C₃' C₂₈ hϑ₁' hϑ₄' hC₂₈
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc', C₃, hC₃, C₂₉, hC₂₉, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  have hB₈ := hc.one_le
  have hCfl := hfl.nonneg
  have hCl := hl.nonneg
  obtain ⟨Kf, hKf⟩ : ∃ Kf, Kf = 4 + 4 * C₂₈ +
    (2 * Cfl + 16 * |cg|) * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl) := ⟨_, rfl⟩
  have hKf₀ : 0 < Kf := by rw [hKf]; positivity
  refine ⟨min ϑ₁ c₁, by positivity, min (min (ϑ₁ / 3) (ϑ₁' / 3)) (min (min (ϑ₄ / 3) (ϑ₄' / 3))
    (1 / (3 * Kf))), by positivity, c, hc', max C₃ C₃', hC₃.trans (le_max_left _ _),
    3 * max C₂₉ Kf, by linarith [le_max_left C₂₉ Kf], le_max_right _ _, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ h1 hhn hD hYp T hT hT₁ hTX ε hε h16 h5 h14 R
    t tΛ 𝒵 f Z Zr Zr₂ ht htΛ hZ hZ₂ hsm e χ₂ y₃ k₃ h₀ v A₀ θ 𝒜 E υ yM gM he hee Hmap
  obtain ⟨htϑ, htc₁⟩ := le_min_iff.1 ht
  have hne := hD.first.isConn.nonempty
  have ht₀ := hZ.nonneg hne
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  obtain ⟨-, k', -, Hconf⟩ := Hconf h𝔫 hM₂ h𝔱 h1 hhn hD hYp hT hT₁ hTX hε h16 h5 h14 (f := f) htϑ
    htΛ hZ hZ₂ hsm
  intro τ₀ ς B g₂ 𝔄 A' U H₁ H₂ H₃ hA₁ hA₂ τ₁ B₁ g₁ hB₁ hτ₁ hg₁ hς
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₁'⟩, ⟨hς₄, hς₄'⟩, hςK⟩ := hς
  rw [le_div_iff₀' (by positivity)] at hςK
  have hτ₀ := hA₁.nonneg hne
  obtain ⟨m₃, m₂, hm₃, hm₂₀, -, hle⟩ := hA₂.exists_le
  have hm₃₀ := hm₃.nonneg hne
  have hς₀ : 0 ≤ ς := by linarith
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ C.one_le_cast_M
  have hMς₀ := hς₀.trans hςM
  have hsum : t + 2 * τ₁ + tΛ + (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε ≤ 3 * ς := by
    have : (C₂₄ + 32000 * B₈) * (C.M : ℝ) ^ 7 * ε =
        C₂₄ * (C.M : ℝ) ^ 7 * ε + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by ring
    linarith
  -- the pair of the reference field
  obtain ⟨ϑ', 𝔄', A₁', A₁, hA₀⟩ := hB₁.exists_isFirstArgument
  have hτ₁₀ := hA₀.nonneg hne
  have hτ₁₃ : τ₁ ≤ 3 * ς := by linarith
  obtain ⟨hA₁', hA₂', -⟩ := Harg hK hMc hδ hB₈ hC₂₄ h𝔫 h1 hhn hD hε.le htc₁ hZ hA₀
    hB₁.isRealSecondBase hB₁.form_mem hB₁.gauge_mem htΛ hsum (ϑ₂ := min ϑ₁ ϑ₁')
      (le_min (by linarith) (by linarith))
  have hTg : ∀ x ∈ T, g₁ x ∈ G.carrier := fun x hx ↦ hB₁.isRealSecondBase.gauge_mem x
    (mem_sdiff.2 ⟨subset_of_distGE_compl hT₁ hx,
      h𝒳.notMem_chainNbhd_of_forall_notMem (hTX x hx) (by norm_num)⟩)
  have hone : ∀ x ∈ T, AnchorBound (g₁ x * (g₁ x)⁻¹) (3 * ς) := fun x _ ↦ by
    rw [mul_inv_cancel]
    exact anchorBound_one (by positivity)
  have hM3 : C.M * (3 * ς) = 3 * (C.M * ς) := by ring
  obtain ⟨-, hconf, -⟩ := Hconf (hA₁'.mono (le_max_left _ _) (min_le_left _ _)) (hA₂' _)
    (hB₁.mono (le_max_left _ _)) hτ₁₃ hone (by linarith)
  have hconf : h𝒳.AreConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f Z.base.toConfig 0 0 0
      ((C.pi n ℓ.ord_le).unionSites Y) ((C.pi n ℓ.ord_le).unionSites Y₂) Z Z.field₃ Z.field₂
        (3 * max C₂₉ Kf * (C.M * ς)) := by
    have : C₂₉ * (C.M * (3 * ς)) ≤ 3 * max C₂₉ Kf * (C.M * ς) := by
      have := mul_le_mul_of_nonneg_right (le_max_left C₂₉ Kf) hMς₀
      rw [hM3]
      linarith
    exact ⟨hconf.first.mono this, hconf.second.mono this⟩
  -- the given functions at the pair and at the pair of the reference field
  have hKς := mul_le_mul_of_nonneg_right (le_max_right C₂₉ Kf) hMς₀
  obtain ⟨F, hF, hk, hFe⟩ := IsSecondOutput.exists_form_secondGauge (𝒜 := 𝒜) (E := E) (υ := υ)
    (g := gM) (Hmap hA₁ hA₂ (by linarith) _ _ rfl rfl) rfl hA₂ hD hδ hCfl hCl hC₂₈ he hee ht₀ hτ₀
    htΛ he₁ hT hT₁ hTX (fun x hx ↦ ⟨hTg x hx, hg₁ x hx⟩) hKf
    (by have : 0 ≤ Kf * (C.M * ς) := by positivity
        linarith)
  obtain ⟨F', hF', hk', hFe'⟩ := IsSecondOutput.exists_form_secondGauge (𝒜 := 𝒜) (E := E) (υ := υ)
    (g := gM) (Hmap (hA₁'.mono (le_max_right _ _) (min_le_right _ _)) (hA₂' _) (by linarith) _ _ rfl
      rfl) rfl (hA₂' _) hD hδ hCfl hCl hC₂₈ he hee ht₀ hτ₁₀ htΛ he₁ hT hT₁ hTX
    (fun x hx ↦ ⟨hTg x hx, hone x hx⟩) hKf (by rw [hM3]; linarith)
  have hle : Kf * (C.M * ς) ≤ 3 * max C₂₉ Kf * (C.M * ς) := by
    have : 0 ≤ Kf * (C.M * ς) := by positivity
    linarith
  have hle' : Kf * (C.M * (3 * ς)) ≤ 3 * max C₂₉ Kf * (C.M * ς) := by
    rw [hM3]
    linarith
  have hTW : T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ ∩
      (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus) := fun x hx ↦ by
    rw [inter_chainOuterRegion_inter_eq hYp]
    exact mem_sdiff.2 ⟨subset_of_distGE_compl hT₁ hx,
      h𝒳.notMem_chainNbhd_of_forall_notMem (hTX x hx) (by norm_num)⟩
  refine ⟨hconf, _, fun x hx ↦ G.carrier.mul_mem
      ((Hmap hA₁ hA₂ (by linarith) _ _ rfl rfl).source.reference_mem _)
      (G.carrier.inv_mem (hTg x hx)),
    ⟨F, _, fun b hb ↦ ⟨(hF b hb).1, (hF b hb).2.trans hle⟩,
      fun x hx ↦ ⟨(hk x hx).1, (hk x hx).2.mono hle⟩, hFe⟩,
    ⟨F', _, fun b hb ↦ ⟨(hF' b hb).1, (hF' b hb).2.trans hle'⟩,
      fun x hx ↦ ⟨(hk' x hx).1, (hk' x hx).2.mono hle'⟩, ?_⟩⟩
  exact (hconf.second.eq.mono hTW).symm.trans hFe'

end CoreLean.WilsonLoop.Label.AreSmallOld

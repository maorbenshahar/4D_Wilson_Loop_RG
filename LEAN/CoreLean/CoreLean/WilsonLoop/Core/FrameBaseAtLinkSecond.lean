module

public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.FrameBaseAtLink
public import CoreLean.WilsonLoop.Core.LinkFamilyChain

/-!
# The second link of a chain as a base

## Main statements

* `Label.AreSmallOld.IsSecondSource.isLinkArgument` sharpens the input bound at the
  second link from the fixed threshold of `lem:chain-link` to a multiple of `M ς`.
* `MinimiserConstants.exists_isFrameBase_secondLink` applies `lem:frame-base` to the
  resulting holomorphic family on the old sequence refined on `Y₂ ∖ 𝒲₂`.

## Implementation notes

Only the bound for the exponent on layer `n` costs `M`. The other layers and the inner
form have a spacing ratio at most one. The first frame controls the fluctuation, and
`eq:second-smallness` controls the outer form after transport by the inverse of `k₃`.

## References

Core `prop:second-configuration`, `eq:second-smallness`, `lem:chain-link`, `lem:frame-base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField LocalisedSetting AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
  {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The three form bounds of `prop:second-configuration` sum to at most `(2 C₂₈ + 1) ς`.
The exponent costs at most `C₂₈ M ς` in `lem:chain-link`, including on the top layer. -/
theorem IsSecondSource.isLinkArgument {K ς : ℝ} {J : LinkArgument N C.toScales}
    {h h₀ : Site C.size → GLN} (hs : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    {Wp : Finset (Site C.size)} (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s t τ₀ tΛ ϑ e₃ m : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
    {B : FlowBase N C.toScales} {g₀ k₃ : Site C.size → GLN} {𝔄 : Form1 N C.size}
    {A : ℓ.ChainArguments N}
    {u : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hF : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ ς B u J.fluctuation k₃)
    (hA : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr Z t τ₀ tΛ ϑ e₃ ς B g₀ 𝔄 A k₃)
    (ho : J.outer = AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂)
    (hJ : (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν
      (restrict _ Z.base) Zr τ₀ m J)
    (hδ : 0 ≤ ν.rate) (hK : 0 ≤ K) (ht : 0 ≤ t + τ₀ + tΛ + (ϑ + e₃)) :
    (𝔖₂).IsLinkArgument n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hG ν
      (restrict _ Z.base) Zr τ₀ ((2 * K + 1) * ς + K * (C.M * ς)) J := by
  obtain ⟨m₃, m₂, hm₃, hm₂, hout, hle⟩ := hA.exists_le
  have hm := hm₃.nonneg hD.first.isConn.nonempty
  have hς : 0 ≤ ς := by linarith
  have hratio {i : ℕ} (hi : i ≤ n) : K * (C.spacing i / C.spacing n) * ς ≤ K * ς :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK
      ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hi))) hς
  refine { hJ with exists_le := ⟨_, _, le_rfl, fun x hx ↦ ?_, by positivity, ?_⟩ }
  · rw [ho]
    have hy := hF.weightedUnitNorm_le hD.enlargeSites_subset hδ (by positivity) x
    have hi := weightedUnitNorm_le_of_unitNorm_le hδ (by positivity : 0 ≤ K * ς) (fun y hy ↦
      ((le_add_of_nonneg_right unitHolder_nonneg).trans (hs.inner_le y hy)).trans
        (hratio (P.oldOrder_le n))) x
    linarith only [hy, hi, hout x hx, hle, hm, ht]
  · intro i hi b hb hbY
    have hempty : (𝔖₂).D'.Ω (n + 1) = ∅ :=
      DomainSeq.localisedSeq_Ω_of_lt (hR := le_rfl) (heMc_le := le_rfl) n.lt_succ_self
    rcases (DomainSeq.le_of_mem_layerBonds hempty hb).lt_or_eq with hlt | rfl
    · exact (hs.exponent_le_of_lt i hi hlt b hb hbY).trans ((hratio hlt.le).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hς C.one_le_cast_M) hK))
    · exact (hs.exponent_le b hb hbY).trans_eq (mul_assoc _ _ _)

end Label.AreSmallOld

namespace MinimiserConstants

/-- **Core `lem:frame-base` at the second link** of `prop:second-configuration`. Choose
`ϑ₄` before the cube system, with `M ς ≤ ϑ₄`. The fields and transformations witnessing
the two configurations are common to all pairs. The base of the finer setting uses
the flow gauge `g` of the second link, before transformation by `k₂`. -/
theorem exists_isFrameBase_secondLink {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      ν.IsFrameNumbers K.B₃ a → 0 ≤ ν.rate → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₈ ≥ (1 : ℝ),
        ∃ ϑfb Kfb : ℝ, 0 < ϑfb ∧ 1 ≤ Kfb ∧ 200000 * (N * (C₂₈ * ϑ₄)) ≤ 1 ∧
        ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ 𝔱 : RetainedGauge.TransportRule,
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
          (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
          (hL : 28 ≤ C.L) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx) (Wp : Finset (Site C.size)),
        1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
        (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ Wp →
        ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (t tΛ : ℝ)
          (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
          (Zr Zr₂ : MinimiserCentre G C.toScales) (Z : ℓ.ChainCentre G), t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v b →
        ∀ χ₃ χ₂, (h𝒳.firstSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y) χ₃ →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBoundaryCutoff 𝔫.cubeTest.M₁ n
            ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂ →
        ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
          (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
            (Matrix (Fin N) (Fin N) ℂ)ˣ), ∃ v A₀ θ, ∃
          (𝒜 : LinkArgument N C.toScales → Form1 N C.size)
          (E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
          (y : FlowArgument N C.toScales → Form1 N C.size)
          (g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (k₂ : LinkArgument N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
            Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        h𝒳.IsFirstConfigMap hL 𝔫 Y
          (h𝒳.IsFirstAdmissible hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁) y₃ k₃ ∧
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlowMap
          𝔫.cubeTest.hG ν ϑcol Cfl cg Cβ (restrict _ Z.base) Zr₂ t y g ∧
        (∃ υ, (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLinkMap n ((C.pi n ℓ.ord_le).unionSites Y₂)
            𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl (restrict _ Z.base) Zr₂ χ₂ 𝒜 E υ) ∧
        ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {Pr sℝ : Set 𝓔},
        HasRealPoints N Pr sℝ → ∀ {B : 𝓔 → FlowBase N C.toScales}
          {g₀ : 𝓔 → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A' : 𝓔 → Form1 N C.size}
          {A : 𝓔 → ℓ.ChainArguments N} {τ₀ ς : ℝ}, 0 ≤ τ₀ → t + τ₀ ≤ ς → C.M * ς ≤ ϑ₄ →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsFrameBaseInput
          Z.base τ₀ Pr sℝ (fun p ↦ ⟨(B p).config, (B p).form, g₀ p⟩) →
        (∀ p ∈ Pr, h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z Zr Z hr c₉ B₈
          (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ (B p) (𝔄 p) (A' p) (A p)) →
        (∀ p ∈ Pr, h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z Zr₂ Z t τ₀ tΛ
          (C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς
          (B p) (g₀ p) (𝔄 p) (A p) (k₃ (B p) (𝔄 p) (A p).form₃)) →
        (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)),
          AnalyticOnNhd ℂ (fun p ↦ ((B p).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) Pr ∧
          AnalyticOnNhd ℂ (fun p ↦ 𝔄 p b.1 b.2) Pr ∧
          AnalyticOnNhd ℂ (fun p ↦ (A p).form₃ b.1 b.2) Pr) →
        (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)),
          AnalyticOnNhd ℂ (fun p ↦ AdF1 (fun x ↦ (k₃ (B p) (𝔄 p) (A p).form₃ x)⁻¹)
            (A p).form₂ b.1 b.2) Pr) →
        (∀ p ∈ sℝ, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1
          ((C.pi n ℓ.ord_le).unionSites Y)),
          (B p).config b.1 b.2 ∈ G.carrier ∧ 𝔄 p b.1 b.2 ∈ G.lie ∧ (A p).form₃ b.1 b.2 ∈ G.lie) →
        (∀ p ∈ sℝ, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y, (B p).gauge x ∈ G.carrier) →
        (∀ p ∈ sℝ, ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1
          ((C.pi n ℓ.ord_le).unionSites Y₂)), (A p).form₂ b.1 b.2 ∈ G.lie) →
        ∀ {e e' T T' : ℕ} [NeZero T'] {he : e ≤ C.mT} {he' : e' ≤ C.mT}
          {𝔖₂ : LocalisedSetting he T he' T'} {t₂ : ℝ} {Z₂ : MinimiserCentre G C.toScales},
        IsFrameSetting 𝔖₂ (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites Y₂)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν K.B₃ a Z.base
          t t₂ Zr₂ Z₂ → t₂ ≤ ϑfb →
        ∀ J : 𝓔 → LinkArgument N C.toScales, J = (fun p ↦
          ℓ.secondPairArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₂ v A₀ θ (B p) (g₀ p) (A p)
            (y₃ (B p) (𝔄 p) (A p).form₃) (k₃ (B p) (𝔄 p) (A p).form₃)) →
        (∀ p ∈ Pr, h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε)
            (B p) (𝔄 p) (A p) (J p).fluctuation (k₃ (B p) (𝔄 p) (A p).form₃) ∧
          h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z Wp Cfl Cl (6400 * B₈ * (C.M : ℝ) ^ 7 * ε)
            (𝔄 p) (A p) (J p) (y ⟨(J p).toFlowBase, 𝒜 (J p), E (J p)⟩)
            (k₂ (J p) (ℓ.secondPairTransform P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z v (A p)
              (k₃ (B p) (𝔄 p) (A p).form₃)))) ∧
        HasFrameBaseAtLink 𝔖₂
          (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
          𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑfb Kfb Z.base t₂ Z₂
          (Kfb * (t + τ₀ + (2 + 2 * Cl) * ((2 * C₂₈ + 1) * ς + C₂₈ * (C.M * ς)))) Pr sℝ
          (fun p ↦ ⟨(J p).toFlowBase, 𝒜 (J p), E (J p)⟩) y g := by
  obtain ⟨a, ha, H⟩ := exists_isFrameBase_of_isChainLinkFamily hr hG hGc L
  obtain ⟨b, hb, H₂⟩ := exists_isSecondConfig (G := G) hr hG L
  refine ⟨a, b, ha, hb, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc h₀ h₁ hν hδ hβ hβ₁
    hc hc₁₀ hC₂₄ hbox hfl hl
  obtain ⟨δ, ϑfb, Kfb, hδ₀, hfb, hKfb, H⟩ := H cg hν hδ hfl.nonneg hl.nonneg hl.pos
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc₀, C₃, hC₃, C₂₈, hC, hN, H₂⟩ :=
    H₂ hK hMc h₀ h₁ hδ hν.bound_nonneg hβ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨ϑ₁, hϑ₁, min ϑ₄ (δ / (3 * C₂₈ + 1)), by positivity, c, hc₀, C₃, hC₃, C₂₈,
    hC, ϑfb, Kfb, hfb, hKfb, le_trans ?_ hN, ?_⟩
  · gcongr
    exact min_le_left _ _
  intro C 𝔫 h𝔫 hM 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp h1 hn hD hWp ε hε h16 h5 h14 R t tΛ
    z Zr Zr₂ Z ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y, g, 𝒜, E, υ, u, v, A₀, θ, -, -, hF, hy, hlink, -, -, hS, H₂⟩ :=
    H₂ C 𝔫 h𝔫 hM 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ Wp h1 hn hD hWp ε hε h16 h5 h14 R t tΛ z Zr
      Zr₂ Z ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  refine ⟨fun B 𝔄 H₃ ↦ y₁ (ℓ.firstFlowArgument P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z 𝒜₁ E₁ B 𝔄 H₃),
    h𝒳.firstTransform hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z 𝒜₁ E₁ υ₁ g₁, v, A₀, θ, 𝒜, E, y, g,
    h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g, hF, hy, ⟨υ, hlink⟩, ?_⟩
  intro 𝓔 _ _ Pr sℝ hp B g₀ 𝔄 A' A τ₀ ς hτ htς hςδ hB hA hA₂ hhol hhol₂ hreal hgr hreal₂
    e e' T T' _ he he' 𝔖₂ t₂ Z₂ h h₂ J hJ
  subst J
  obtain ⟨hς₄, hςδ⟩ := le_min_iff.mp hςδ
  have hout (p) (hp : p ∈ Pr) := H₂ τ₀ ς (B p) (g₀ p) (𝔄 p) (A' p) _ _ (A p) rfl rfl
    (hA p hp) (hA₂ p hp) hς₄ 7 (.inl rfl) _ _ rfl rfl
  refine ⟨fun p hp ↦ ⟨(hout p hp).firstConfig, (hout p hp).secondConfig⟩, ?_⟩
  have ht₀ := h.nonneg
  have hς := (add_nonneg ht₀ hτ).trans htς
  have hB₈ := hc.one_le
  have hfamily := Label.AreSmallOld.isChainLinkFamily_secondPairArgument hD.enlargeSites_subset
    hF (by rintro B g 𝔄 A ⟨τ, _, A', hA', -⟩; exact ⟨τ, A', A, rfl, hA'⟩) hS hp
    (fun p h ↦ ⟨τ₀, ς, A' p, hA p h, hA₂ p h, hς₄⟩)
    (fun p h ↦ (hout p h).source.isLinkArgument hD (hout p h).firstFrame (hA₂ p h) rfl
      (hout p h).linkArgument hδ hC₀.le (by positivity))
    hB.unitNorm_le hB.gauge_le (fun b hb ↦ (hhol b hb).1) (fun b hb ↦ (hhol b hb).2.1)
    (fun b hb ↦ (hhol b hb).2.2) hhol₂ (fun p h b hb ↦ (hreal p h b hb).1) hgr hB.gauge_mem
    (fun p h b hb ↦ (hreal p h b hb).2) hreal₂
  have hMς := le_mul_of_one_le_left hς C.one_le_cast_M
  rw [le_div_iff₀' (by positivity)] at hςδ
  have hsource : (2 * C₂₈ + 1) * ς + C₂₈ * (C.M * ς) ≤ δ := by
    linarith only [hςδ, mul_le_mul_of_nonneg_left hMς (by positivity : 0 ≤ 2 * C₂₈ + 1)]
  have hsmall : t + τ₀ ≤ δ := htς.trans ((le_mul_of_one_le_left hς
    (by linarith : 1 ≤ 2 * C₂₈ + 1)).trans ((le_add_of_nonneg_right (by positivity)).trans hsource))
  obtain rfl := h𝔫.r_eq
  exact H h𝔫.L_eq h h₂ hy hlink hfamily hτ hsmall (by positivity) hsource

end MinimiserConstants

end CoreLean.WilsonLoop

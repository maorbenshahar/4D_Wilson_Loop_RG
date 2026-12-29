module

public import CoreLean.WilsonLoop.Core.ThirdExistsMovesCentre
public import CoreLean.WilsonLoop.Core.ThirdLinkMove

/-!
# The data of the third link at a complex pair

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:third-exists`, "The function
`B̂_1`".  On an outer bond the data of the third link at a pair and at the centre are averages of
the second configurations `c₂` and `c₂^r`.  Both are transforms of small moves of the reference
field `U`, by transformations which are near one function with values in `G`; so their averages are
near each other.  The pair need not be real.

## Main definitions and statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsCentreBase`: a real base over the reference field for the
  first two links.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isFramedMoveOn_secondConfig`: `c₂` at a pair and
  `c₂^r` as transforms of moves of `U`, and the plaquettes of `c₂^r`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isMoveOn_bodyData_of_isFramedMoveOn`: the data of
  the third link at a complex pair are a small move of those at the centre.

## Implementation notes

* **The two bases.**  The Core compares the transformation `k₂ = h₂g₂⁻¹` at the pair with that "at
  its real part".  Here `c₂^r` is formed over a real base `W₀'` of `U`
  (`Label.AreSmallOld.IsCentreBase`), whose transformation is asked to be near that of the base `W₀`
  of the pair; both are within `τ₀` of `1` in `def:chain-base`(iii).  The base of the pair need not
  be real; if it is, it can be taken for `W₀'`.

## References

* Core, `lem:third-exists`, `prop:second-configuration`, `def:chain-pair`(iv), (v),
  `def:chain-base`, `prop:relative-average-order`(vi).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A real base for the first two links over the reference field** (Core, `def:chain-base`(iii),
where the quantities on which `W₀` depends are real): `W₀ = e^{ia₀𝐒₀}U` is a base with the constant
`τ₀` for the links on `𝖻_X^{∼2}` and `𝖻_X^{∼1}`, `𝐒₀` has its values in `𝔤`, and the transformations
of `W₀` in the two settings have theirs in `G`.  The conditions of the first link are asked at some
pair over `W₀`.  They hold for the base of a real pair, and for `W₀ = 1` at the trivial centre
(`exists_isRealFirstArgument_one`, `isRealSecondBase_one`). -/
structure IsCentreBase {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (s : ℝ) (ν : FlowNumbers) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (Zr Zr₂ : MinimiserCentre G C.toScales) {r : ℝ} (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ t τ₀ ε : ℝ) (B : FlowBase N C.toScales)
    (g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- The base of the first link. -/
  exists_isFirstArgument : ∃ ϑ₁ 𝔄 A' A, h𝒳.IsFirstArgument hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr
    (𝒵.chainAt (f X)) hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A
  /-- The base of the second link. -/
  isRealSecondBase : h𝒳.IsRealSecondBase hL 𝔫 ν X Zr₂ (𝒵.chainAt (f X)) τ₀ B g₂
  /-- The form of the base is real. -/
  form_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 3), B.form b.1 b.2 ∈ G.lie
  /-- The transformation of the base in the first link is real. -/
  gauge_mem : ∀ x ∈ ℓ.bodyDomain X 2, B.gauge x ∈ G.carrier

/-- **The second configurations at a pair and at the centre as moves of the reference field** (Core,
the proof of `lem:third-exists`, with `prop:second-configuration`).  With the constants of
`exists_secondMap_of_isSecondArgument` there are `ϑ₁, ϑ₄, c > 0` and `C₃, C₂₉ ≥ 1` with the
following property.  Let the centres of the body satisfy the hypotheses of the two propositions on
the reference field `U`.  Then there are the field `y₃` and the transformation `k₃` of the first
configuration (`IsBodyFirstMap`), such that for a pair which satisfies the hypotheses of the two
propositions at a number `ς` with `Mς ≤ ϑ₄`, and for a real base over `U` with a constant at most
`ς` (`IsCentreBase`) whose transformation in the second link is on `𝖻_X ∖ X^{∼1}` within `ς` of that
of the base of the pair,

* the fields `c₃^r`, `c₂^r` of the centre are the first two configurations at `U` and vanishing
  forms, with plaquettes at most `C₂₉Mς`;
* on `𝖻_X ∖ X^{∼1}` the second configuration at the pair and `c₂^r` are both of the form
  `(e^{ia₀F}U)^k`, with `F` in `𝔤^c`, `a_n‖F‖ ≤ C₂₉Mς`, and `k` within `C₂₉Mς` of one function with
  values in `G`. -/
theorem exists_isFramedMoveOn_secondConfig {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL₀ : 0 < L) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑl Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
          {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂
          (𝒵.chainAt (f X)) t tΛ →
        (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v a →
        ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
          (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
            (Matrix (Fin N) (Fin N) ℂ)ˣ),
          h𝒳.IsBodyFirstMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν X 𝒵 f Zr hr c₉ B₈ C₂₄
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ C₂₉ t ε ϑ₁ y₃ k₃ ∧
          ∀ {τ₀ ς : ℝ} {B : FlowBase N C.toScales}
            {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A' : Form1 N C.size}
            {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size},
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
            (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2)
            (ℓ.bodyCubes X 1) 𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
              (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
                (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) (k₃ B 𝔄 H₃) →
          ∀ {τ₁ : ℝ} {B₁ : FlowBase N C.toScales}
            {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
          h𝒳.IsCentreBase hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν X 𝒵 f Zr Zr₂ hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₁ ε B₁ g₁ → τ₁ ≤ ς →
          (∀ x ∈ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1, AnchorBound (g₂ x * (g₁ x)⁻¹) ς) →
          C.M * ς ≤ ϑ₄ →
          0 ≤ ς ∧
          h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f 𝒵.chain.base.toConfig 0 0 0
            𝒵.chain.field₃ 𝒵.chain.field₂ (C₂₉ * (C.M * ς)) ∧
          ∃ κ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x ∈ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1, κ x ∈ G.carrier) ∧
            C.IsFramedMoveOn G n (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1) 𝒵.chain.base κ
              (C₂₉ * (C.M * ς)) (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
                (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) (𝒵.chainAt (f X))
                  (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃)) ∧
            C.IsFramedMoveOn G n (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1) 𝒵.chain.base κ
              (C₂₉ * (C.M * ς)) 𝒵.chain.field₂.toConfig := by
  obtain ⟨a₁, ha₁, Hconf⟩ := exists_secondMap_of_isSecondArgument (G := G) hr hG hL₀
  obtain ⟨c₀, hc₀, Heq⟩ := AreBodyConfigsReal.exists_base_eq (G := G) hr hG hL₀
  obtain ⟨c₁, hc₁, Harg⟩ := exists_isArgument_base (G := G) hr hG hL₀
  refine ⟨min a₁ c₀, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑl Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc', C₃, hC₃, C₂₉, hC₂₉, Hconf⟩ :=
    Hconf hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀ hC₂₄ hbox hfl hl
  have hB₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  have hB₈ := hc.one_le
  have hL₁ : (0 : ℝ) < L := by exact_mod_cast hL₀
  have hC₂₉₀ : 0 < C₂₉ := one_pos.trans_le hC₂₉
  set Λ := 2 * ((L : ℝ) ^ 2 * (3 * C₂₉)) with hΛ
  have hΛ₀ : 0 < Λ := by positivity
  refine ⟨min ϑ₁ (min c₀ c₁), by positivity, min (min (ϑ₁ / 3) (ϑ₄ / 3))
    (min (min c₀ K.a₁v / Λ) (c₀ / (K.B₃ * Λ))), by positivity, c, hc', C₃, hC₃, 3 * C₂₉,
    by linarith, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 h14 R t tΛ 𝒵 f Zr Zr₂ ht htΛ hZ hZ₂ hsm
  obtain ⟨htϑ, htc₀, htc₁⟩ : t ≤ ϑ₁ ∧ t ≤ c₀ ∧ t ≤ c₁ := by simpa only [le_min_iff] using ht
  have hne := (h𝒳.areConfigDomains_bodyCubes hX).first.isConn.nonempty
  have hne₂ := (h𝒳.areConfigDomains_bodyCubes hX).second.isConn.nonempty
  have ht₀ := hZ.nonneg hne
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  obtain ⟨y₃, k₃, h₀, hmap, hh₀, Hconf⟩ := Hconf h𝔫 hM₂ h𝔱 hX hε h16 h5 h14 htϑ htΛ hZ hZ₂
    (hsm.mono (min_le_left _ _))
  refine ⟨y₃, k₃, hmap.mono hX (zero_le_one.trans hB₈) hε.le hC₂₉₀.le le_rfl (by linarith)
    (min_le_left _ _), ?_⟩
  intro τ₀ ς B g₂ 𝔄 A' U H₁ H₂ H₃ hA₁ hA₂ τ₁ B₁ g₁
    ⟨⟨ϑ', 𝔄', A₁', A₁, hA₀⟩, hB₂, hS, hg⟩ hτ₁ hg₁ hς
  simp only [le_min_iff] at hς
  obtain ⟨⟨hς₁, hς₄⟩, hςa, hςB⟩ := hς
  rw [le_div_iff₀ hΛ₀] at hςa
  rw [le_div_iff₀ (by positivity)] at hςB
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
  obtain ⟨hA₁', hA₂', hreal⟩ := Harg hK hMc hδ hB₈ hC₂₄ h𝔫 hX hε.le htc₁ hZ hA₀ hB₂ hS hg htΛ
    hsum (ϑ₂ := ϑ₁) (by linarith)
  have hT : ∀ x ∈ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1, g₁ x ∈ G.carrier := fun x hx ↦
    hB₂.gauge_mem x (h𝒳.bodyDomain_sdiff_componentNbhd_subset_sdiff_chainNbhd hX hx)
  have hMα : C₂₉ * (C.M * (3 * ς)) = 3 * C₂₉ * (C.M * ς) := by ring
  obtain ⟨hbase, hrealc⟩ := Hconf hA₁' (hA₂' _) (by linarith)
  obtain ⟨-, F₃, F₂, hF⟩ := hrealc hreal
  have hMΛ : 2 * ((L : ℝ) ^ 2 * (C₂₉ * (C.M * (3 * ς)))) = C.M * ς * Λ := by rw [hΛ]; ring
  obtain ⟨hconf, hc₂⟩ := Heq hK hMc hν₀ hν₁ hBd h𝔫 hX htc₀ hZ hZ₂
    (hsm.toHasSmallPolydisc.mono (min_le_right _ _)) hF (by positivity) (hMΛ ▸ hςa)
      (by rw [hMΛ]; linarith)
  have hbase := hbase fun x hx ↦ ⟨hT x hx, by
    rw [mul_inv_cancel]
    exact anchorBound_one (by positivity)⟩
  rw [hc₂, hMα] at hbase
  rw [hMα] at hconf
  refine ⟨hς₀, hconf, fun x ↦ h₀ x * (g₁ x)⁻¹,
    fun x hx ↦ G.carrier.mul_mem (hh₀ x) (G.carrier.inv_mem (hT x hx)), ?_, hbase⟩
  exact ((Hconf (hA₁.mono le_rfl (min_le_left _ _)) hA₂ (by linarith)).1
    fun x hx ↦ ⟨hT x hx, hg₁ x hx⟩).mono (by nlinarith)

/-- **The data of the third link at a complex pair are a small move of their centre** (Core,
`lem:third-exists`, the proof, "The function `B̂_1`": `‖B̂_1‖_∞ ≤ Kϑ₇`).  For every `η > 0` there is
`δ > 0`, depending on `G`, `r`, `L` and `η`, with the following property.  Let

* the reference field `U` and the second configuration `c₂^r` of the centre have plaquettes at most
  `δ(a₀/a_n)²` on `𝖻_X ∖ X^{∼1}`;
* `c₂^r` and the second configuration at the pair be there of the form `(e^{ia₀F}U)^k`, with `F` in
  `𝔤^c`, `a_n‖F‖ ≤ δ` and `k` within `δ` of one function with values in `G`;
* `𝐇₁` have there its values in `𝔤^c` and `a_n‖𝐇₁‖ ≤ δ`;
* the data of the component at the pair and the averages of the pair be within `δ` of those at the
  centre.

Then the data of the third link at the pair are `e^{iB}` times those of the centre, with `B` in
`𝔤^c` and `‖B‖ ≤ η`.  At a real pair this is `exists_isMoveOn_bodyData`, whose hypothesis on the
second configuration is one on its plaquettes only. -/
theorem exists_isMoveOn_bodyData_of_isFramedMoveOn {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∀ {η : ℝ}, 0 < η → ∃ δ > (0 : ℝ),
    ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G}, 𝔫.toBoundaryParams.r = r →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
        {κ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        (plaqDev 𝒵.chain.base p : ℝ) ≤ δ * (C.spacing 0 / C.spacing n) ^ 2) →
      (∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        (plaqDev 𝒵.chain.field₂ p : ℝ) ≤ δ * (C.spacing 0 / C.spacing n) ^ 2) →
      (∀ x ∈ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1, κ x ∈ G.carrier) →
      C.IsFramedMoveOn G n (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1) 𝒵.chain.base κ δ
        (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus (ℓ.bodyDomain X 1)
          (ℓ.bodyDomain X 2) (𝒵.chainAt (f X)) (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃)) →
      C.IsFramedMoveOn G n (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1) 𝒵.chain.base κ δ
        𝒵.chain.field₂.toConfig →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        H₁ b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ δ) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
        ((𝒵.chain.labelData X).toComplex i) δ
          ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
        C.bondsWithin i hi (ℓ.bodyDomain X 0)) ((Data.averages 𝔫.cubeTest.hr
          𝒵.chain.base).toComplex i) δ (C.complexAverages U i)) →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi ∩
          C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳))
        ((bodyCentre 𝒳 𝔫 X 𝒵 f).data.toComplex i) η (h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i) := by
  obtain ⟨c, hc, K, hK, Hav⟩ :=
    DomainSeq.exists_complexAverage_gaugedMove_eq_of_isFramedMoveOn hr hG L
  intro η hη
  refine ⟨min c (η / K), by positivity, ?_⟩
  intro C hCL 𝔫 hrr n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 f U H₁ H₂ H₃ κ hpU hp₂ hκ hc₂ hc₂' hH hlab havg i hi b
    hb
  subst hCL hrr
  have hδ : 0 ≤ min c (η / K) := by positivity
  have hδc := min_le_left c (η / K)
  have hδη := (le_div_iff₀' (one_pos.trans_le hK)).1 (min_le_right c (η / K))
  have hle : min c (η / K) ≤ η := (le_mul_of_one_le_left hδ hK).trans hδη
  obtain ⟨hb, hbW⟩ := mem_inter.1 hb
  have hbY := Scales.bondsWithin_mono inter_subset_left hbW
  by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · exact (isMoveOn_bodyData_of_mem_layerBonds hX hδ hlab havg i hi).mono subset_rfl hle b
      (mem_inter.2 ⟨hbℓ, hbY⟩)
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hP {F : GField G C.size} (h : ∀ p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
      (plaqDev F p : ℝ) ≤ min c (η / K) * (C.spacing 0 / C.spacing n) ^ 2) (p)
      (hp : p ∈ plaquettesIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1)) :
      (plaqDev F p : ℝ) ≤ c * (C.spacing 0 / C.spacing n) ^ 2 :=
    (h p hp).trans (mul_le_mul_of_nonneg_right hδc (sq_nonneg _))
  obtain ⟨B, hB, hBn, he⟩ := Hav rfl C.two_le_mT (D := ℓ.toDomainSeq) ℓ.ord_le
    (ℓ.Ω_of_lt _ n.lt_succ_self) (isUnion_cells_bodyDomain_sdiff_componentNbhd 0)
    ((bodyDomain_sdiff_componentNbhd_subset 0).trans
      ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3))) (hP hpU) (hP hp₂) hδ hδc hH hκ hc₂ hc₂'
      i hi hin b (bondCells_subset_bodyDomain_sdiff hL 𝔫.toBoundaryParams hb hbY hbℓ)
  refine ⟨B, hB, hBn.trans hδη, (DomainSeq.linkData_of_notMem hi hbℓ).trans (he.trans ?_)⟩
  dsimp only [bodyCentre, thirdLink, Data.toComplex_apply, DomainSeq.realLinkData]
  rw [Data.piecewise_apply_of_notMem hi hbℓ]
  rfl

end CoreLean.WilsonLoop.Label.AreSmallOld

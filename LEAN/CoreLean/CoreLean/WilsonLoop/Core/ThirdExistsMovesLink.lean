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
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isMoveOn_pairThirdData`: the data of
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
`τ₀` for the links on `Y₃` and `Y₂`, `𝐒₀` has its values in `𝔤`, and the transformations
of `W₀` in the two settings have theirs in `G`.  The conditions of the first link are asked at some
pair over `W₀`.  They hold for the base of a real pair, and for `W₀ = 1` at the trivial centre
(`exists_isRealFirstArgument_one`, `isRealSecondBase_one`). -/
structure IsCentreBase {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4))
    (s : ℝ) (ν : FlowNumbers) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Z : ℓ.ChainCentre G)
    (Zr Zr₂ : MinimiserCentre G C.toScales) {r : ℝ} (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ t τ₀ ε : ℝ) (B : FlowBase N C.toScales)
    (g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- The base of the first link. -/
  exists_isFirstArgument : ∃ ϑ₁ 𝔄 A' A,
    h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A
  /-- The base of the second link. -/
  isRealSecondBase : h𝒳.IsRealSecondBaseOn hL 𝔫 ν ((C.pi n ℓ.ord_le).unionSites Y)
    ((C.pi n ℓ.ord_le).unionSites Y₂) Zr₂ Z τ₀ B g₂
  /-- The form of the base is real. -/
  form_mem : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)),
    B.form b.1 b.2 ∈ G.lie
  /-- The transformation of the base in the first link is real. -/
  gauge_mem : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y, B.gauge x ∈ G.carrier

/-- **The second configurations at a pair and at the centre as moves of the reference field** (Core,
the proof of `lem:third-exists`, with `prop:second-configuration`).  With the constants of
`exists_secondMap_of_isSecondArgument` there are `ϑ₁, ϑ₄, c > 0` and `C₃, C₂₉ ≥ 1` with the
following property.  Let `Y₃` and `Y₂` be domains of the chain with `Y₂ ∖ 𝒲₂ ⊆ W⁺`, and `T` a union
of cells of `T^{(n)}` at the distance `(7M_c + 3)a_n` from the complement of `Y₂` which does not
meet the sets `X^{∼-2}`.  Let a centre of the chain satisfy the hypotheses of the two propositions
on the reference field `U`.  Then there are the field `y₃` and the transformation `k₃` of the first
configuration (`IsFirstMap`), such that for a pair which satisfies the hypotheses of the two
propositions at a number `ς` with `Mς ≤ ϑ₄`, and for a real base over `U` with a constant at most
`ς` (`IsCentreBase`) whose transformation in the second link is on `T` within `ς` of that of the
base of the pair,

* the fields `c₃^r`, `c₂^r` of the centre are the first two configurations at `U` and vanishing
  forms, with plaquettes at most `C₂₉Mς`;
* on `T` the second configuration at the pair and `c₂^r` are both of the form
  `(e^{ia₀F}U)^k`, with `F` in `𝔤^c`, `a_i‖F‖ ≤ C₂₉Mς`, and `k` within `C₂₉Mς` of one function with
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
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y 𝒵.box Zr
          Z t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ 𝒵.box Zr₂
          Z t tΛ →
        Z.HasSmallNumbers Zr ν.a₀v a →
        ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
          (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
            (Matrix (Fin N) (Fin N) ℂ)ˣ),
          h𝒳.IsFirstMap hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ Z 𝒵 f Zr hr c₉ B₈ C₂₄
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ C₂₉ t ε ϑ₁ y₃ k₃ ∧
          ∀ {τ₀ ς : ℝ} {B : FlowBase N C.toScales}
            {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A' : Form1 N C.size}
            {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size},
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y 𝒵.box Zr
            Z hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y
            Y₂ 𝒵.box Zr₂ Z t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
              (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
                (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) (k₃ B 𝔄 H₃) →
          ∀ {τ₁ : ℝ} {B₁ : FlowBase N C.toScales}
            {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
          h𝒳.IsCentreBase hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ 𝒵.box Z Zr Zr₂ hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₁ ε B₁ g₁ → τ₁ ≤ ς →
          (∀ x ∈ T, AnchorBound (g₂ x * (g₁ x)⁻¹) ς) →
          C.M * ς ≤ ϑ₄ →
          0 ≤ ς ∧
          h𝒳.AreConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 f Z.base.toConfig 0 0 0
            ((C.pi n ℓ.ord_le).unionSites Y) ((C.pi n ℓ.ord_le).unionSites Y₂) Z Z.field₃ Z.field₂
                (C₂₉ * (C.M * ς)) ∧
          ∃ κ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x ∈ T, κ x ∈ G.carrier) ∧
            ℓ.toDomainSeq.IsFramedMoveOn G T Z.base κ
              (C₂₉ * (C.M * ς)) (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
                ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z
                  (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃)) ∧
            ℓ.toDomainSeq.IsFramedMoveOn G T Z.base κ
              (C₂₉ * (C.M * ς)) Z.field₂.toConfig := by
  obtain ⟨a₁, ha₁, Hconf⟩ := exists_secondMap_of_isSecondArgument (G := G) hr hG hL₀
  obtain ⟨c₀, hc₀, Heq⟩ := AreConfigsReal.exists_base_eq (G := G) hr hG hL₀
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
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL Y Y₂ h1 hhn hD hYp T hT hT₁ hTX ε hε h16 h5 h14 R
    t tΛ 𝒵 f Z Zr Zr₂ ht htΛ hZ hZ₂ hsm
  obtain ⟨htϑ, htc₀, htc₁⟩ : t ≤ ϑ₁ ∧ t ≤ c₀ ∧ t ≤ c₁ := by simpa only [le_min_iff] using ht
  have hne := hD.first.isConn.nonempty
  have hne₂ := hD.second.isConn.nonempty
  have ht₀ := hZ.nonneg hne
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  obtain ⟨y₃, k₃, h₀, hmap, hh₀, Hconf⟩ := Hconf h𝔫 hM₂ h𝔱 h1 hhn hD hYp hε h16 h5 h14 htϑ htΛ hZ
      hZ₂
    (hsm.mono (min_le_left _ _))
  refine ⟨y₃, k₃, hmap.mono hne (zero_le_one.trans hB₈) hε.le hC₂₉₀.le le_rfl (by linarith)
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
  obtain ⟨hA₁', hA₂', hreal⟩ := Harg hK hMc hδ hB₈ hC₂₄ h𝔫 h1 hhn hD hε.le htc₁ hZ hA₀ hB₂ hS hg htΛ
    hsum (ϑ₂ := ϑ₁) (by linarith)
  have hTg : ∀ x ∈ T, g₁ x ∈ G.carrier := fun x hx ↦ hB₂.gauge_mem x
    (mem_sdiff.2 ⟨subset_of_distGE_compl hT₁ hx,
      h𝒳.notMem_chainNbhd_of_forall_notMem (hTX x hx) (by norm_num)⟩)
  have hMα : C₂₉ * (C.M * (3 * ς)) = 3 * C₂₉ * (C.M * ς) := by ring
  obtain ⟨hbase, hrealc⟩ := Hconf hA₁' (hA₂' _) (by linarith)
  obtain ⟨-, F₃, F₂, hF⟩ := hrealc hreal
  have hMΛ : 2 * ((L : ℝ) ^ 2 * (C₂₉ * (C.M * (3 * ς)))) = C.M * ς * Λ := by rw [hΛ]; ring
  obtain ⟨hconf, hc₂⟩ := Heq hK hMc hν₀ hν₁ hBd h𝔫 hD hYp htc₀ hZ hZ₂
    (hsm.toHasSmallPolydisc.mono (min_le_right _ _)) hF (by positivity) (hMΛ ▸ hςa)
      (by rw [hMΛ]; linarith)
  have hbase := hbase hT hT₁ hTX fun x hx ↦ ⟨hTg x hx, by
    rw [mul_inv_cancel]
    exact anchorBound_one (by positivity)⟩
  rw [hc₂, hMα] at hbase
  rw [hMα] at hconf
  refine ⟨hς₀, hconf, fun x ↦ h₀ x * (g₁ x)⁻¹,
    fun x hx ↦ G.carrier.mul_mem (hh₀ x) (G.carrier.inv_mem (hTg x hx)), ?_, hbase⟩
  exact ((Hconf (hA₁.mono le_rfl (min_le_left _ _)) hA₂ (by linarith)).1 hT hT₁ hTX
    fun x hx ↦ ⟨hTg x hx, hg₁ x hx⟩).mono subset_rfl (by
      have := mul_nonneg hC₂₉₀.le hMς₀
      linarith)

/-- **The plaquettes of the reference field** (Core, `prop:first-configuration`): under the
hypotheses of the first link on `Y` they are at most `t(a₀/a_j)²` in the part in `Ω_j` of any set
in `Y^{∼1}`, also for the sequence of the label. -/
theorem IsFirstCentre.plaqDevLE_base {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {s t : ℝ} {ν : FlowNumbers} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
    {Z : ℓ.ChainCentre G} (h : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t) (ht : 0 ≤ t)
    {T : Finset (Site C.size)}
    (hT : T ⊆ (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y)) :
    ℓ.toDomainSeq.PlaqDevLE T t Z.base :=
  (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields ht
    h.isReferenceField.mem_regularFields).plaqDevLE.mono
      (fun j ↦ (h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j)) hT le_rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The plaquettes of the second configuration in the units of the label** (Core, the proof of
`lem:third-exists`): on a set `T` off the sets `X^{∼-2}`, at the distance `(7M_c + 3)a_n` from the
complement of `Y₂`, the bound for the sequence of the second link on `Y₂` is one for the sequence of
the label. -/
theorem plaqDevLE_of_outerSeqOn {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {Y₂ T : Finset (Site C.size)} {α : ℝ}
    {F : GField G C.size} (h : (h𝒳.outerSeqOn 𝔟 hL Y₂).PlaqDevLE
      (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) α F)
    (hY₂ : Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ⊆ ℓ.supportPlus)
    (hT : DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) T Y₂ᶜ)
    (hTX : ∀ x ∈ T, ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) : ℓ.toDomainSeq.PlaqDevLE T α F :=
  fun j hj p hp ↦ h j hj p (plaquettesIn_mono (fun x hx ↦ by
    obtain ⟨hxT, hxΩ⟩ := mem_inter.1 hx
    have hxY := subset_of_distGE_compl hT hxT
    have hx₂ := h𝒳.notMem_chainNbhd_of_forall_notMem (hTX x hxT) (q := 2) (by norm_num)
    exact mem_inter.2 ⟨mem_inter.2 ⟨hxY, mem_inter.2
      ⟨mem_compl.2 hx₂, hY₂ (mem_sdiff.2 ⟨hxY, hx₂⟩)⟩⟩,
      (h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔟 (hTX x hxT) j).2
        ((mem_labelSeqOn_Ω_iff_of_distGE_compl hL 𝔟 hT hxT j).2 hxΩ)⟩) hp)

/-- **The data of the third link at a complex pair are a small move of their centre** (Core,
`lem:third-exists`, the proof, "The function `B̂_1`": `‖B̂_1‖_∞ ≤ Kϑ₇`), on a domain `Y₁` which is a
union of cells of `T^{(n)}` and contains the treated components it meets.  For every `η > 0` there
is `δ > 0`, depending on `G`, `r`, `L` and `η`, with the following property.  Let

* the reference field `U` and the second configuration `c₂^r` of the centre have plaquettes at most
  `δ(a₀/a_i)²` on the part in `Ω_i` of the boundary layer of `Y₁` (`Label.boundaryLayer`);
* `c₂^r` and the second configuration at the pair be there of the form `(e^{ia₀F}U)^k`, with `F` in
  `𝔤^c`, `a_i‖F‖ ≤ δ` and `k` within `δ` of one function with values in `G`;
* `𝐇₁` have there its values in `𝔤^c` and `a_i‖𝐇₁‖ ≤ δ`;
* the data at the pair of every component in `Y₁`, and the averages of the pair, be within `δ` of
  those at the centre.

Then the data of the third link at the pair are `e^{iB}` times those of the centre, with `B` in
`𝔤^c` and `‖B‖ ≤ η`.  At a real pair and on the body this is `exists_isMoveOn_bodyData`, whose
hypothesis on the second configuration is one on its plaquettes only. -/
theorem exists_isMoveOn_pairThirdData {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ {η : ℝ}, 0 < η → ∃ δ > (0 : ℝ),
    ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G}, 𝔫.toBoundaryParams.r = r →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {Y₁ Y₂ Y₃ : Finset (Site C.size)}
        {κ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (C.cells n ℓ.ord_le).IsUnion Y₁ →
      (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
        (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) →
      ℓ.toDomainSeq.PlaqDevLE (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁) δ Z.base →
      ℓ.toDomainSeq.PlaqDevLE (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁) δ Z.field₂ →
      (∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁, κ x ∈ G.carrier) →
      ℓ.toDomainSeq.IsFramedMoveOn G (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁) Z.base κ δ
        (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z
          (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃)) →
      ℓ.toDomainSeq.IsFramedMoveOn G (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁) Z.base κ δ
        Z.field₂.toConfig →
      (∀ b ∈ bondsIn (ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁),
        H₁ b.1 b.2 ∈ G.lieC ∧ ℓ.toDomainSeq.spacingAt b.2 * ‖H₁ b.1 b.2‖ ≤ δ) →
      (∀ X (hX : X ∈ 𝒳), (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ → ∀ i (hi : i ≤ C.k),
        G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
          ((Z.labelData X).toComplex i) δ
            ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
        C.bondsWithin i hi Y₁) ((Data.averages 𝔫.cubeTest.hr Z.base).toComplex i) δ
          (C.complexAverages U i)) →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩
          C.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus))
        ((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
          (h𝒳.pairThirdData hL 𝔫 R s 𝒵 f U H₁ H₂ H₃ Y₁ Y₂ Y₃ Z i) := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := DomainSeq.exists_isMoveOn_linkData hr hG L hη
  refine ⟨δ, hδ, ?_⟩
  intro C hCL 𝔫 hrr n ℓ P 𝒳 h𝒳 hL R s 𝒵 Z f U H₁ H₂ H₃ Y₁ Y₂ Y₃ κ hcell hY hpU hp₂ hκ hc₂ hc₂' hH
    hlab havg
  subst hrr
  exact H hCL C.two_le_mT (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le (isUnion_boundaryLayer hcell)
    fun x _ ↦ ℓ.sc_le x) hpU hp₂ hH hκ hc₂ hc₂'
    (B := fun i hi ↦ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩
      C.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus))
    (fun i hi b hb ↦ h𝒳.isMoveOn_pairLabelData_of_components hY hδ.le hlab havg i hi b
      (mem_inter.2 ⟨(mem_inter.1 hb).2, Scales.bondsWithin_mono
        (inter_subset_inter subset_rfl subset_union_left) (mem_inter.1 (mem_inter.1 hb).1).2⟩))
    fun i hi b hb hbℓ ↦ by
      obtain ⟨hb, hbW⟩ := mem_inter.1 hb
      have hbY := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono inter_subset_left hbW)
      have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
        (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
      exact bondCells_subset_boundaryLayer_of_mem_layerBonds_labelSeqOn hL 𝔫.one_le_eMc hb hbℓ
        (C.bondCells_subset hi (hcell.of_dvd (Scales.cells_side_dvd_cells hi ℓ.ord_le hin))
          hbY.1 hbY.2)

end CoreLean.WilsonLoop.Label.AreSmallOld

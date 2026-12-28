module

public import CoreLean.WilsonLoop.Core.SurfaceMoveOfFrame

/-!
# The frame in which the source of the third field is formed — `lem:cut-source-size`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame` and the proof of
`lem:cut-source-size`, "The configuration at the surface": the pair `𝒫₂` of the third field is the
transform by `𝗄₂` of the pair `𝒫'₂`, whose configuration is `e^{ia₀𝔞''}V`
(`Label.surfaceField`, `Label.surfaceForm`).  Here `𝗄₂ = k₂ṽ⁻¹` on `Y₂ ∖ 𝒲₂`, for the
transformation `k₂` of the second configuration `c₂ = W₂^{k₂}`, and `𝗄₂ = 1` on `𝒲₂`.  At the sites
next to `𝒲₂` the block of a point is the point, and `k₂ = v`, so that `𝗄₂ = 1` there and the two
parts of the pair fit together.

## Main definitions

* `Label.surfaceGauge`: `𝗄₂`.

## Main statements

* `Label.AreSmallOld.secondGauge_eq_secondFrameGauge`: `k₂ = ṽ` within `M₁a₀` of `𝒲₂`.
* `Label.AreSmallOld.IsSecondPairFrame.eqOnBondsIn_gauge_surfaceGauge`: the configuration of
  `𝒫₂` is that of `𝒫'₂`, transformed by `𝗄₂`.
* `Label.AreSmallOld.IsSecondPairFrame.isSourceFrame`: the pair `𝒫'₂` and `𝗄₂` are a frame of the
  source, so that the source at `𝒫₂` is `Ad_{𝗄₂}𝔧'`.

## Implementation notes

* **The bound of `𝗄₂`.**  The averages in the source are covariant if they lie in the charts of the
  group mean, before and after the transformation.  For this `‖k₂‖ ‖k₂⁻¹‖ ≤ K` is a hypothesis,
  with any number `K`.  For a real pair `k₂` is unitary, and `K = 1`.

## References

* Core `lem:cut-source-size`, `lem:second-pair-frame`, `def:chain-fields`, `def:chain-entries`(iii),
  `prop:second-configuration`(iv), `lem:collar-flow`(i), `lem:chain-sequences`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks SequenceOperators

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable (ℓ P 𝒳) in
/-- **The transformation `𝗄₂`** (Core `eq:second-pair-frame`): `k ṽ⁻¹` off `𝒲₂` and `1` on `𝒲₂`,
for the transformation `k = k₂` of the second configuration. -/
def surfaceGauge (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Site C.size) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  if x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2 then 1 else k x * (ℓ.secondFrameGauge P 𝒳 Y v x)⁻¹

theorem surfaceGauge_of_mem {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size}
    (hx : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2) : ℓ.surfaceGauge P 𝒳 Y v k x = 1 :=
  ite_eq_left hx

theorem surfaceGauge_of_notMem {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size}
    (hx : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2) :
    ℓ.surfaceGauge P 𝒳 Y v k x = k x * (ℓ.secondFrameGauge P 𝒳 Y v x)⁻¹ :=
  ite_eq_right hx

namespace AreSmallOld

variable [NeZero N] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

section Gauge

variable [CompactSpace G.carrier] {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Zr : MinimiserCentre G C.toScales} {J : LinkArgument N C.toScales}
  {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
  {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`k₂ = v` at the sites next to `𝒲₂`** (Core, the proof of `lem:cut-source-size`: "`k₂(x) =
h₂(x)g₂(x)⁻¹ = v(x)`"): a site within `M₁a₀` of `𝒲₂` lies outside the first domain of the second
link, so that it is its own block and `g₂ = 1` there, it is not an end of a boundary bond, so that
`υ = 1`, and it lies in `𝒵''`, where the transformation `h` of the link is `v`. -/
theorem secondGauge_eq_secondFrameGauge {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {ϑcol ϑf ϑ Cl Cfl cg t τ₀ s s' : ℝ} {Cβ : ℝ → ℝ} {χ : Site C.size → ℝ} {y : Form1 N C.size}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {A : ℓ.ChainArguments N}
    {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : SupportField G (𝔖₂).X}
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Cubes.IsConn Y₂)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hlink : (𝔖₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U Zr χ τ₀ s
      J (𝒜 J) (E J) (υ J))
    (hfl : (𝔖₂).IsCollarFlow hG ν Cfl cg Cβ U Zr t τ₀ ⟨J.toFlowBase, 𝒜 J, E J⟩ y
      (g ⟨J.toFlowBase, 𝒜 J, E J⟩)) {x : Site C.size} (hx : x ∈ (𝔖₂).Y)
    (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 𝔫.toBoundaryParams.M₁) :
    h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J (ℓ.secondPairTransform P 𝒳 𝔫 R s' z v A k₃) x =
      ℓ.secondFrameGauge P 𝒳 Y₂ v x := by
  have hΩ := notMem_secondSetting_Ω_one (h𝒳 := h𝒳) (hL := hL) h1 hn hYc hY hxW
  have hbc : bc (𝔖₂).D'.toDomSeq x = x := (mem_detB_iff_bc_eq _ x).1
    (mem_detB_of_sc_eq_zero _ (Nat.le_zero.1 (DomainSeq.sc_le_of_notMem hΩ)))
  obtain ⟨hxY, -⟩ := mem_sdiff.1 hx
  -- the site lies in `𝒵''` and in a box
  obtain ⟨X₀, -, hX₀⟩ :=
    h𝒳.exists_treatedBox_of_mem_siteNbhd hL 𝔫.toBoundaryParams.eMc_add_two_le hxW
  have hxZ : x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 :=
    h𝒳.chainNbhd_three_subset_chainReducedRegion (hX₀ x (by
      have h₁ := 𝔫.toBoundaryParams.M₁_le
      have h₂ : C.L ^ 𝔫.toBoundaryParams.eMc ≤
          C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
        Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)
      rw [dinf_self]
      omega)).2
  have hxB := h𝒳.chainReducedRegion_subset_treatedBoxRegion hxZ
  obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 hxB
  have hXY := hY X hX ⟨_, mem_inter.2 ⟨mem_unionSites.1
    ((h𝒳 X hX).treatedBox_subset_unionSites hxX), mem_unionSites.1 hxY⟩⟩
  -- it is no end of a boundary bond
  have hυ : υ J (bc (𝔖₂).D'.toDomSeq x) = 1 := by
    refine hlink.factor_eq_one x hx fun i hi b hb ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    have hin : i ≤ n := le_of_mem_layerBonds_outerSeqOn (mem_sdiff.1 hb₁).1
    have key {w w' : Site (C.cellNum i)} (hw : w = b.2 ∨ w = b.2 + unit _ b.1)
        (hw' : (C.cells i hi).centre w' ∈ C.bondCells hi b)
        (h : (C.cells i hi).centre w' = x) :
        (C.cells i hi).centre w ∉ (𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂) := by
      refine h𝒳.notMem_boundarySites_of_dinf_le hY hxB hxY (h ▸
        (C.dinf_centre_le_of_mem_bondCells hw' hw).trans ?_)
      have := Nat.pow_le_pow_right C.L_pos hin
      omega
    rw [hbc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (Scales.mem_bondsMeeting.1 hb₂).elim
        (key (.inl rfl) (C.centre_mem_bondCells_left hi b) h)
          (key (.inr rfl) (C.centre_mem_bondCells_left hi b) h)
    · exact (Scales.mem_bondsMeeting.1 hb₂).elim
        (key (.inl rfl) (C.centre_mem_bondCells_right hi b) h)
          (key (.inr rfl) (C.centre_mem_bondCells_right hi b) h)
  rw [secondGauge, hυ, hbc, hfl.gauge_eq_one x hx hΩ, secondPairTransform,
    secondTransform_of_mem hxZ, secondFrameGauge_of_mem hX hXY hxX, mul_one, inv_one, mul_one]

end Gauge

variable {U : GField G C.size} {A y : Form1 N C.size} {θ' : Site C.size → ℝ}
  {B : FlowBase N C.toScales} {β K t τ₀ ς s₂ sh : ℝ} {c₂ U₂ : Config N C.size}

namespace IsSecondPairFrame

omit [NeZero N] in
/-- **`𝒫₂` is the transform of `𝒫'₂` by `𝗄₂`** (Core `eq:second-pair-frame`), its configuration: on
the bonds of `Y₂ ∖ 𝒲₂` this is `c₂ = W₂^{k₂} = (e^{ia₀𝔞''}U')^{𝗄₂}`, and on the bonds with an end
in `𝒲₂` both sides are `U₂`, since `𝗄₂ = 1` at their ends. -/
theorem eqOnBondsIn_gauge_surfaceGauge
    (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh)
    (hc₂ : EqOnBondsIn (𝔖₂).Y c₂ ((expMul (C.spacing 0 : ℂ) y B.config).gauge k))
    (hk : ∀ x ∈ (𝔖₂).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 →
      k x = ℓ.secondFrameGauge P 𝒳 Y₂ v x) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂) (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂)
      ((expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)
        (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂)).gauge (ℓ.surfaceGauge P 𝒳 Y₂ v k)) := by
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  by_cases hbo : b ∈ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳)
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hbo
    rw [chainOuterRegion, mem_compl] at h₁ h₂
    have hbY : b ∈ bondsIn
        ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) :=
      mem_bondsIn.2 ⟨mem_sdiff.2 ⟨hb₁, h₁⟩, mem_sdiff.2 ⟨hb₂, h₂⟩⟩
    have h := H.gauge_eq b hbY
    rw [eqOnBondsIn_cutPairConfig b hbo, hc₂ b hbY]
    simp only [Config.gauge] at h ⊢
    rw [surfaceGauge_of_notMem h₁, surfaceGauge_of_notMem h₂]
    have e : expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)
        (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂) b.1 b.2 =
        expMul (C.spacing 0 : ℂ) (ℓ.secondFrameForm P 𝒳 Y₂ θ' v y B.form A)
          (ℓ.secondFrameField P 𝒳 Y₂ θ' v A U.toConfig) b.1 b.2 := by
      rw [expMul, expMul, surfaceForm, Form1.ofBondsIn_of_mem _ hbY, surfaceField,
        eqOnBondsIn_cutPairConfig b hbo]
    rw [e, ← h]
    group
  · have h₁ {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂)
        (hxW : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1) :
        ℓ.surfaceGauge P 𝒳 Y₂ v k x = 1 := by
      by_cases h : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
      · exact surfaceGauge_of_mem h
      · rw [surfaceGauge_of_notMem h, hk x (mem_sdiff.2 ⟨hx, h⟩) hxW, mul_inv_cancel]
    have hends : b.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 ∧
        b.2 + unit _ b.1 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 := by
      rw [mem_bondsIn, chainOuterRegion, mem_compl, mem_compl, ← not_or, not_not] at hbo
      rcases hbo with h | h
      · exact ⟨subset_siteNbhd _ _ h, mem_siteNbhd.2 ⟨_, h, dinf_add_unit _ _⟩⟩
      · exact ⟨mem_siteNbhd.2 ⟨_, h, dinf_self_add_unit _ _⟩, subset_siteNbhd _ _ h⟩
    have hbY : (b.1, b.2) ∉ bondsIn
        ((C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2) := fun h ↦
      hbo (bondsIn_mono (fun x hx ↦ mem_compl.2 (mem_sdiff.1 hx).2) h)
    simp only [Config.gauge]
    rw [h₁ hb₁ hends.1, h₁ hb₂ hends.2, one_mul, inv_one, mul_one, expMul, surfaceForm,
      Form1.ofBondsIn_of_notMem _ hbY, smul_zero, expU_zero, one_mul, surfaceField,
      cutPairConfig, cutPairConfig, ite_eq_right hbo, ite_eq_right hbo]

/-- **The pair `𝒫'₂` and the transformation `𝗄₂` are a frame of the source** (Core, the proof of
`lem:cut-source-size`, "The source in the frame"), from `lem:second-pair-frame`: for the second
configuration `c₂ = W₂^{k₂}` with its current `𝕁₂`, the configuration `U₂` of the fields of the
term, and `k₂ = ṽ` next to `𝒲₂`.  If the bound `r` of `𝔞''` is at most the radius `a` of the charts
for the bound `Kc` of `𝗄₂`, then the averages in the source are covariant.  So
`IsSourceFrame.pairSource_apply` gives the source at `𝒫₂` as `Ad_{𝗄₂}𝔧'`. -/
theorem isSourceFrame [CompactSpace G.carrier]
    (H : h𝒳.IsSecondPairFrame hL 𝔫 Y₂ U v A θ' y B β K t τ₀ ς s₂ sh)
    (hM₁ : 5 ≤ 𝔫.toBoundaryParams.M₁) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂)
    (hV : IsGField G (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂))
    (hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P.toOperationParams 𝒳 2), U₂ b.1 b.2 = 1) (hβ : 0 ≤ β)
    (hr : 0 ≤ K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n)))
    (hc₂ : EqOnBondsIn (𝔖₂).Y c₂ ((expMul (C.spacing 0 : ℂ) y B.config).gauge k))
    (hk : ∀ x ∈ (𝔖₂).Y, x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) 1 →
      k x = ℓ.secondFrameGauge P 𝒳 Y₂ v x)
    (hv : ∀ x, v x ∈ G.carrier) (hkG : ∀ x ∈ (𝔖₂).Y, k x ∈ G.lieCStabilizer) {Kc a : ℝ}
    (hkn : ∀ x ∈ (𝔖₂).Y, ‖(k x : Matrix (Fin N) (Fin N) ℂ)‖ *
      ‖(((k x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Kc)
    (hchart : HasGaugeCharts G C.L Kc a) (ha : 0 ≤ a)
    (hra : 2 * (K * (sh + ς * (C.spacing (P.oldOrder n) / C.spacing n))) ≤ a)
    {θ θ₁ : Site C.size → ℝ}
    (hθ : ℓ.IsChainCut P.toOperationParams 𝒳 𝔫.toBoundaryParams.eMc θ θ₁) {J₂ : Form1 N C.size}
    (hJ₂ : ∀ b ∈ innerBondsIn (𝔖₂).Y,
      J₂ b.1 b.2 = current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG c₂ b.1 b.2) :
    h𝒳.IsSourceFrame 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)
      (ℓ.cutPairConfig P.toOperationParams 𝒳 c₂ U₂)
      (ℓ.cutPairEntry P.toOperationParams 𝒳 𝔫.cubeTest.hG θ c₂ U₂ J₂)
      (ℓ.surfaceGauge P 𝒳 Y₂ v k)
      (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)
        (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂))
      (fun μ x ↦ (θ x : ℂ) • current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
          (expMul (C.spacing 0 : ℂ) (ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A)
            (ℓ.surfaceField P 𝒳 Y₂ θ' v A U.toConfig U₂)) μ x +
        (1 - θ x : ℂ) • AdF1 (ℓ.secondFrameGauge P 𝒳 Y₂ v)
          (current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (expMul (C.spacing 0 : ℂ) y B.config)) μ x) := by
  have hcfg := H.eqOnBondsIn_gauge_surfaceGauge (U₂ := U₂) hc₂ hk
  have hmove := H.isSurfaceMove hM₁ hY hV hU₂ hβ hr
  have hρ : 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hball {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂)
      (h9 : x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) :
      siteNbhd {x} (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) ⊆
        (C.pi n ℓ.ord_le).unionSites Y₂ :=
    h𝒳.siteNbhd_subset_unionSites 𝔫.toBoundaryParams hL hY (mem_inter.2 ⟨hx, h9⟩)
  have hstab {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₂) :
      ℓ.surfaceGauge P 𝒳 Y₂ v k x ∈ G.lieCStabilizer := by
    by_cases h : x ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2
    · exact surfaceGauge_of_mem h ▸ one_mem _
    · rw [surfaceGauge_of_notMem h]
      exact mul_mem (hkG x (mem_sdiff.2 ⟨hx, h⟩))
        (inv_mem (GaugeGroup.carrier_le_lieCStabilizer (secondFrameGauge_mem hv x)))
  refine ⟨fun x hx h9 ↦ hcfg.mono (hball hx h9), fun x hx h9 μ ↦ ?_,
    fun x hx h9 z hz ↦ hstab (hball hx h9 hz), fun c hc x hx hxc ↦ ?_⟩
  · refine cutPairEntry_apply_eq_Ad
      (hcfg.mono ((siteNbhd_mono subset_rfl hρ).trans (hball hx h9)))
      (fun z hz ↦ hstab (hball hx h9 (siteNbhd_mono subset_rfl hρ hz))) fun hθx ↦ ?_
    -- off the plateau of `θ` the plaquettes of the bond lie in `Y₂ ∖ 𝒲₂`
    have hsub : siteNbhd {x} 1 ⊆ (𝔖₂).Y := fun z hz ↦ mem_sdiff.2
      ⟨hball hx h9 (siteNbhd_mono subset_rfl hρ hz), fun hzW ↦ hθx (hθ.eq_one x (by
        obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
        obtain rfl := mem_singleton.1 hw
        exact mem_siteNbhd.2 ⟨z, hzW, (dinf_comm _ _).trans_le (hzw.trans (by omega))⟩))⟩
    have hin := mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ
    have hxY := hsub (subset_siteNbhd _ _ (mem_singleton_self x))
    rw [hJ₂ (μ, x) (innerBondsIn_mono hsub hin),
      current_congr_of_eqOnBondsIn _ _ (hc₂.mono hsub) hin,
      current_gauge_apply_of_mem_lieCStabilizer _ _ _ fun z hz ↦ hkG z (hsub hz),
      surfaceGauge_of_notMem (mem_sdiff.1 hxY).2, AdF1, ← Ad_mul, inv_mul_cancel_right]
  · have hcells := bondCells_subset_surfaceSites 𝔫.one_le_eMc hY hc hx hxc
    refine isGaugeChartAt_of_eq_expMul_one hchart ha (A := ℓ.surfaceForm P 𝒳 Y₂ θ' v y B.form A) hc
      (fun b hb ↦ ?_) fun z hz ↦ ?_
    · obtain ⟨hbT, hbW⟩ := mem_sdiff.1 (hcells (mem_bondsIn.1 hb).1)
      refine ⟨?_, (hmove.mul_norm_le (by linarith) hbT b.1).trans hra⟩
      rw [expMul, expMul, hmove.eq_one b (fun h ↦ hbW (mem_bondsIn.1 h).1) hbT]
      rfl
    · obtain ⟨hzT, hzW⟩ := mem_sdiff.1 (hcells hz)
      have hu : ∀ {u : (Matrix (Fin N) (Fin N) ℂ)ˣ}, u ∈ G.carrier →
          ‖(u : Matrix (Fin N) (Fin N) ℂ)‖ = 1 := fun hu ↦
        CStarRing.norm_of_mem_unitary (G.unitary _ hu)
      have hvz := secondFrameGauge_mem (ℓ := ℓ) (P := P) (𝒳 := 𝒳) (Y := Y₂) hv z
      rw [surfaceGauge_of_notMem hzW, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
      refine (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _)
        (by positivity)).trans ?_
      rw [hu (inv_mem hvz), hu hvz, mul_one, one_mul]
      exact hkn z (mem_sdiff.2 ⟨(mem_inter.1 hzT).1, hzW⟩)

end IsSecondPairFrame

end AreSmallOld

end Label

end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.ChainBaseGauge
public import CoreLean.WilsonLoop.Core.ThroughAssemblyBoundary
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChainNumbers
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamilyLabel
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFiner
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFinerGauges

/-!
# The third pair as a base of a chain of a lower order (Core `prop:third-pair-base`)

The third pair `(R, 𝕁_R)` of an operation is an argument of the operations of the lower orders.
This file proves that a transform `(U_R^{u^♭}, R^{u^♭})` of its gauge field and its configuration by
a gauge transformation `u^♭` with values in `G` is a base for the chain of such an operation.

## Main statements

* `isTwoUnitBoundAt_of_unitNorm_le`: the first condition of `eq:base` alone, as bounds in two units.
* `LocalisedSetting.IsRefinement.mem_enlargeSites_of_spacing_mul_dinf_le`: the sites which the
  conditions at a site of a domain read.
* `Label.IsThirdPairOperation.exists_gaugeField_and_centreGauge`: the gauge field `U_R` and the
  values of `u^♭` at the centres of the blocks, as objects with values in `G`.
* `Label.IsThirdPairFamily.exists_isChainBase`: **`prop:third-pair-base`**.

## Implementation notes

* **The transformation `u^♭`** is `DomainSeq.axialGaugeAt`: the one which takes `U_R` to the axial
  gauge of the new sequence of the second operation, with the values `s` of `eq:third-base-centres`
  (`ThirdPairData.centreGauge`) at the centres of the blocks.
* **The constants.**  With `α_R = α + K_t(𝔢^b + 𝔢_h)𝗐^♭` they are `t^♭ = C_R α_R` and
  `τ^♭ = K_t(1 + B₃ + B₆)(C_R α_R + σ^♭)`: `eq:third-pair-base-constants`, where the numbers `C_R`,
  `B₃` and `B₆` of the theorems are not absorbed in `K_tp`.
* **The condition (b)** is asked, as in the Core, with the units of the new sequence for the field
  and its first differences on `Y₃^{♭∼}`, and with the units and the spacings of each of the three
  settings for the Hölder condition on its domain.
* **The neighbours.**  The first differences at a site read the form on the bonds at its neighbours.
  The general form uses `ThirdPairData.baseForm` to continue across a shared boundary.
  The original theorem follows when the two extra steps are in `Y₁`.

## References

* Core, `prop:third-pair-base`, `eq:third-pair-base-constants`, `def:chain-base`, `eq:base`,
  `def:chain-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports SupportField DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The first condition as a condition in two units -/

omit [NeZero N] in
/-- **The first condition of `eq:base` is the case of a spacing smaller than a bond** of the bounds
in two units: no other site is within such a spacing. -/
theorem isTwoUnitBoundAt_of_unitNorm_le {S : Scales} {U : Config N S.size} {c : Form1 N S.size}
    {a b β m : ℝ} {x : Site S.size} (h : unitNorm U c a x ≤ m) (hm : 0 ≤ m) (hb₀ : 0 ≤ b)
    (hb : b < S.spacing 0) : IsTwoUnitBoundAt S U c a b β x m := by
  refine ⟨h, fun z γ hγ hz ↦ ?_⟩
  have h₀ := S.spacing_pos 0
  have hd : d1 x z = 0 := by
    by_contra! hd
    have : (1 : ℝ) ≤ d1 x z := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
    nlinarith
  obtain rfl : γ = [] := List.length_eq_zero_iff.1 (hγ.2.2.trans hd)
  obtain rfl : x = z := hγ.2.1
  have : gradIncrement U c x x [] = 0 := by simp [gradIncrement]
  rw [this, mul_zero]
  exact mul_nonneg hm (Real.rpow_nonneg (div_nonneg (mul_nonneg h₀.le (Nat.cast_nonneg _)) hb₀) _)

/-! ### The sites which the conditions at a site of a domain read -/

omit [NeZero N] in
/-- The sites within the spacing and two bonds of a site of `Λ` lie in `Λ^∼`, for cubes of a side of
at least `a_n` and two bonds. -/
theorem LocalisedSetting.IsRefinement.mem_enlargeSites_of_spacing_mul_dinf_le {S : Scales}
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
    {M₁ n : ℕ} {g : CubeGrid S.size} {Y₀ Λ : Finset (Site S.size)} (h : 𝔖.IsRefinement M₁ n g Y₀)
    (hg : S.L ^ n + 2 ≤ g.side) {x z : Site S.size} (hx : x ∈ Λ)
    (hz : S.spacing 0 * dinf x z ≤ 𝔖.D'.spacingAt x + 2 * S.spacing 0) :
    z ∈ g.enlargeSites 1 Λ := by
  refine g.siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨x, hx, ?_⟩)
  have h0 := S.spacing_pos 0
  have hj : 𝔖.D'.toDomSeq.sc x ≤ n := (𝔖.sc_le x).trans (not_lt.1 fun hlt ↦ by
    simpa [h.Ω_succ] using 𝔖.D.Ω_anti (Nat.succ_le_of_lt hlt)
      (𝔖.D.mem_toDomSeq_Ω.1 (𝔖.D.toDomSeq.mem_sc x)))
  have hsp := S.spacing_zero_mul_div_spacing (S.L ^ 𝔖.D'.toDomSeq.sc x) (𝔖.D'.toDomSeq.sc x)
  have hLj : (0 : ℝ) < S.L ^ 𝔖.D'.toDomSeq.sc x := pow_pos (Nat.cast_pos.2 S.L_pos) _
  rw [div_self hLj.ne', div_eq_one_iff_eq (S.spacing_pos _).ne'] at hsp
  have hd : (dinf x z : ℝ) ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 := by
    refine le_of_mul_le_mul_left (hz.trans_eq ?_) h0
    rw [DomainSeq.spacingAt, ← hsp]
    ring
  have hd' : dinf x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 := by exact_mod_cast hd
  have := Nat.pow_le_pow_right S.L_pos hj
  rw [dinf_comm, mul_one]
  omega

namespace Label

variable {G : GaugeGroup N} [CompactSpace G.carrier] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

omit [NeZero N] in
/-- **The gauge field `U_R` and the values `s` of `u^♭` at the centres of the blocks** (Core,
`prop:third-pair-base`, `eq:third-base-centres`) have their values in `G`, for a function `h₀` with
values in `G`. -/
theorem IsThirdPairOperation.exists_gaugeField_and_centreGauge {hG : G.LieInput} {eMc : ℕ}
    {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size} {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size}
    {v : Site C.size → GLN} {w : Site C.size → G.carrier}
    {h' : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {D : ThirdPairData N C.toScales}
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h' D)
    (ρ : ℕ) (h₀ : Site C.size → G.carrier) :
    ∃ (F : GField G C.size) (s : Site C.size → G.carrier), F.toConfig = D.gaugeField ∧
      ∀ y, (s y : GLN) = D.centreGauge ρ (fun z ↦ (h₀ z : GLN)) y := by
  obtain ⟨F, hF⟩ : ∃ F : GField G C.size, F.toConfig = D.gaugeField :=
    ⟨fun μ x ↦ ⟨_, h.isGField_gaugeField G.isClosed_mats μ x⟩, rfl⟩
  exact ⟨F, fun y ↦ ⟨_, ThirdPairData.centreGauge_mem h.isThirdPairInside.realGauge_mem
    h.isThirdPairInside.surfaceGauge_mem
    (h.isThirdPairData.boxGauge_mem h.isSecondBoxes.gauge_mem) (fun z ↦ (h₀ z).2) y⟩, hF,
    fun _ ↦ rfl⟩

/-- **`prop:third-pair-base`** (Core): there are `ρ > 0` and `Kt ≥ 1`, which depend on `G`, `L` and
`r_G` only, with the following property.  Let `(R, 𝕁_R)` be the third pair of an operation, for a
holomorphic family of arguments (`IsThirdPairFamily`), and let a second operation of an order
`n' ≤ n` with `h ≥ 1` have the domains `Y₁'`, `Y₂'`, `Y₃'` and `Y'` of `def:chain-pair`, with
`Y' ⊂ Y₁ ∩ W`, such that at the sites of `Y'` the index of the layer of its new sequence is at most
that of the label of the first operation.  Suppose the following.

* (a) Outside `𝒲₂`, farther than `9M_c a_h` from it, the gauge field of the base, and in `𝒲₂` the
  background of the term, are regular on `Y'` in the units of the new sequence of the second
  operation with the constant `α`.
* (b) The field `A'₁` of the frame of the third configuration satisfies the first condition of
  `eq:base` on `Y₃^{♭∼}`, and the third on the domains of the three settings, with constant `σ`,
  at sites farther than `(9M_c - 2)a_h` from `𝒲₂`.
* (c) The numbers are small (`MinimiserConstants.IsThirdBaseSmall`).

Let `F = U_R` as a gauge field, and let `u = u^♭` take it to the axial gauge of the new sequence of
the second operation, with the values `s` of `eq:third-base-centres` at the centres of the blocks.
Then `U^♭ = U_R^{u^♭}` and `W^♭ = R^{u^♭} = e^{ia₀𝐒^♭}U^♭`, using `baseForm`, form a base
for the chain of the second operation with the constants `t^♭ = C_R α_R` and
`τ^♭ = Kt(1 + B₃ + B₆)(C_R α_R + σ)`, where `α_R = α + Kt(𝔢^b + e)𝗐^♭`. -/
theorem IsThirdPairFamily.exists_isChainBase_baseForm (G : GaugeGroup N) [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) : ∃ ρ Kt : ℝ, 0 < ρ ∧ 1 ≤ Kt ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {C : CubeSystem} {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {Y : Finset (C.pi n ℓ.ord_le).Idx} {𝔟 : BoundaryParams C G} {W : Finset (Site C.size)}
      {ν : FlowNumbers} {β' t e eb α₀ q ε α σ : ℝ} {V : Config N C.size}
      {Z : MinimiserCentre G C.toScales} {h₀ : Site C.size → G.carrier}
      {D : ThirdPairData N C.toScales} {Q sℝ : Set E} {c : E → Config N C.size}
      {k w : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₁ : E → Form1 N C.size} {n' : ℕ}
      {ℓ' : Label C n'} {P' : OperationParams} {𝒳' : Finset (Finset (C.pi n' ℓ'.ord_le).Idx)}
      {Y₁ Y₂ Y₃ : Finset (C.pi n' ℓ'.ord_le).Idx} {Y' : Finset (Site C.size)}
      {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers} {cR CR : ℝ} {B₄ : ℝ → ℝ}
      {F : GField G C.size} {s u : Site C.size → G.carrier},
      ℓ.IsThirdPairFamily P 𝒳 Y 𝔟 W ((1 + ν.βd) / 2) β' t e eb α₀ q ν.a₀v ε V Z h₀ D Q sℝ c k w
        A₁ → Q.Nonempty →
      ∀ (h𝒳' : ℓ'.AreSmallOld P' 𝒳') (hL : 28 ≤ C.L), C.L = L → 𝔟.r = r →
      -- the numbers of the theorems
      𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd →
      K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR → 1 ≤ CR → K.HasRootBoxGauges 𝔟.hG B₄ →
      ν.βd ∈ Set.Ioo (-1 : ℝ) 1 → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.bound = Kd.B₆ →
      ν.a₀v ≤ ρ → ν.bound * ν.radius ≤ ρ →
      -- the second operation
      n' ≤ n → C.L ≤ C.R n' → 1 ≤ P'.oldOrder n' → P'.oldOrder n' < n' →
      ℓ'.IsConfigDomain 𝒳' Y₁ → ℓ'.IsConfigDomain 𝒳' Y₂ → Cubes.IsConn Y₃ →
      ℓ'.HasChainCollars 𝔟 ((C.pi n' ℓ'.ord_le).unionSites Y₁)
        ((C.pi n' ℓ'.ord_le).unionSites Y₂) ((C.pi n' ℓ'.ord_le).unionSites Y₃) Y' →
      Y' ⊆ (C.pi n ℓ.ord_le).unionSites Y ∩ W →
      (∀ x ∈ Y', (h𝒳'.chainNewSeq hL).toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc x) →
      -- the minimiser of the sequence of the label
      (∃ hM₁, (ℓ.labelSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) W).IsSupport K.eM₁ hM₁ K.R₂) →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).IsRegularCentre 𝔟.hr 𝔟.hG
        ((C.pi n ℓ.ord_le).unionSites Y ∩ W) ν.a₀v ν.a₁v Z → 0 ≤ Z.bound →
      Z.bound * Z.radius ≤ ρ →
      -- the gauge field `U_R` and the transformation `u^♭`
      F.toConfig = D.gaugeField →
      (∀ y, (s y : GLN) = D.centreGauge (5 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)
        (fun z ↦ (h₀ z : GLN)) y) →
      u = (h𝒳'.chainNewSeq hL).axialGaugeAt (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr s F →
      -- the condition (a)
      IsUnitRegularOn C.toScales 𝔟.hG (Y' \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) (h𝒳'.chainNewSeq hL).spacingAt α D.base →
      IsUnitRegularOn C.toScales 𝔟.hG (Y' ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (h𝒳'.chainNewSeq hL).spacingAt α V →
      -- the condition (b)
      (∀ p ∈ Q, ∀ x ∈ (C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃),
        x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        unitNorm D.base (A₁ p) ((h𝒳'.chainNewSeq hL).spacingAt x) x ≤ σ) →
      (∀ p ∈ Q, ∀ 𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27,
        (𝔖 = h𝒳'.firstSetting 𝔟 hL ((C.pi n' ℓ'.ord_le).unionSites Y₃) ∨
          𝔖 = h𝒳'.secondSetting 𝔟 hL ((C.pi n' ℓ'.ord_le).unionSites Y₂) ∨
          𝔖 = h𝒳'.thirdSetting 𝔟 hL ((C.pi n' ℓ'.ord_le).unionSites Y₁)) →
        ∀ x ∈ 𝔖.Y, x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        IsTwoUnitBoundAt C.toScales D.base (A₁ p) (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
          ((1 + ν.βd) / 2) x σ) →
      -- the condition (c)
      0 ≤ α → 0 ≤ σ → 0 ≤ ε → 0 ≤ q → e ≤ ρ → eb ≤ ρ → α₀ ≤ ρ → q ≤ ρ →
      K.IsThirdBaseSmall Kd ν cR CR C.M ρ Kt
        (α + Kt * (eb + e) * ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt) σ ε →
      h𝒳'.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y' Q sℝ (F.gauge u)
          (fun p ↦ AdF1 (fun x ↦ (u x : GLN)) ((D.withThird (c p) (k p) (w p)).baseForm
              ((C.pi n ℓ.ord_le).unionSites Y)
              ((C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃)) (A₁ p)))
          (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃))
          (CR * (α + Kt * (eb + e) *
            ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt))
          (Kt * (1 + K.B₃ + ν.bound) * (CR * (α + Kt * (eb + e) *
            ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt) + σ)) ∧
        ∀ p ∈ Q, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y)
          (expMul (C.spacing 0 : ℂ)
            (AdF1 (fun x ↦ (u x : GLN)) ((D.withThird (c p) (k p) (w p)).baseForm
              ((C.pi n ℓ.ord_le).unionSites Y)
              ((C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃)) (A₁ p)))
            (F.gauge u).toConfig)
          ((D.withThird (c p) (k p) (w p)).config.gauge fun x ↦ (u x : GLN)) := by
  rcases Nat.eq_zero_or_pos L with hL₀ | hL₀
  · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
    intro E _ _ C n ℓ P 𝒳 Y 𝔟 W ν β' t e eb α₀ q ε α σ V Z h₀ D Q sℝ c k w A₁ n' ℓ' P' 𝒳' Y₁ Y₂ Y₃
      Y' K Kd cR CR B₄ F s u _ _ _ hL hCL
    omega
  by_cases hGc : G.carrier ≤ G.complexified
  swap
  · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
    intro E _ _ C n ℓ P 𝒳 Y 𝔟 W ν β' t e eb α₀ q ε α σ V Z h₀ D Q sℝ c k w A₁ n' ℓ' P' 𝒳' Y₁ Y₂ Y₃
      Y' K Kd cR CR B₄ F s u h ⟨p, hp⟩
    obtain ⟨cr, W₁, H₁, H₂, y₁, S₀, T₁, A, H, v, w', h', hO, -⟩ :=
      h.exists_isThirdPairOperation p hp
    exact absurd hO.carrier_le_complexified hGc
  obtain ⟨K₁, hK₁, ρ₁, hρ₁, h₁⟩ := IsThirdPairOperation.exists_isUnitRegularOn_gaugeField N L
  obtain ⟨K₂, hK₂, ρ₂, hρ₂, h₂⟩ := IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge_max N
  obtain ⟨ρ₃, K₃, hρ₃, hK₃, h₃⟩ := IsThirdPairFamily.exists_isMinimiserFamily.{_} G hr L
  obtain ⟨ρ₄, K₄, hρ₄, hK₄, h₄⟩ :=
    LocalisedSetting.IsFiner.exists_isChainBaseAt_of_isMinimiserFamily.{_} (G := G) hr
      G.lieInput_of_compactSpace hGc L
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL₀
  have hL2 : 0 < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hL₀) 2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (min (min ρ₁ ρ₂) (min ρ₃ ρ₄))
    (min (1 / (96 * K₃)) (regAvgSmallConst G r L / L ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Kt, hKt⟩ : ∃ Kt, Kt = max (max K₁ K₂) (2 * K₄) := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨⟨⟨r₁, r₂⟩, r₃, r₄⟩, r₅, r₆⟩ : ((ρ ≤ ρ₁ ∧ ρ ≤ ρ₂) ∧ ρ ≤ ρ₃ ∧ ρ ≤ ρ₄) ∧
      ρ ≤ 1 / (96 * K₃) ∧ ρ ≤ regAvgSmallConst G r L / L ^ 2 := by
    simpa only [le_min_iff] using hρ.le
  rw [le_div_iff₀' (by positivity)] at r₅ r₆
  obtain ⟨⟨k₁, k₂⟩, k₃⟩ : (K₁ ≤ Kt ∧ K₂ ≤ Kt) ∧ 2 * K₄ ≤ Kt := by
    simpa only [max_le_iff] using hKt.ge
  clear hρ hKt
  refine ⟨ρ, Kt, hρ₀, by linarith, ?_⟩
  intro E _ _ C n ℓ P 𝒳 Y 𝔟 W ν β' t e eb α₀ q ε α σ V Z h₀ D Q sℝ c k w A₁ n' ℓ' P' 𝒳' Y₁ Y₂ Y₃
    Y' K Kd cR CR B₄ F s u h hQ h𝒳' hL hCL hbr hO hK hS hRef hCR hbox hβd hν₀ hν₁ hνb hνρ hνBρ hn hR
    h1 hn' hY₁ hY₂ hY₃ hY hYW hsc hsupp hZ hB₆ hBρ hF hs hu hαU hαV hσ₁ hσ₂ hα hσ hε hq he heb
    hα₀ hqρ hsm
  subst hCL hbr
  have hYY := hYW.trans inter_subset_left
  have h₃' := ((C.pi n' ℓ'.ord_le).subset_enlargeSites 1 _).trans hY.third
  let X := (C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃)
  let B (p : E) := (D.withThird (c p) (k p) (w p)).baseForm
    ((C.pi n ℓ.ord_le).unionSites Y) X (A₁ p)
  have hB (p : E) : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y) (B p)
      (D.withThird (c p) (k p) (w p)).form :=
    ThirdPairData.baseForm_eqOnBondsIn _ _ _ _
  have hBu (p : E) : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y)
      (AdF1 (fun x ↦ (u x : GLN)) (B p))
      (AdF1 (fun x ↦ (u x : GLN)) (D.withThird (c p) (k p) (w p)).form) := by
    intro b hb
    rw [AdF1, AdF1, hB p b hb]
  have hB₃ := K.B₃_pos.le
  have hβ₀ : 0 < (1 + ν.βd) / 2 := by linarith [hβd.1]
  have hβ₁ : (1 + ν.βd) / 2 < 1 := by linarith [hβd.2]
  have hνa : 0 ≤ ν.a₀v := hν₀ ▸ K.a₀v_pos.le
  have hνB : 0 ≤ ν.bound := hνb ▸ Kd.B₆_nonneg
  have hmT : 2 ≤ C.mT := (Nat.le_add_left 2 _).trans (𝔟.eMc_add_two_le.trans C.eM_le_mT)
  obtain ⟨p₀, hp₀⟩ := hQ
  obtain ⟨cr, W₁, H₁, H₂, y₁, S₀, T₁, A, H, v, w', h', hO₀, -⟩ :=
    h.exists_isThirdPairOperation p₀ hp₀
  have he₀ := hO₀.bound_nonneg
  have heb₀ := hO₀.background_nonneg
  have h𝒳 := hO₀.areSmallOld
  -- the units of the second operation are at most those of the old sequence of the first
  have hold (x) (hx : x ∈ Y') :
      (h𝒳'.chainNewSeq hL).spacingAt x ≤ (h𝒳.chainOldSeq hL).spacingAt x :=
    C.spacing_monotone ((hsc x hx).trans (((h𝒳.chainOldSeq hL).toDomSeq.mem_iff x _).1
      (h𝒳.Ω_subset_chainOldΩ _ (ℓ.toDomainSeq.toDomSeq.mem_sc x))))
  have ha₀ (x) : 0 ≤ (h𝒳'.chainNewSeq hL).spacingAt x := ((h𝒳'.chainNewSeq hL).spacingAt_pos x).le
  have hw₀ : 0 ≤ ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt :=
    unitGainOn_nonneg fun x _ ↦ ha₀ x
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α', α' = α + Kt * (eb + e) * w₂ := ⟨_, rfl⟩
  rw [← hw₂, ← hα'] at hsm ⊢
  rw [← hw₂] at hw₀
  have hα'₁ : α + K₁ * (eb + e) * w₂ ≤ α' := by rw [hα']; gcongr
  have hα'₀ : 0 ≤ α' := (add_nonneg hα (by positivity)).trans hα'₁
  have hα'₂ : K₂ * w₂ * e ≤ α' := by
    have : K₂ * w₂ * e ≤ Kt * w₂ * (eb + e) :=
      mul_le_mul (mul_le_mul_of_nonneg_right k₂ hw₀) (by linarith) he₀
        (mul_nonneg (hK₂.le.trans k₂) hw₀)
    rw [hα']
    linarith
  have hα'σ := hsm.add_le
  have hCα : α' ≤ CR * α' := le_mul_of_one_le_left hα'₀ hCR
  -- the gauge field of the base
  have hreg : IsUnitRegularOn C.toScales 𝔟.hG Y' (h𝒳'.chainNewSeq hL).spacingAt α' F.toConfig := by
    rw [hF]
    refine (h₁ (a' := (h𝒳'.chainNewSeq hL).spacingAt) hO₀ hL rfl (he.trans r₁) (heb.trans r₁)
      (hα₀.trans r₁) hα hYY (fun x _ ↦ C.spacing_monotone (Nat.zero_le _)) hold hαU hαV).mono
      Subset.rfl ?_
    rwa [← hw₂]
  obtain ⟨⟨f₁, f₂, f₃⟩, hboxes⟩ := h𝒳'.isReferenceField_and_exists_isBoxFrame_gauge hL hO hRef hbox
    hR hβ₀ hβ₁ h1 hn' hY₁ hY₂ hY₃ hY hreg hα'₀ hsm.le_reference hsm.le_box u
  have hax : (h𝒳'.chainNewSeq hL).IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr
      (F.gauge u) := hu ▸ isAxialGauge_gauge_axialGaugeAt s F
  have hFu : (F.gauge u).toConfig = D.gaugeField.gauge fun x ↦ (u x : GLN) := by
    rw [GField.toConfig_gauge, hF]
  -- the hypotheses of `thm:minimiser`
  have hyp {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27} (h𝔖 : ∃ hM, 𝔖.IsSupport K.eM₁ hM K.R₂) :
      𝔖.D'.MinimiserHyp 𝔟.hr 𝔖.Y 𝔟.hG ν.a₀v ν.a₁v K.B₃ := by
    obtain ⟨hM, W', hW'⟩ := h𝔖
    rw [hν₀, hν₁, ← hW']
    exact hK.minimiserHyp (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by norm_num) le_rfl _) W'
  have H₀ := hyp hsupp
  have hb₀ : 0 < C.spacing 0 / 2 ∧ C.spacing 0 / 2 < C.spacing 0 := by
    constructor <;> linarith [C.spacing_pos 0]
  -- the third pair as a family of transforms of the minimiser of the label
  obtain ⟨hcfg, hreal, hfam⟩ := h₃ h h𝒳' hL rfl rfl hn (hY.third.trans hYW)
    (fun x hx ↦ hsc x (h₃' hx)) H₀.toMinimiserUniquenessHyp H₀.hasCollar hZ hνa (hνρ.trans r₃) hB₆
    (hBρ.trans r₃) hF (hreg.mono h₃' (by linarith)) hs (b' := fun _ ↦ C.spacing 0 / 2)
    (fun x _ ↦ ⟨hb₀.1, hb₀.2.le.trans (C.spacing_monotone (Nat.zero_le _))⟩)
    (fun p hp x hx hx' ↦ isTwoUnitBoundAt_of_unitNorm_le
      (hσ₁ p hp x ((C.pi n' ℓ'.ord_le).subset_enlargeSites 1 _ hx) hx') hσ hb₀.1.le hb₀.2)
    hq hσ (he.trans r₃) (by linarith) (hqρ.trans r₃)
  simp only [← hu] at hfam
  -- the first and the third condition on a part of `Y'`, in units of at most those of `Y'`
  have hform {S : Finset (Site C.size)} {a₂ b₂ : Site C.size → ℝ} (hS : S ⊆ Y')
      (hab : ∀ x ∈ S, 0 < b₂ x ∧ b₂ x ≤ a₂ x)
      (ha₂ : ∀ x ∈ S, a₂ x ≤ (h𝒳'.chainNewSeq hL).spacingAt x)
      (hball : ∀ x ∈ S, ∀ z, C.spacing 0 * dinf x z ≤ b₂ x + 2 * C.spacing 0 →
        z ∈ (C.pi n ℓ.ord_le).unionSites Y) (p) (hp : p ∈ Q)
      (hb : ∀ x ∈ S, x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        IsTwoUnitBoundAt C.toScales D.base (A₁ p) (a₂ x) (b₂ x) ((1 + ν.βd) / 2) x σ) (x)
      (hx : x ∈ S) : IsTwoUnitBoundAt C.toScales (F.gauge u).toConfig
        (AdF1 (fun x ↦ (u x : GLN)) (B p)) (a₂ x) (b₂ x)
          ((1 + ν.βd) / 2) x (α' + σ) := by
    obtain ⟨cr, W₁, H₁, H₂, y₁, S₀, T₁, A, H, v, w', h', hOp, hW₁⟩ :=
      h.exists_isThirdPairOperation p hp
    have := h₂ hOp hL (he.trans r₂) hW₁ (fun b hb ↦ (h.frameForm_mem p hp b hb).2)
      (hS.trans hYY) hab (fun x hx ↦ (ha₂ x hx).trans (hold x (hS hx))) hball hb
      (u := fun x ↦ (u x : GLN)) (fun x ↦ (u x).2) x hx
    rw [hFu]
    refine (this.congr_bonds (hab x hx).1.le (hBu p).symm (hball x hx)).mono
      (hab x hx).1.le (max_le (by linarith) ?_)
    have hle : ℓ.unitGainOn P 𝒳 Y S a₂ ≤ w₂ := hw₂ ▸ unitGainOn_le (hw₂ ▸ hw₀) fun z hz hz' ↦
      (unitGain_mono (ha₂ z hz)).trans (unitGain_le_unitGainOn (hS hz) hz')
    have : K₂ * ℓ.unitGainOn P 𝒳 Y S a₂ * e ≤ K₂ * w₂ * e := by gcongr
    linarith
  -- the configuration
  have hR (p) (hp : p ∈ Q) : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y)
      (expMul (C.spacing 0 : ℂ) (AdF1 (fun x ↦ (u x : GLN)) (B p))
        (F.gauge u).toConfig)
      ((D.withThird (c p) (k p) (w p)).config.gauge fun x ↦ (u x : GLN)) := by
    intro b hb
    rw [hFu, expMul, AdF1, hB p b hb, Config.gauge, ← Ad_smul, ← expU_conj, Config.gauge,
      (hcfg p hp b hb).1, expMul]
    group
  have hside : C.L ^ n' + 2 ≤ (C.pi n' ℓ'.ord_le).side := by
    have h12 := 𝔟.twelve_mul_le_pi_side hL ℓ'.ord_le
    have hMc : C.L ^ n' ≤ C.L ^ 𝔟.eMc * C.L ^ n' := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    have := pow_pos C.L_pos n'
    rw [mul_assoc] at h12
    omega
  -- the conditions in one setting
  have hlink {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27} {Y₀}
      (href : 𝔖.IsRefinement 𝔟.M₁ n' (C.pi n' ℓ'.ord_le) Y₀) (hs : ∃ h, 𝔖.IsSupport K.eM₁ h K.R₂)
      (_ : 𝔖.X ⊆ Y') (hD : ∀ i, 𝔖.D.Ω i ⊆ (h𝒳'.chainNewSeq hL).Ω i)
      (hX : 𝔖.X ⊆ (C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃))
      (hY₀ : 𝔖.Y ⊆ (C.pi n' ℓ'.ord_le).unionSites Y₃)
      (hfin : 𝔖.IsFiner (ℓ.labelSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) W))
      (hrf : IsReferenceField 𝔖 𝔟.hG (CR * α') (restrict 𝔖.X (F.gauge u)))
      (hb : ∀ p ∈ Q, ∀ x ∈ 𝔖.Y, x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        IsTwoUnitBoundAt C.toScales D.base (A₁ p) (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
          ((1 + ν.βd) / 2) x σ) :
      𝔖.IsChainBaseAt 𝔟.hr 𝔟.hG ν Q sℝ (F.gauge u)
        (fun p ↦ AdF1 (fun x ↦ (u x : GLN)) (B p)) (CR * α')
        (K₄ * (1 + K.B₃ + ν.bound) * (CR * α' + (α' + σ))) := by
    have H₂ := hyp hs
    have hXY := hX.trans hY.third
    obtain ⟨hM₁, hs'⟩ := hs
    obtain ⟨ε₀, hε₀, hCd', hνr, htε⟩ := hsm.exists_radius
    have ht₀ : 0 ≤ CR * α' := hα'₀.trans hCα
    have hcentre := hS.exists_isReferenceCentre hK
      (K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by norm_num) le_rfl _) hO.L_mul_R₂_mul_M₁_le le_rfl
      hs' hν₀ hν₁ hνb hε₀ hCd' hνr hrf ht₀
      ((mul_le_mul_of_nonneg_left hsm.reference_le hL2.le).trans r₆) htε
    have hunit (x) : 𝔖.D.spacingAt x ≤ (h𝒳'.chainNewSeq hL).spacingAt x :=
      DomainSeq.spacingAt_le_of_Ω_subset hD x
    refine h₄ rfl hmT hfin (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)) hB₃ hνa (hνρ.trans r₄)
      hνB (hνBρ.trans r₄) H₀.toMinimiserUniquenessHyp H₀.hasCollar H₂.toMinimiserUniquenessHyp
      H₂.hasCollar hrf ht₀ (hsm.reference_le.trans r₄) (hsm.B₃_mul_reference_le.trans r₄)
      (hν₁ ▸ hsm.reference_le_a₁v) (fun x hx m hm ↦ ?_) hcentre hZ ((hfam hY₀).congr_config ?_)
      ?_ hε (hν₁ ▸ hsm.data_le) (hsm.B₃_mul_data_le.trans r₄) (hν₁ ▸ hsm.B₃_mul_data_le_a₁v)
      (add_nonneg hα'₀ hσ) (hα'σ.trans r₄) ?_ (fun p hp b hb ↦ ?_) (fun p hp x hx ↦ ?_)
      fun p hp x hx z _ γ hγ hz ↦ ?_
    · exact Label.AreSmallOld.chainStep_extend_restrict_eq_one
        (href.X_eq ▸ (C.pi n' ℓ'.ord_le).isUnion_enlargeSites 1 Y₀) (fun x _ m hm ↦ hax x m hm) hx
        (hm.trans_le (((h𝒳'.chainNewSeq hL).toDomSeq.mem_iff x _).1
          (hD _ (𝔖.D.toDomSeq.mem_sc x))))
    · intro p b hb
      rw [expMul, expMul, hBu p b (bondsIn_mono (hY₀.trans (h₃'.trans hYY)) hb)]
    · have : K₃ * (e + σ + q) ≤ K₃ * (3 * ρ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hα'₀ hσ)) hsm.mul_add_le_radius
      linarith
    · rw [AdF1, hB p b (bondsIn_mono (hXY.trans hYY) hb)]
      exact GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
        (GaugeGroup.carrier_le_lieCStabilizer (u b.2).2)
        (hcfg p hp b (bondsIn_mono (hXY.trans hYY) hb)).2
    · refine (unitNorm_mono_unit (𝔖.D.spacingAt_pos x).le (hunit x)).trans ?_
      by_cases hin : ∀ z, dinf x z ≤ 2 → z ∈ (C.pi n ℓ.ord_le).unionSites Y
      · refine (hform (S := {x}) (b₂ := fun _ ↦ C.spacing 0 / 2)
          (singleton_subset_iff.2 (hXY hx)) (fun _ _ ↦ ⟨hb₀.1, hb₀.2.le.trans
            (C.spacing_monotone (Nat.zero_le _))⟩) (fun _ _ ↦ le_rfl) ?_ p hp ?_
          x (mem_singleton_self x)).unitNorm_le
        · intro y hy z hz
          obtain rfl := mem_singleton.1 hy
          have h0 := C.spacing_pos 0
          have : (dinf y z : ℝ) < 3 := by
            by_contra! h3
            nlinarith
          exact hin z (Nat.lt_succ_iff.1 (by exact_mod_cast this))
        · intro y hy hy'
          obtain rfl := mem_singleton.1 hy
          exact isTwoUnitBoundAt_of_unitNorm_le (hσ₁ p hp y (hX hx) hy') hσ hb₀.1.le hb₀.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hop, hw⟩ := h.exists_isThirdPairOperation p hp
      obtain ⟨hfar, heq⟩ := hop.baseForm_boundary hL hw (fun b hb ↦ (h.frameForm_mem p hp b hb).2)
        (hX hx) (hYY (hXY hx)) hin ((h𝒳'.chainNewSeq hL).spacingAt x)
      rw [hFu, unitNorm_gauge _ (G.unitary _ (u x).2)]
      exact heq.trans_le ((hσ₁ p hp x (hX hx) hfar).trans (le_add_of_nonneg_left hα'₀))
    · have hsub := hY₀.trans h₃'
      have key := (hform (S := 𝔖.Y) hsub (fun x _ ↦ ⟨𝔖.D'.spacingAt_pos x, 𝔖.spacingAt_le x⟩)
        (fun x _ ↦ hunit x) (fun x hx z hz ↦ ?_) p hp (hb p hp) x hx).gradIncrement_le z γ hγ
      · have hsp := C.toScales.spacing_zero_mul_div_spacing (d1 x z) (𝔖.D'.toDomSeq.sc x)
        have h0 := C.spacing_pos (𝔖.D'.toDomSeq.sc x)
        have hz' : (d1 x z : ℝ) / C.L ^ 𝔖.D'.toDomSeq.sc x ≤ 1 :=
          (div_le_one (pow_pos (Nat.cast_pos.2 C.L_pos) _)).2 (by exact_mod_cast hz)
        have := key ((div_le_one h0).1 (hsp.trans_le hz'))
        rwa [DomainSeq.spacingAt, DomainSeq.spacingAt, hsp] at this
      · exact hYY (hY.third (href.mem_enlargeSites_of_spacing_mul_dinf_le hside (hY₀ hx) hz))
  obtain ⟨g₁, g₂, g₃⟩ := AreSmallOld.isFiner_labelSetting ℓ h𝒳' hn hY hYW
    fun x hx ↦ hsc x (h₃' hx)
  have hY₂₃ := ((C.pi n' ℓ'.ord_le).subset_enlargeSites 1 _).trans hY.second
  have hX₂ := hY.second.trans ((C.pi n' ℓ'.ord_le).subset_enlargeSites 1 _)
  obtain ⟨b₁, b₂, b₃⟩ := h𝒳'.forall_setting hO h1 hn' hY₁ hY₂ hY₃ hY hlink
  refine ⟨?_, hR⟩
  have hτ : K₄ * (1 + K.B₃ + ν.bound) * (CR * α' + (α' + σ)) ≤
      Kt * (1 + K.B₃ + ν.bound) * (CR * α' + σ) := by
    have h₀ : 0 ≤ 1 + K.B₃ + ν.bound := by linarith
    have h₁ : CR * α' + (α' + σ) ≤ 2 * (CR * α' + σ) := by linarith
    calc _ ≤ K₄ * (1 + K.B₃ + ν.bound) * (2 * (CR * α' + σ)) := by gcongr
      _ = 2 * K₄ * (1 + K.B₃ + ν.bound) * (CR * α' + σ) := by ring
      _ ≤ _ := by gcongr
  exact {
    form_mem := fun p hp b hb ↦ by
      change Ad (u b.2 : GLN) (B p b.1 b.2) ∈ G.lieC
      rw [hB p b (bondsIn_mono hYY hb)]
      exact GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
        (GaugeGroup.carrier_le_lieCStabilizer (u b.2).2) (hcfg p hp b (bondsIn_mono hYY hb)).2
    real := fun p hp b hb ↦ by
      have hp' := h.isHolomorphicFamily.hasRealPoints.real_subset hp
      obtain ⟨m₁, m₂⟩ := mem_bondsIn.1 (bondsIn_mono hYY hb)
      obtain ⟨Vd, hVd, hdef, hcV⟩ := h.exists_data p hp
      obtain ⟨m, hm, -⟩ := hZ.exists_centredMinimiser_eq H₀.toMinimiserUniquenessHyp H₀.hasCollar
        (fun _ _ _ _ _ ↦ rfl) (hVd.mono (hν₁ ▸ hsm.data_le)) hdef
      have hcm : c p b.1 b.2 = m b.1 b.2 :=
        (hcV b (bondsIn_mono hYW hb)).trans (congrFun (congrFun hm b.1) b.2)
      rw [hR p hp' b (bondsIn_mono hYY hb), Config.gauge]
      refine mul_mem (mul_mem (u _).2 (mul_mem (mul_mem (hreal p hp _ m₁) ?_)
        (inv_mem (hreal p hp _ m₂)))) (inv_mem (u _).2)
      change c p b.1 b.2 ∈ _
      rw [hcm]
      exact (m b.1 b.2).2
    axial := fun x _ m hm ↦ hax x m hm
    boxes := fun X hX hXY ↦ by
      obtain ⟨tΛ, htΛ, hf⟩ := hboxes X hX hXY
      exact ⟨tΛ, htΛ.trans (by gcongr), hf⟩
    first := (b₁ subset_rfl subset_rfl g₁ f₁ fun p hp ↦ hσ₂ p hp _ (.inl rfl)).mono hτ
    second := (b₂ hX₂ (sdiff_subset.trans hY.subset₂₃) g₂ f₂
      fun p hp ↦ hσ₂ p hp _ (.inr (.inl rfl))).mono hτ
    third := (b₃ (((C.pi n' ℓ'.ord_le).enlargeSites_mono 1 hY.subset₁₂).trans hX₂)
      (sdiff_subset.trans (hY.subset₁₂.trans hY.subset₂₃)) g₃ f₃
      fun p hp ↦ hσ₂ p hp _ (.inr (.inr rfl))).mono hτ }

/-- **`prop:third-pair-base`** (Core): there are `ρ > 0` and `Kt ≥ 1`, which depend on `G`, `L` and
`r_G` only, with the following property.  Let `(R, 𝕁_R)` be the third pair of an operation, for a
holomorphic family of arguments (`IsThirdPairFamily`), and let a second operation of an order
`n' ≤ n` with `h ≥ 1` have the domains `Y₁'`, `Y₂'`, `Y₃'` and `Y'` of `def:chain-pair`, with
`Y' ⊂ Y₁ ∩ W`, such that at the sites of `Y'` the index of the layer of its new sequence is at most
that of the label of the first operation.  Suppose the following.

* (a) Outside `𝒲₂`, farther than `9M_c a_h` from it, the gauge field of the base, and in `𝒲₂` the
  background of the term, are regular on `Y'` in the units of the new sequence of the second
  operation with the constant `α`.
* (b) The field `A'₁` of the frame of the third configuration satisfies the first condition of
  `eq:base` on `Y'`, and the third on the domains of the three settings, with the constant `σ`, at
  the sites farther than `(9M_c - 2)a_h` from `𝒲₂`.
* (c) The numbers are small (`MinimiserConstants.IsThirdBaseSmall`).

Let `F = U_R` as a gauge field, and let `u = u^♭` take it to the axial gauge of the new sequence of
the second operation, with the values `s` of `eq:third-base-centres` at the centres of the blocks.
Then `U^♭ = U_R^{u^♭}` and `W^♭ = R^{u^♭} = e^{ia₀𝐒^♭}U^♭`, with `𝐒^♭ = Ad_{u^♭}A''`, form a base
for the chain of the second operation with the constants `t^♭ = C_R α_R` and
`τ^♭ = Kt(1 + B₃ + B₆)(C_R α_R + σ)`, where `α_R = α + Kt(𝔢^b + e)𝗐^♭`. -/
theorem IsThirdPairFamily.exists_isChainBase (G : GaugeGroup N) [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) : ∃ ρ Kt : ℝ, 0 < ρ ∧ 1 ≤ Kt ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {C : CubeSystem} {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {Y : Finset (C.pi n ℓ.ord_le).Idx} {𝔟 : BoundaryParams C G} {W : Finset (Site C.size)}
      {ν : FlowNumbers} {β' t e eb α₀ q ε α σ : ℝ} {V : Config N C.size}
      {Z : MinimiserCentre G C.toScales} {h₀ : Site C.size → G.carrier}
      {D : ThirdPairData N C.toScales} {Q sℝ : Set E} {c : E → Config N C.size}
      {k w : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₁ : E → Form1 N C.size} {n' : ℕ}
      {ℓ' : Label C n'} {P' : OperationParams} {𝒳' : Finset (Finset (C.pi n' ℓ'.ord_le).Idx)}
      {Y₁ Y₂ Y₃ : Finset (C.pi n' ℓ'.ord_le).Idx} {Y' : Finset (Site C.size)}
      {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers} {cR CR : ℝ} {B₄ : ℝ → ℝ}
      {F : GField G C.size} {s u : Site C.size → G.carrier},
      ℓ.IsThirdPairFamily P 𝒳 Y 𝔟 W ((1 + ν.βd) / 2) β' t e eb α₀ q ν.a₀v ε V Z h₀ D Q sℝ c k w
        A₁ → Q.Nonempty →
      ∀ (h𝒳' : ℓ'.AreSmallOld P' 𝒳') (hL : 28 ≤ C.L), C.L = L → 𝔟.r = r →
      -- the numbers of the theorems
      𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd →
      K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR → 1 ≤ CR → K.HasRootBoxGauges 𝔟.hG B₄ →
      ν.βd ∈ Set.Ioo (-1 : ℝ) 1 → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.bound = Kd.B₆ →
      ν.a₀v ≤ ρ → ν.bound * ν.radius ≤ ρ →
      -- the second operation
      n' ≤ n → C.L ≤ C.R n' → 1 ≤ P'.oldOrder n' → P'.oldOrder n' < n' →
      ℓ'.IsConfigDomain 𝒳' Y₁ → ℓ'.IsConfigDomain 𝒳' Y₂ → Cubes.IsConn Y₃ →
      ℓ'.HasChainCollars 𝔟 ((C.pi n' ℓ'.ord_le).unionSites Y₁)
        ((C.pi n' ℓ'.ord_le).unionSites Y₂) ((C.pi n' ℓ'.ord_le).unionSites Y₃) Y' →
      Y' ⊆ (C.pi n ℓ.ord_le).unionSites Y ∩ W →
      siteNbhd ((C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃)) 2 ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      (∀ x ∈ Y', (h𝒳'.chainNewSeq hL).toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc x) →
      -- the minimiser of the sequence of the label
      (∃ hM₁, (ℓ.labelSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) W).IsSupport K.eM₁ hM₁ K.R₂) →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).IsRegularCentre 𝔟.hr 𝔟.hG
        ((C.pi n ℓ.ord_le).unionSites Y ∩ W) ν.a₀v ν.a₁v Z → 0 ≤ Z.bound →
      Z.bound * Z.radius ≤ ρ →
      -- the gauge field `U_R` and the transformation `u^♭`
      F.toConfig = D.gaugeField →
      (∀ y, (s y : GLN) = D.centreGauge (5 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)
        (fun z ↦ (h₀ z : GLN)) y) →
      u = (h𝒳'.chainNewSeq hL).axialGaugeAt (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr s F →
      -- the condition (a)
      IsUnitRegularOn C.toScales 𝔟.hG (Y' \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) (h𝒳'.chainNewSeq hL).spacingAt α D.base →
      IsUnitRegularOn C.toScales 𝔟.hG (Y' ∩ ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (h𝒳'.chainNewSeq hL).spacingAt α V →
      -- the condition (b)
      (∀ p ∈ Q, ∀ x ∈ Y', x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        unitNorm D.base (A₁ p) ((h𝒳'.chainNewSeq hL).spacingAt x) x ≤ σ) →
      (∀ p ∈ Q, ∀ 𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27,
        (𝔖 = h𝒳'.firstSetting 𝔟 hL ((C.pi n' ℓ'.ord_le).unionSites Y₃) ∨
          𝔖 = h𝒳'.secondSetting 𝔟 hL ((C.pi n' ℓ'.ord_le).unionSites Y₂) ∨
          𝔖 = h𝒳'.thirdSetting 𝔟 hL ((C.pi n' ℓ'.ord_le).unionSites Y₁)) →
        ∀ x ∈ 𝔖.Y, x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        IsTwoUnitBoundAt C.toScales D.base (A₁ p) (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
          ((1 + ν.βd) / 2) x σ) →
      -- the condition (c)
      0 ≤ α → 0 ≤ σ → 0 ≤ ε → 0 ≤ q → e ≤ ρ → eb ≤ ρ → α₀ ≤ ρ → q ≤ ρ →
      K.IsThirdBaseSmall Kd ν cR CR C.M ρ Kt
        (α + Kt * (eb + e) * ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt) σ ε →
      h𝒳'.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y' Q sℝ (F.gauge u)
          (fun p ↦ AdF1 (fun x ↦ (u x : GLN)) (D.withThird (c p) (k p) (w p)).form)
          (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃))
          (CR * (α + Kt * (eb + e) *
            ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt))
          (Kt * (1 + K.B₃ + ν.bound) * (CR * (α + Kt * (eb + e) *
            ℓ.unitGainOn P 𝒳 Y Y' (h𝒳'.chainNewSeq hL).spacingAt) + σ)) ∧
        ∀ p ∈ Q, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y)
          (expMul (C.spacing 0 : ℂ)
            (AdF1 (fun x ↦ (u x : GLN)) (D.withThird (c p) (k p) (w p)).form)
            (F.gauge u).toConfig)
          ((D.withThird (c p) (k p) (w p)).config.gauge fun x ↦ (u x : GLN)) := by
  obtain ⟨ρ, Kt, hρ, ht, H⟩ := IsThirdPairFamily.exists_isChainBase_baseForm G hr L
  refine ⟨ρ, Kt, hρ, ht, ?_⟩
  intro E _ _ C n ℓ P 𝒳 Y 𝔟 W ν β' t e eb α₀ q ε α σ V Z h₀ D Q sℝ c k w A₁ n' ℓ' P' 𝒳' Y₁ Y₂ Y₃
    Y' K Kd cR CR B₄ F s u h hQ h𝒳' hL hCL hbr hO hK hS hRef hCR hbox hβd hν₀ hν₁ hνb hνρ hνBρ hn hR
    h1 hn' hY₁ hY₂ hY₃ hY hYW hYn hsc hsupp hZ hB₆ hBρ hF hs hu hαU hαV hσ₁ hσ₂ hα hσ hε hq he heb
    hα₀ hqρ hsm
  have key := H (ν := ν) h hQ h𝒳' hL hCL hbr hO hK hS hRef hCR hbox hβd hν₀ hν₁ hνb
    hνρ hνBρ hn hR h1 hn' hY₁ hY₂ hY₃ hY hYW hsc hsupp hZ hB₆ hBρ hF hs hu hαU hαV
    (fun p hp x hx ↦ hσ₁ p hp x (hY.third hx)) hσ₂ hα hσ hε hq he heb hα₀ hqρ hsm
  simpa only [ThirdPairData.baseForm_eq_form _ _ hYn] using key

end Label

end CoreLean.WilsonLoop

end

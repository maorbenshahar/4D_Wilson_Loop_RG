module

public import CoreLean.WilsonLoop.Core.ChainAnchorBound
public import CoreLean.WilsonLoop.Core.MoveOfBase
public import CoreLean.WilsonLoop.Core.MovedAverageBond

/-!
# The third configuration of a chain against its argument

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:chain-excess`, the bounds `eq:chain-excess`.
The argument `𝐔 = e^{ia₀𝔄}W₀` of a chain and its third configuration `W₁ = e^{ia₀𝔶₁}W₀` are moves of
one base `W₀ = e^{ia₀𝐒₀}U` over the reference field.  On the bonds which begin in `Y₁ ∖ 𝒲₂`

  `W₁ = e^{ia₀𝔡}𝐔`,   `N(𝔡; x) ≤ C₂₉ 𝔫₁(x)`,
  `|W₁(∂p) - 𝐔(∂p)| ≤ C₂₉ 𝔫₁(x) (a₀/a(x))²`,

in the units `a(x)` of the sequence of the label, with the supremum `𝔫₁(x)` of the sources of the
three links over the sites of `Y₁ ∖ 𝒲₂` within `2a(x)` of `x` (`Label.AreSmallOld.nearChainSource`).

## Main definitions

* `chainExcessConst`: the number `C₂₉` for the two bounds, `20L²(C_fl C + 1)`.

## Main statements

* `norm_plaq_expMul_expMul_sub_le`: a plaquette of a move `e^{ia₀c}e^{ia₀A}U` of a moved gauge field
  against that of `e^{ia₀A}U`.
* `expMul_eq_expMul_movedForm_neg`: a move `e^{ia₀𝔶}W` as a move of another one, `e^{ia₀𝔄}W`.
* `Label.AreSmallOld.unitNorm_thirdField_le`: `N(𝔶₁; x) ≤ C_fl C 𝔑(x)`.
* `Label.AreSmallOld.unitNorm_fluctuation_le_chainSource`: `N(𝔄; x) ≤ 𝔑(x)`.
* `Label.AreSmallOld.chain_excess`: `eq:chain-excess`.

## Implementation notes

**The field `𝔡`.**  The Core writes `𝔡` as the product of six factors: the differences
`𝔡₁`, `𝔡₂`, `𝔡₃` between the field of a link and its move (`lem:link-excess`), and the forms
`χ₁𝐇'₁`, `𝒜°₁` and `𝒜°`.  As `W₁` and `𝐔` are moves of the same base,
`e^{ia₀𝔡} = e^{ia₀𝔶₁}e^{-ia₀𝔄}` holds at once, so that `𝔡 = a₀⁻¹Ψ(a₀𝔶₁, -a₀𝔄)`
(`movedForm`, `lem:product`) is at most twice the sum of `N(𝔶₁; x)` and `N(𝔄; x)`.  The first is at
most `C_fl` times the sources of the third link, by the first bound of `eq:flow`, and the second is
a term of `𝔑(x)`.  No modulus of the first differences and no estimate of `lem:link-excess` enters.
A small form is determined by its exponential (`eq_of_expU_I_smul_eq`), so that this is the form of
the Core.

**What is left of `prop:chain-excess`.**  The second entry `eq:chain-entry` is in `ChainEntry.lean`.
The forms of these bounds with the ratio `q(x)` of the units and the numbers `𝔔`, `𝔇(x)`, `𝔫''(x)`
and `𝔫'''(x)` in the place of `𝔫₁(x)` are left.

## References

* Core `prop:chain-excess`, `eq:chain-excess`, `eq:chain-sources`, `eq:flow`, `lem:product`,
  `cor:moved-plaquette`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths SmallFieldBlocks SpaceStability Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The number `C₂₉` of `eq:chain-excess` (Core, `prop:chain-excess`), for the rate `δ_⋆` and the
constants of `lem:collar-flow` and `lem:chain-link`: `20L²(C_fl C + 1)` with the number `C` of the
sources of the links. -/
def chainExcessConst (L : ℕ) (δ Cfl Cl : ℝ) : ℝ :=
  20 * (L : ℝ) ^ 2 * (Cfl * chainSourceConst L δ Cfl Cl + 1)

/-! ### The plaquettes of a move of a moved gauge field -/

section Move

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {U : Config N S.size} {A c : Form1 N S.size}
  {a t τ m : ℝ} {x : Site S.size}

/-- **A plaquette of a move of a moved gauge field** (Core `cor:moved-plaquette`, as in the proof of
`lem:link-excess`, "The plaquettes"): for a gauge field `U`, `V = e^{ia₀A}U` and `W = e^{ia₀c}V`

  `|W(∂p) - V(∂p)| ≤ 10 m (a₀/a)²`

at the plaquettes `p = p_{μν}(x)` with `|U(∂p) - 1| ≤ t(a₀/a)²`, if `N(A; x) ≤ τ` and
`N(c; x) ≤ m`, both over `U`, and if `t`, `τ` and `m` are small. -/
theorem norm_plaq_expMul_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {μ ν : Fin 4}
    (hA : unitNorm U A a x ≤ τ) (hc : unitNorm U c a x ≤ m) (ht : 0 ≤ t)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * (t + 10 * τ) ≤ 1 / 512) (hm : m ≤ 1 / 512) :
    ‖((plaq (expMul (S.spacing 0 : ℂ) c (expMul (S.spacing 0 : ℂ) A U)) μ ν x : GLN) : Mat) -
      ((plaq (expMul (S.spacing 0 : ℂ) A U) μ ν x : GLN) : Mat)‖ ≤
      10 * m * (S.spacing 0 / a) ^ 2 := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans hA
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans hc
  have hτ : t + 10 * τ ≤ 1 / 512 := (le_mul_of_one_le_left (by positivity) hN₁).trans htN
  have hAd (κ : Fin 4) (Y : Mat) : ‖Ad (expMul (S.spacing 0 : ℂ) A U κ x) Y‖ ≤ 2 * ‖Y‖ := by
    rw [expMul, mul_smul]
    refine norm_Ad_expU_mul_le ?_ (G.unitary _ (hU κ x)) Y
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    have := (mul_le_mul_of_nonneg_right ha (norm_nonneg (A κ x))).trans
      ((mul_norm_le_unitNorm (U := U) ha'.le κ).trans hA)
    linarith
  have hg (i : Fin 4 × Fin 4) :
      a ^ 2 * ‖gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c i x‖ ≤ 2 * m :=
    (sq_mul_norm_gradU_expMul_le hU ha (by linarith) hA hc i).trans
      (mul_le_mul_of_nonneg_right (by linarith) hm₀)
  have hV := hs_plaq_expMul_le hU ha hA ht hP
    ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans htN) (by linarith)
  have h := MovedPlaquette.moved_plaquette_cfg (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    (expMul (S.spacing 0 : ℂ) A U) c μ ν x h₀ ha (α₀ := t + 10 * τ) (by positivity) hm₀
    (hAd μ) (hAd ν) hV ((mul_norm_le_unitNorm (U := U) ha'.le μ).trans hc)
    ((mul_norm_add_unit_le hU ha μ ν).trans hc) ((mul_norm_add_unit_le hU ha ν μ).trans hc)
    ((mul_norm_le_unitNorm (U := U) ha'.le ν).trans hc) (hg (μ, ν)) (hg (ν, μ)) htN hm
  have e : MovedPlaquette.move (expMul (S.spacing 0 : ℂ) A U) c (S.spacing 0) =
      expMul (S.spacing 0 : ℂ) c (expMul (S.spacing 0 : ℂ) A U) := by
    ext1 κ; ext1 y
    simp only [MovedPlaquette.move, expMul, mul_smul]
  rw [e] at h
  exact h.2

end Move

/-! ### The move of the argument to the third configuration -/

/-- **Two moves of one configuration** (Core `lem:product`): `e^{ia₀𝔶}W = e^{ia₀𝔡}(e^{ia₀𝔄}W)` with
`𝔡 = a₀⁻¹Ψ(a₀𝔶, -a₀𝔄)`, at a bond where the two fields are small. -/
theorem expMul_eq_expMul_movedForm_neg {S : Scales} {y B : Form1 N S.size} {W : Config N S.size}
    {μ : Fin 4} {x : Site S.size} (hy : S.spacing 0 * ‖y μ x‖ < 1 / 4)
    (hB : S.spacing 0 * ‖B μ x‖ < 1 / 4) :
    expMul (S.spacing 0 : ℂ) y W μ x =
      expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) y (-B))
        (expMul (S.spacing 0 : ℂ) B W) μ x := by
  have h : expU ((Complex.I * (S.spacing 0 : ℂ)) • (-B) μ x) *
      expU ((Complex.I * (S.spacing 0 : ℂ)) • B μ x) = 1 := by
    rw [Pi.neg_apply, Pi.neg_apply, smul_neg, ← inv_mul_cancel (expU _)]
    exact congrArg (· * _) (Units.ext (by rw [expU_inv_val, expU_val]))
  simp only [expMul]
  rw [expU_movedForm hy (by simpa using hB), mul_assoc, ← mul_assoc (expU _) (expU _) (W μ x), h,
    one_mul]

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₁^∼`. -/
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

variable {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}

local notation "𝔑" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

local notation "𝔫₁" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {Z₁ Z₂ Z₃ : MinimiserCentre G C.toScales} {t₁ t₂ t₃ τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ}
  {𝒜₁ 𝒜₂ 𝒜₃ y₁ : Form1 N C.size}
  {E₁ E₂ E₃ : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ₁ υ₂ υ₃ g₁ g₂ g₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [CompactSpace G.carrier] [NeZero N] in
/-- `𝔑(x') ≤ 𝔫₁(x)` at the sites `x'` of `Y₁ ∖ 𝒲₂` within `2a(x)` of `x` (Core,
`prop:chain-excess`). -/
theorem chainSource_le_nearChainSource {x x' : Site C.size} (hx' : x' ∈ (𝔖₁).Y)
    (hd : d1 x' x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x) : 𝔑 x' ≤ 𝔫₁ x :=
  RetainedSmallField.le_supOn (f := 𝔑) ⟨hx', hd⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The field of the argument in the units of the label** (Core, `eq:chain-sources` and the fact
(a) of the proof of `prop:chain-excess`): `N(𝔄; x) ≤ 𝔑(x)` at the sites of `Y₁ ∖ 𝒲₂`, as the units
of the new sequence, with which `𝔑` is formed, are not smaller. -/
theorem unitNorm_fluctuation_le_chainSource
    (hY₁₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃) {x : Site C.size} (hx : x ∈ (𝔖₁).Y) :
    unitNorm ((U₁).extend 1).toConfig J₃.fluctuation ((𝔖₁).D.spacingAt x) x ≤ 𝔑 x := by
  have hx₃ : x ∈ (𝔖₃).Y :=
    hY₁₃ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_sdiff.1 hx).1)
  refine (LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₃) (𝔖' := 𝔖₁)
    (hY₁₃.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
    (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)) Z.base _
    ((𝔖₁).Y_subset_X hx) ((𝔖₁).add_unit_mem_X hx)).trans ?_
  have h := (suprema_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₁ := Y₁) (Y₂ := Y₂)
    (Y₃ := Y₃) (Z := Z) (χ₁ := χ₁) (χ₂ := χ₂) (χ₃ := χ₃) (J₁ := J₁) (J₂ := J₂) (J₃ := J₃) x).2.1
  exact (DomainSeq.le_decaySup_self (P := (· ∈ (𝔖₃).plusSites)) (p := id)
    (f := fun z ↦ unitNorm ((U₃).extend 1).toConfig J₃.fluctuation ((𝔖₃).D.spacingAt z) z)
    ((𝔖₃).Y_subset_plusSites hx₃)).trans h

omit [CompactSpace G.carrier] in
/-- **The field of the third link** (Core, the first bound of `eq:flow` with the sources
`n_{𝒜₁} + e_{E₁} ≤ C𝔑` of `prop:chain-excess`): `N(𝔶₁; x) ≤ C_fl C 𝔑(x)` at the sites of
`Y₁ ∖ 𝒲₂`. -/
theorem unitNorm_thirdField_le (hCfl : 0 ≤ Cfl)
    (hs₁ : ∀ x ∈ (𝔖₁).Y, (𝔖₁).weightedUnitNorm ν.rate ((U₁).extend 1).toConfig 𝒜₁ x +
      (𝔖₁).dataNorm ν.rate E₁ x ≤ chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x)
    (hf₁ : (𝔖₁).IsCollarFlow hG ν Cfl cg Cβ U₁ Z₁ t₁ τ₁ ⟨J₁.toFlowBase, 𝒜₁, E₁⟩ y₁ g₁)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) :
    unitNorm ((U₁).extend 1).toConfig y₁ ((𝔖₁).D.spacingAt x) x ≤
      Cfl * chainSourceConst C.L ν.rate Cfl Cl * 𝔑 x := by
  rw [mul_assoc]
  exact (hf₁.isFormBoundAt x hx).1.trans (mul_le_mul_of_nonneg_left (hs₁ x hx) hCfl)

variable {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G}

/-- The sum `𝔑` of the sources of the chain with the links `Λ₁`, `Λ₂`, `Λ₃`. -/
local notation "𝔑ᶜ" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

/-- The supremum `𝔫₁` of the sources of the chain with the links `Λ₁`, `Λ₂`, `Λ₃`. -/
local notation "𝔫ᶜ" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

/-- Core `eq:chain-excess` from a common local bound on the sum of the two field norms.
The unrefined source is only used for smallness of the logarithms. -/
theorem chain_excess_of_unitNorm_le {t ϑ₆ : ℝ}
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
      t)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑ᶜ y ≤ ϑ₆)
    (hsmall : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) {B : ℝ}
    (hB : ∀ z ∈ (𝔖₁).Y, d1 z x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
      unitNorm ((U₁).extend 1).toConfig Λ₁.field ((𝔖₁).D.spacingAt z) z +
        unitNorm ((U₁).extend 1).toConfig Λ₃.argument.fluctuation ((𝔖₁).D.spacingAt z) z ≤ B) :
    (∀ μ, expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config μ x =
      expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
          Λ₃.argument.before μ x) ∧
    unitNorm ((U₁).extend 1).toConfig (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
      ((𝔖₁).D.spacingAt x) x ≤ 20 * (C.L : ℝ) ^ 2 * B ∧
    ∀ (z : Site C.size) (μ κ : Fin 4), μ ≠ κ → plaqCorners z μ κ ⊆ (𝔖₁).Y →
      x ∈ plaqCorners z μ κ →
      ‖((plaq (expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config) μ κ z : GLN) : Mat) -
        ((plaq Λ₃.argument.before μ κ z : GLN) : Mat)‖ ≤
        20 * (C.L : ℝ) ^ 2 * B *
          (C.spacing 0 / (𝔖₁).D.spacingAt x) ^ 2 := by
  have hδ := H.rate_nonneg
  have hCfl := H.flowConst_nonneg
  have hCl := H.linkConst_nonneg
  have ht := H.const_nonneg
  have hsub₁ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁)
  have hsub₂ := (C.pi n ℓ.ord_le).subset_enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂)
  have hY₁₃ := H.enlarge₁_subset.trans (hsub₂.trans H.enlarge₂_subset)
  have h₀ := C.spacing_pos 0
  have hUG : IsGField G ((U₁).extend 1).toConfig := ((U₁).extend 1).isGField_toConfig
  have hbase := H.link₁.isFlowArgument.isFlowBase.isBaseRep
  have hs₁ := (chain_source_le H.toAreChainLinks).2.2
  -- the numbers
  have hC := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  set K := Cfl * chainSourceConst C.L ν.rate Cfl Cl with hK
  have hK₀ : 0 ≤ K := mul_nonneg hCfl hC
  have hKe : chainExcessConst C.L ν.rate Cfl Cl = 20 * (C.L : ℝ) ^ 2 * (K + 1) := rfl
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h𝔑₀ (z : Site C.size) : 0 ≤ 𝔑ᶜ z := chainSource_nonneg z
  have h𝔑₆ {z : Site C.size} (hz : z ∈ (𝔖₁).Y) : 𝔑ᶜ z ≤ ϑ₆ :=
    h𝔑 z (hY₁₃ (hsub₁ (mem_sdiff.1 hz).1))
  have hϑ₆ : 0 ≤ ϑ₆ := (h𝔑₀ x).trans (h𝔑₆ hx)
  have hτ₁ : 0 ≤ Λ₁.baseConst := (unitNorm_nonneg ((𝔖₁).D.spacingAt_pos x).le).trans
      (hbase.unitNorm_le x hx)
  have hKϑ : 20 * ((K + 1) * ϑ₆) ≤ chainExcessConst C.L ν.rate Cfl Cl * ϑ₆ := by
    rw [hKe]
    nlinarith [mul_nonneg (add_nonneg hK₀ zero_le_one) hϑ₆]
  have hKϑ₀ : ϑ₆ ≤ (K + 1) * ϑ₆ := by nlinarith
  have hsum : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst + 20 * ((K + 1) * ϑ₆)) ≤ 1 :=
    le_trans (by gcongr) hsmall
  have hsum' : 10240 * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst + 20 * ((K + 1) * ϑ₆)) ≤ 1 :=
    le_trans (by
      nlinarith [show 0 ≤ (C.L : ℝ) ^ 2 * t + Λ₁.baseConst + 20 * ((K + 1) * ϑ₆) by positivity])
      hsum
  have hLt : 0 ≤ (C.L : ℝ) ^ 2 * t := by positivity
  -- the two fields at a site of the domain
  have hyz {z : Site C.size} (hz : z ∈ (𝔖₁).Y) :
      unitNorm ((U₁).extend 1).toConfig Λ₁.field ((𝔖₁).D.spacingAt z) z ≤ K * 𝔑ᶜ z :=
    unitNorm_thirdField_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z) hCfl hs₁ H.flow₁ hz
  have hAz {z : Site C.size} (hz : z ∈ (𝔖₁).Y) :=
    unitNorm_fluctuation_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν) (Y₂ := Y₂) (Z := Z)
      (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff) (J₁ := Λ₁.argument) (J₂ := Λ₂.argument)
          (J₃ := Λ₃.argument) hY₁₃ hz
  have hyz' {z : Site C.size} (hz : z ∈ (𝔖₁).Y) : K * 𝔑ᶜ z ≤ 1 / 1024 := by
    have := mul_le_mul_of_nonneg_left (h𝔑₆ hz) hK₀
    linarith
  have hAz' {z : Site C.size} (hz : z ∈ (𝔖₁).Y) : 𝔑ᶜ z ≤ 1 / 1024 := by linarith [h𝔑₆ hz]
  let F (z : Site C.size) :=
    unitNorm ((U₁).extend 1).toConfig Λ₁.field ((𝔖₁).D.spacingAt z) z +
      unitNorm ((U₁).extend 1).toConfig Λ₃.argument.fluctuation ((𝔖₁).D.spacingAt z) z
  have hF₀ (z) : 0 ≤ F z := add_nonneg (unitNorm_nonneg ((𝔖₁).D.spacingAt_pos z).le)
    (unitNorm_nonneg ((𝔖₁).D.spacingAt_pos z).le)
  have hd {z : Site C.size} (hz : z ∈ (𝔖₁).Y) :
      unitNorm ((U₁).extend 1).toConfig (movedForm (C.spacing 0) Λ₁.field
        (-Λ₃.argument.fluctuation)) ((𝔖₁).D.spacingAt z) z ≤ 2 * F z := by
    refine (unitNorm_movedForm_le hUG (C.spacing_monotone (Nat.zero_le _))
      (((hyz hz).trans (hyz' hz)).trans (by norm_num))
      (unitNorm_neg.trans_le (((hAz hz).trans (hAz' hz)).trans (by norm_num)))).trans ?_
    rw [unitNorm_neg]
    exact le_rfl
  -- the identity of the two moves
  have hsm {c : Form1 N C.size} {z : Site C.size}
      (hc : unitNorm ((U₁).extend 1).toConfig c ((𝔖₁).D.spacingAt z) z ≤ 1 / 1024) (μ : Fin 4) :
      C.spacing 0 * ‖c μ z‖ < 1 / 4 :=
    ((mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ((𝔖₁).D.spacingAt_pos z).le μ).trans hc)).trans_lt (by norm_num)
  have hid {z : Site C.size} (hz : z ∈ (𝔖₁).Y) (μ : Fin 4) :
      expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config μ z =
        expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
            Λ₃.argument.before μ z := by
    refine Eq.trans ?_ (expMul_eq_expMul_movedForm_neg (hsm ((hyz hz).trans (hyz' hz)) μ)
      (hsm ((hAz hz).trans (hAz' hz)) μ))
    simp only [expMul,
      H.config_eq (μ, z) (mem_bondsIn.2 ⟨(𝔖₁).Y_subset_X hz, (𝔖₁).add_unit_mem_X hz μ⟩)]
  refine ⟨hid hx, ?_, fun z μ κ hμκ hzY hxz ↦ ?_⟩
  · have h : F x ≤ B := hB x hx (by simp [d1_self])
    refine (hd hx).trans (mul_le_mul ?_ h (hF₀ x) (by positivity))
    linarith
  · -- the plaquettes, in the unit of their first corner
    have hz : z ∈ (𝔖₁).Y := hzY (mem_plaqCorners_self z μ κ)
    have hR : 1 ≤ 27 * C.L ^ C.eM := Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)
    have hP := DomainSeq.plaqDev_extend_le_of_mem_plaqCorners (𝔖₁).D hG ht
        H.isReferenceField.mem_regularFields 1
      hR hμκ (hzY.trans (𝔖₁).Y_subset_X) (mem_plaqCorners_self z μ κ)
    -- the argument is a move of the reference field
    have hbA (σ : Fin 4) {w : Site C.size} (hw : w ∈ (𝔖₁).Y) :
        Λ₃.argument.before σ w = expMul (C.spacing 0 : ℂ)
          (movedForm (C.spacing 0) Λ₃.argument.fluctuation Λ₁.argument.form)
              ((U₁).extend 1).toConfig σ w := by
      refine Eq.trans ?_ (hbase.expMul_eq_expMul_movedForm hw (by linarith)
        (((hAz hw).trans (hAz' hw)).trans (by norm_num)) σ).1
      simp only [LinkArgument.before, expMul,
        H.config_eq (σ, w) (mem_bondsIn.2 ⟨(𝔖₁).Y_subset_X hw, (𝔖₁).add_unit_mem_X hw σ⟩)]
    have hA' := (unitNorm_movedForm_le hUG (C.spacing_monotone (Nat.zero_le _))
      (((hAz hz).trans (hAz' hz)).trans (by norm_num))
      ((hbase.unitNorm_le z hz).trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (add_le_add ((hAz hz).trans (h𝔑₆ hz)) (hbase.unitNorm_le z hz))
          (by norm_num : (0 : ℝ) ≤ 2))
    have h𝔑z := h𝔑₆ hz
    have hF : F z ≤ K * 𝔑ᶜ z + 𝔑ᶜ z := add_le_add (hyz hz) (hAz hz)
    have key := norm_plaq_expMul_expMul_sub_le hUG (C.spacing_monotone (Nat.zero_le _)) hA' (hd hz)
      hLt hP (by
        have := mul_nonneg (Real.sqrt_nonneg (N : ℝ))
          (show 0 ≤ (C.L : ℝ) ^ 2 * t + Λ₁.baseConst + 20 * ((K + 1) * ϑ₆) by positivity)
        have h := mul_le_mul_of_nonneg_left (show
          (C.L : ℝ) ^ 2 * t + 10 * (2 * (ϑ₆ + Λ₁.baseConst)) ≤
          20 * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst + 20 * ((K + 1) * ϑ₆)) by linarith)
            (Real.sqrt_nonneg (N : ℝ))
        linarith) (by linarith [mul_le_mul_of_nonneg_left h𝔑z hK₀])
    have hcorner {σ : Fin 4} {w : Site C.size} (hw : w ∈ (𝔖₁).Y) :
        expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config σ w =
          expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
            (expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) Λ₃.argument.fluctuation
                Λ₁.argument.form)
              ((U₁).extend 1).toConfig) σ w := by
      rw [hid hw, expMul, hbA σ hw]
      rfl
    have hzμ : z + unit _ μ ∈ (𝔖₁).Y := hzY (by simp [plaqCorners])
    have hzκ : z + unit _ κ ∈ (𝔖₁).Y := hzY (by simp [plaqCorners])
    rw [plaq_eq, plaq_eq, hcorner hz, hcorner hzμ, hcorner hzκ, hcorner hz, hbA μ hz, hbA κ hzμ,
      hbA μ hzκ, hbA κ hz, ← plaq_eq, ← plaq_eq]
    refine key.trans ?_
    -- the unit and the sources at the first corner
    have hq : C.spacing 0 / (𝔖₁).D.spacingAt z ≤
        C.L * (C.spacing 0 / (𝔖₁).D.spacingAt x) := by
      have hsc := DomSeq.sc_le_succ_of_mem_plaqCorners (S := (𝔖₁).D.toDomSeq)
        (by rw [(𝔖₁).D.toDomSeq_RM]; exact_mod_cast hR) hμκ (mem_plaqCorners_self z μ κ) hxz
      have hs : (𝔖₁).D.spacingAt x ≤ C.L * (𝔖₁).D.spacingAt z := by
        rw [DomainSeq.spacingAt, DomainSeq.spacingAt, ← C.spacing_succ]
        exact C.spacing_monotone hsc
      rw [mul_div_assoc', div_le_div_iff₀ ((𝔖₁).D.spacingAt_pos z) ((𝔖₁).D.spacingAt_pos x)]
      calc _ ≤ C.spacing 0 * (C.L * (𝔖₁).D.spacingAt z) := by gcongr
        _ = _ := by ring
    have h𝔫 : F z ≤ B := by
      refine hB z hz (le_trans ?_
        (Nat.le_mul_of_pos_right 2 (pow_pos C.L_pos _)))
      have a₁ := WalkLocal.d1_add_unit_le z μ
      have a₂ := WalkLocal.d1_add_unit_le z κ
      have a₃ := WalkLocal.d1_add_unit_le (z + unit _ μ) κ
      have a₄ := d1_triangle z (z + unit _ μ) (z + unit _ μ + unit _ κ)
      simp only [plaqCorners, mem_insert, mem_singleton] at hxz
      rcases hxz with rfl | rfl | rfl | rfl
      · simp [d1_self]
      all_goals omega
    have hq₀ : 0 ≤ C.spacing 0 / (𝔖₁).D.spacingAt z :=
      div_nonneg h₀.le ((𝔖₁).D.spacingAt_pos z).le
    have h𝔫₀ := (hF₀ z).trans h𝔫
    calc 10 * (2 * F z) * (C.spacing 0 / (𝔖₁).D.spacingAt z) ^ 2 ≤
          10 * (2 * B) * (C.L * (C.spacing 0 / (𝔖₁).D.spacingAt x)) ^ 2 := by
          gcongr
      _ = _ := by ring

/-- **The third configuration of a chain against its argument** (Core, `prop:chain-excess`,
`eq:chain-excess`).  Let `𝐔 = e^{ia₀𝔄}W₀` be the argument (`J₃.before`), `W₁ = e^{ia₀𝔶₁}W₀` the
third configuration, and `𝔡 = a₀⁻¹Ψ(a₀𝔶₁, -a₀𝔄)`.  Then at the sites `x` of `Y₁ ∖ 𝒲₂`, in the units
of the sequence of the label,

* `W₁ = e^{ia₀𝔡}𝐔` on the bonds which begin at `x`;
* `N(𝔡; x) ≤ C₂₉ 𝔫₁(x)`;
* `‖W₁(∂p) - 𝐔(∂p)‖ ≤ C₂₉ 𝔫₁(x) (a₀/a(x))²` at the plaquettes `p` of `Y₁ ∖ 𝒲₂` with a corner at `x`,
  in the operator norm, which is at least the normalised Hilbert-Schmidt norm of the Core.

The three links form a chain over one base and one reference field with the constant `t`
(`IsBasedLinkChain`), and `𝔑 ≤ ϑ₆` on `Y₃`; `hsmall` fixes `ϑ₆` and the constants of the base in
terms of `L`, `N` and `C₂₉`. -/
theorem chain_excess {t ϑ₆ : ℝ}
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
      t)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑ᶜ y ≤ ϑ₆)
    (hsmall : 10240 * Real.sqrt N * ((C.L : ℝ) ^ 2 * t + Λ₁.baseConst +
      chainExcessConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1)
    {x : Site C.size} (hx : x ∈ (𝔖₁).Y) :
    (∀ μ, expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config μ x =
      expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
          Λ₃.argument.before μ x) ∧
    unitNorm ((U₁).extend 1).toConfig (movedForm (C.spacing 0) Λ₁.field (-Λ₃.argument.fluctuation))
      ((𝔖₁).D.spacingAt x) x ≤ chainExcessConst C.L ν.rate Cfl Cl * 𝔫ᶜ x ∧
    ∀ (z : Site C.size) (μ κ : Fin 4), μ ≠ κ → plaqCorners z μ κ ⊆ (𝔖₁).Y →
      x ∈ plaqCorners z μ κ →
      ‖((plaq (expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config) μ κ z : GLN) : Mat) -
        ((plaq Λ₃.argument.before μ κ z : GLN) : Mat)‖ ≤
        chainExcessConst C.L ν.rate Cfl Cl * 𝔫ᶜ x *
          (C.spacing 0 / (𝔖₁).D.spacingAt x) ^ 2 := by
  have hc := H.flowConst_nonneg
  have hK := chainSourceConst_nonneg (C := C) (ν := ν) hc H.linkConst_nonneg
  unfold chainExcessConst
  rw [mul_assoc (20 * _)]
  apply chain_excess_of_unitNorm_le H h𝔑 hsmall hx
  intro z hz hd
  have hy := unitNorm_thirdField_le (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z) hc
    (chain_source_le H.toAreChainLinks).2.2 H.flow₁ hz
  have ha := unitNorm_fluctuation_le_chainSource (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (ν := ν)
    (Y₂ := Y₂) (Z := Z) (χ₁ := Λ₁.cutoff) (χ₂ := Λ₂.cutoff) (χ₃ := Λ₃.cutoff)
    (J₁ := Λ₁.argument) (J₂ := Λ₂.argument) (J₃ := Λ₃.argument) H.enlarge₁_subset₃ hz
  refine (add_le_add hy ha).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_left (chainSource_le_nearChainSource hz hd) (by positivity)

end Label.AreSmallOld

end CoreLean.WilsonLoop

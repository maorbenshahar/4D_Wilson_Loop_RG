module

public import CoreLean.WilsonLoop.Core.ChainLinkSource
public import CoreLean.WilsonLoop.Core.CurrentMoveForms

/-!
# The second entry of the third configuration of a chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:chain-excess`, the identity and the bounds
`eq:chain-entry`: the current of the third configuration `W₁ = e^{ia₀𝔶₁}W₀` of a chain is

  `J(W₁) = J(W₀) + D^*_U K₁ + p₁`,   `K₁ = D_{W₀}𝔶₁`,

at the interior bonds of `Y₁ ∖ 𝒲₂`, and `K₁` and `p₁` have the bounds `eq:entry-bounds` with
`C₂₉ 𝔫₁(x)` on the right, in the units of the sequence of the label.

## Main definitions

* `thirdFieldConst`: the number `C` of `eq:link-field-holder` for the third link.

## Main statements

* `Label.AreSmallOld.unitNorm_baseForm_le`: `N(𝐒₀; z) ≤ τ₃` in the units of the label, at the sites
  `z` within `a(x)` of a site `x` of `Y₁ ∖ 𝒲₂`.
* `Label.AreSmallOld.chain_entry`: `eq:chain-entry`.

## Implementation notes

The proof is that of the Core: `lem:two-moves` (`LocalisedSetting.two_moves_bounds`) for the fields
`𝔶₁` and `0`, whose hypotheses on `𝔶₁` are `eq:link-field-holder` for the third link
(`Label.AreSmallOld.chain_linkSource_le`).  That lemma reads the form `𝐒₀` of the base also at sites
of `𝒲₂` and of `Y₁^∼` near `Y₁ ∖ 𝒲₂`, outside the domain of the third link.  There it is bounded by
the constant `τ₃` of the base of the first link, whose domain `Y₃` contains these sites and whose
units are not smaller.

The second entry `𝕁_{W₁}` is the current of `W₁` (`eq:first-entry`), and the statement is for this
current.

The forms of the bounds with the ratio `q(x)` of the units and the numbers `𝔔`, `𝔇(x)`, `𝔫''(x)` and
`𝔫'''(x)` in the place of `𝔫₁(x)` are left, as for `eq:chain-excess` (`ChainExcess.lean`).

## References

* Core `prop:chain-excess`, `eq:chain-entry`, `lem:two-moves`, `eq:entry-bounds`,
  `eq:link-field-holder`, `def:chain-base`, `def:chain-entries`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths SmallFieldBlocks Transports

variable {N : ℕ}

/-- The number `C` of `N(𝔶₁; x) + [𝔶₁]_β(x) ≤ C𝔫₁(x)` (Core, `eq:link-field-holder` for the third
link), with the number `Cβ` for `C_fl(β)`. -/
def thirdFieldConst (L : ℕ) (δ Cfl Cl Cβ : ℝ) : ℝ :=
  (Cfl + Cβ) * thirdLinkConst L δ Cfl Cl Cβ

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

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)

variable {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G}

/-- The sum `𝔑` of the sources of the chain with the links `Λ₁`, `Λ₂`, `Λ₃`. -/
local notation "𝔑ᶜ" => chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

/-- The supremum `𝔫₁` of the sources of the chain with the links `Λ₁`, `Λ₂`, `Λ₃`. -/
local notation "𝔫ᶜ" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ϑcol ϑf ϑ Cl Cfl cg t τ₃ ϑ₆ : ℝ}
  {Cβ : ℝ → ℝ}

omit [NeZero N] in
theorem thirdFieldConst_nonneg (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) {Cβ : ℝ} (hCβ : 0 ≤ Cβ) :
    0 ≤ thirdFieldConst C.L ν.rate Cfl Cl Cβ := by
  have h₁ := chainSourceConst_nonneg (C := C) (ν := ν) hCfl hCl
  have h₂ := secondMoveConst_nonneg (C := C) (ν := ν) hCfl hCl
  have h₃ := secondFieldConst_nonneg (C := C) (ν := ν) hCfl hCl hCβ
  unfold thirdFieldConst thirdLinkConst
  positivity

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The form of the base near the domain of the third link** (Core, `prop:chain-excess`, "with the
exterior bound of `def:chain-base`(iii)"): a base over `U` for the first link has
`N(𝐒₀; z) ≤ τ₃` also in the units of the label, at the sites `z` within `a(x)` of a site `x` of
`Y₁ ∖ 𝒲₂`, those of `𝒲₂` and those outside `Y₁` among them. -/
theorem unitNorm_baseForm_le
    (hY₁₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    {S₀ : Form1 N C.size} {W₀ : Config N C.size}
    (hb : IsBaseRep 𝔖₃ hG ν.βd τ₃ ((U₃).extend 1).toConfig S₀ W₀) {x z : Site C.size}
    (hx : x ∈ (𝔖₁).Y) (hd : d1 x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x) :
    unitNorm V₁ S₀ ((𝔖₁).D.spacingAt z) z ≤ τ₃ := by
  have hzX := (𝔖₁).mem_X_of_d1_le hx hd
  have hzμ (μ : Fin 4) : z + unit _ μ ∈ (𝔖₁).X := by
    refine (𝔖₁).unitCube_subset x hx (DomainSeq.mem_unitCube_of_dinf_le_succ ?_)
    have h₁ := dinf_triangle (z + unit _ μ) z x
    have h₂ := dinf_add_unit z μ
    have h₃ := ((dinf_comm z x).trans_le (dinf_le_d1 x z)).trans hd
    omega
  exact (LocalisedSetting.unitNorm_restrict_le (𝔖 := 𝔖₃) (𝔖' := 𝔖₁)
    (hY₁₃.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
    (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)) Z.base _
    hzX hzμ).trans (hb.unitNorm_le z (hY₁₃ hzX))

/-- Core `eq:chain-entry` for any pointwise majorant of the third field
with its modulus. Only the smallness needed by `lem:two-moves` enters here. -/
theorem chain_entry_of_holder_le (hGc : G.carrier ≤ G.complexified)
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
      t)
    (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd ≤ 1) {B : Site C.size → ℝ}
    (hy₁ : ∀ x ∈ (𝔖₁).Y, unitNorm V₁ Λ₁.field ((𝔖₁).D.spacingAt x) x +
      (𝔖₁).unitHolder ν.βd V₁ Λ₁.field x ≤ B x)
    (hsmall : ∀ x ∈ (𝔖₁).Y, 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + B x) ≤ 1) :
    (SecondEntryForms.ofMove (C.spacing 0 : ℂ) hG V₁ Λ₁.argument.config Λ₁.field).IsFormOf G
        (C.spacing 0 : ℂ) V₁
      (𝔖₁).Y (fun b ↦
        current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config)
            b.1.1 b.1.2 -
          current (C.spacing 0 : ℂ) hG Λ₁.argument.config b.1.1 b.1.2) ∧
    ∀ x ∈ (𝔖₁).Y,
      (∀ μ, (μ, x) ∈ innerBondsIn (𝔖₁).Y → (𝔖₁).D.spacingAt x ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config) μ x -
          current (C.spacing 0 : ℂ) hG Λ₁.argument.config μ x -
          Ds2 (C.spacing 0 : ℂ) V₁ (D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field) μ x‖ ≤
        5125 * N * B x) ∧
      (𝔖₁).D.spacingAt x ^ 2 *
          ‖fun i : Fin 4 × Fin 4 ↦ D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field i.1 i.2 x‖ ≤
        6 * B x ∧
      ∀ z, d1 x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x → ∀ γ, IsShortest x z γ →
        (𝔖₁).D.spacingAt x ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
            Ad ((V₁).hol γ) (D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field i.1 i.2 z) -
              D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field i.1 i.2 x‖ ≤
          24 * ((d1 x z : ℝ) / C.L ^ (𝔖₁).D.toDomSeq.sc x) ^ ν.βd *
            B x := by
  have hY₁₃ := H.enlarge₁_subset₃
  have hX₁₃ : (𝔖₁).X ⊆ (𝔖₃).X := hY₁₃.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hY₁ := (𝔖₁).Y_subset_X
  have hb₃ := H.link₃.isFlowArgument.isFlowBase.isBaseRep
  have hb₁ := H.link₁.isFlowArgument.isFlowBase.isBaseRep
  -- the base over the restriction of the reference field to the third link
  have hW₀ : EqOnBondsIn (𝔖₁).X Λ₁.argument.config (expMul (C.spacing 0 : ℂ) Λ₃.argument.form V₁) :=
    (H.config_eq.trans (hb₃.eq.mono hX₁₃)).trans
      ((((SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₃).X Z.base 1).mono hX₁₃).trans
        (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1).symm).expMul _ _)
  have hVc (b : Fin 4 × Site C.size) : V₁ b.1 b.2 ∈ G.complexified :=
    hGc (((U₁).extend 1).isGField_toConfig b.1 b.2)
  refine ⟨SecondEntryForms.isFormOf_ofMove _ hG (fun b _ ↦ hVc b) (fun b hb ↦ ?_)
    (fun b hb ↦ H.flow₁.form_mem b (bondsIn_mono hY₁ hb)), fun x hx ↦ ?_⟩
  · rw [hW₀ b (bondsIn_mono hY₁ hb)]
    exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _
      (hb₃.form_mem b (bondsIn_mono (hY₁.trans hX₁₃) hb))) (hVc b)
  · have hy := hy₁ x hx
    have hN₀ : 0 ≤ unitNorm V₁ Λ₁.field ((𝔖₁).D.spacingAt x) x :=
      unitNorm_nonneg ((𝔖₁).D.spacingAt_pos x).le
    have hH₀ : 0 ≤ (𝔖₁).unitHolder ν.βd V₁ Λ₁.field x := LocalisedSetting.unitHolder_nonneg
    have hν₀ : 0 ≤ B x := (add_nonneg hN₀ hH₀).trans hy
    have hRM : C.L ≤ 27 * C.L ^ C.eM := by
      have h := Nat.le_self_pow (n := C.eM)
        (by have := 𝔫.toBoundaryParams.eMc_add_two_le; omega) C.L
      omega
    have h := (𝔖₁).two_moves_bounds (y := Λ₁.field) (y' := 0) hGc hRM H.const_nonneg
      H.isReferenceField.mem_regularFields hW₀
      (fun b hb ↦ hb₃.form_mem b (bondsIn_mono hX₁₃ hb)) hβ₀ hβ₁
      (hsmall x hx) hx (fun z _ hd ↦ unitNorm_baseForm_le hY₁₃ hb₃ hx hd)
      (le_trans (by linarith) hy)
      (unitNorm_zero.trans_le hν₀) (le_trans (by linarith) hy)
      ((𝔖₁).unitHolder_zero.trans_le hν₀) hY₁
      (fun b hb ↦ H.flow₁.form_mem b (bondsIn_mono hY₁ hb))
      (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem)
    simp only [sub_zero, expMul_zero_left] at h
    exact h

/-- **The second entry of the third configuration** (Core `prop:chain-excess`, `eq:chain-entry`),
with the constants `c₂₆ = (512 L²√N)⁻¹` and `C₂₆ = 5125N` of `lem:two-moves` and
`C = thirdFieldConst L δ_⋆ C_fl C_l C_fl(β)`.  In the setting of `chain_linkSource_le` let the three
links have one base `W₀ = e^{ia₀𝐒₀}U` over the reference field `U`, with the constant `t`
(`IsBasedLinkChain`), and let
`t + τ₃ + Cϑ₆ ≤ c₂₆`, where `𝔑 ≤ ϑ₆` on `Y₃`.  Then for a site `x` of `Y₁ ∖ 𝒲₂`, with
`W₁ = e^{ia₀𝔶₁}W₀`, `K₁ = D_{W₀}𝔶₁` and `p₁ = J(W₁) - J(W₀) - D^*_U K₁`,

* `a(x)³‖p₁(x)‖ ≤ C₂₆C𝔫₁(x)` at the interior bonds `(μ, x)` of `Y₁ ∖ 𝒲₂`;
* `a(x)²‖K₁(x)‖ ≤ 6C𝔫₁(x)`;
* `a(x)²‖Ad_{U(γ)}K₁(z) - K₁(x)‖ ≤ 24 (|z - x|₁/a(x))^β C𝔫₁(x)` for `|z - x|₁ ≤ a(x)` and the
  shortest paths `γ` from `x` to `z`.

The forms `K₁`, `0` and `p₁` are `SecondEntryForms.ofMove`, and the first conclusion is
`J(W₁) - J(W₀) = D^*_U K₁ + p₁` with forms with values in `𝔤^c`. -/
theorem chain_entry (hGc : G.carrier ≤ G.complexified)
    (H : h𝒳.IsBasedLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃
      t)
    (hCβ : 0 ≤ Cβ ν.βd) (hβ₀ : 0 < ν.βd) (hβ₁ : ν.βd ≤ 1)
    (hlog₂ : (𝔖₂).IsLogMove Λ₂.cutoff Λ₂.argument Λ₂.move)
    (hlog₁ : (𝔖₁).IsLogMove Λ₁.cutoff Λ₁.argument Λ₁.move)
    (h𝔑 : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y₃, 𝔑ᶜ y ≤ ϑ₆)
    (hϑ₆ : 5 * thirdLinkConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆ ≤ 1)
    (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N *
      (t + Λ₃.baseConst + thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * ϑ₆) ≤ 1) :
    (SecondEntryForms.ofMove (C.spacing 0 : ℂ) hG V₁ Λ₁.argument.config Λ₁.field).IsFormOf G
        (C.spacing 0 : ℂ) V₁
      (𝔖₁).Y (fun b ↦
        current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config)
            b.1.1 b.1.2 -
          current (C.spacing 0 : ℂ) hG Λ₁.argument.config b.1.1 b.1.2) ∧
    ∀ x ∈ (𝔖₁).Y,
      (∀ μ, (μ, x) ∈ innerBondsIn (𝔖₁).Y → (𝔖₁).D.spacingAt x ^ 3 *
        ‖current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) Λ₁.field Λ₁.argument.config) μ x -
          current (C.spacing 0 : ℂ) hG Λ₁.argument.config μ x -
          Ds2 (C.spacing 0 : ℂ) V₁ (D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field) μ x‖ ≤
        5125 * N * (thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔫ᶜ x)) ∧
      (𝔖₁).D.spacingAt x ^ 2 *
          ‖fun i : Fin 4 × Fin 4 ↦ D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field i.1 i.2 x‖ ≤
        6 * (thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔫ᶜ x) ∧
      ∀ z, d1 x z ≤ C.L ^ (𝔖₁).D.toDomSeq.sc x → ∀ γ, IsShortest x z γ →
        (𝔖₁).D.spacingAt x ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦
            Ad ((V₁).hol γ) (D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field i.1 i.2 z) -
              D1 (C.spacing 0 : ℂ) Λ₁.argument.config Λ₁.field i.1 i.2 x‖ ≤
          24 * ((d1 x z : ℝ) / C.L ^ (𝔖₁).D.toDomSeq.sc x) ^ ν.βd *
            (thirdFieldConst C.L ν.rate Cfl Cl (Cβ ν.βd) * 𝔫ᶜ x) := by
  obtain ⟨-, -, -, -, hy₁⟩ :=
    chain_linkSource_le H.toIsLinkChain hCβ hβ₀ hβ₁ hlog₂ hlog₁ h𝔑 hϑ₆
  refine chain_entry_of_holder_le hGc H hβ₀.le hβ₁ hy₁ fun x hx ↦ ?_
  have hY : (𝔖₁).Y ⊆ (𝔖₃).Y := (𝔖₁).Y_subset_X.trans H.enlarge₁_subset₃
  have hϑ₀ : 0 ≤ ϑ₆ := (chainSource_nonneg x).trans (h𝔑 x (hY hx))
  have hK := thirdFieldConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg H.linkConst_nonneg hCβ
  have h𝔫 : 𝔫ᶜ x ≤ ϑ₆ := nearChainSource_le hϑ₀ (fun y hy ↦ h𝔑 y (hY hy)) x
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left h𝔫 hK) _)
    (by positivity)).trans hsmall

end Label.AreSmallOld

end CoreLean.WilsonLoop

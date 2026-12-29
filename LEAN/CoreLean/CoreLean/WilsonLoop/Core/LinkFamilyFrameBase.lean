module

public import CoreLean.WilsonLoop.Core.FrameBaseCurrent
public import CoreLean.WilsonLoop.Core.LinkFamily
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The configuration of a link as a base of a finer sequence, for the data of `lem:collar-flow`

Core `lem:frame-base`(ii), (iii) for the configurations `W = e^{ia₀𝔶}W₀ = e^{ia₀𝐒}U` of
`lem:collar-flow`(i), under the condition `t + τ₀ + γ₀ + s ≤ ϑ_fb` of the Core on the numbers of the
data.  The theorems of `Core/FrameBaseGauge.lean` and `Core/FrameBaseCurrent.lean`, for a link
family, are applied to the link family of `Core/LinkFamily.lean`.

## Main definitions

* `LocalisedSetting.IsFrameSetting`: the two settings of the lemma and their reference field.
* `LocalisedSetting.IsFrameBase`: the conclusion of the lemma for a family of configurations.

## Main statements

* **`LocalisedSetting.exists_isFrameBase`: `lem:frame-base`(ii), (iii)**.
* `LocalisedSetting.IsFrameBase.norm_gauge_sub_one_le_of_unitNorm_le`: the bound of `g♭` in (iii).
* `LocalisedSetting.IsFlowBase.mono`: a base satisfies the hypotheses with a larger constant.
* `MinimiserConstants.eventually_isFrameNumbers`: the condition on `a^v_0` holds for the numbers of
  `thm:minimiser` which are chosen after `G`, `r_G` and `L`.

## Implementation notes

* **The numbers.**  `a^v_0` and the radii of the polydiscs of the centres are small against a number
  which depends on `G`, `r_G` and `L` only.  The numbers `ϑ_fb` and `K_fb` depend on the numbers of
  the centres and of `lem:collar-flow` (`ν`, `B₃`, `C_fl`, `c_g`), on `L` and on `G`, and not on the
  settings, the fields or the family.
* **The current.**  The first condition of `eq:base` is asked at the sites of `Y♭^+`
  (MathePhysics#84), see `Core/FrameBaseCurrent.lean`.

## References

* Core `lem:frame-base`, `lem:collar-flow`(i), `lem:minimiser-function`(ii), (iii).
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SmallFieldBlocks RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

namespace LocalisedSetting

omit [CompactSpace G.carrier] in
/-- **A base satisfies the hypotheses of `lem:collar-flow` with a larger constant** (Core
`eq:base`). -/
theorem IsFlowBase.mono {S : Scales} {e e' R R' : ℕ} [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {τ₀ τ₀' : ℝ} {B : FlowBase N S} (h : 𝔖.IsFlowBase hG ν U Z τ₀ B)
    (hτ : τ₀ ≤ τ₀') : 𝔖.IsFlowBase hG ν U Z τ₀' B :=
  { h with isBaseRep := h.isBaseRep.mono hτ }

/-- **The conditions on the numbers of a setting in `lem:frame-base`**, with `B₃` that of
`thm:minimiser`: `a^v_0` is at most `c`, and the other numbers have their signs. -/
structure _root_.CoreLean.WilsonLoop.FlowNumbers.IsFrameNumbers (ν : FlowNumbers) (B₃ c : ℝ) :
    Prop where
  B₃_nonneg : 0 ≤ B₃
  a₀v_nonneg : 0 ≤ ν.a₀v
  a₀v_le : ν.a₀v ≤ c
  a₁v_pos : 0 < ν.a₁v
  radius_pos : 0 < ν.radius
  bound_nonneg : 0 ≤ ν.bound
  βd_nonneg : 0 ≤ 1 + (1 + ν.βd) / 2

/-- **The condition on `a^v_0` can be met** (Core `thm:minimiser`, "Constants"): the numbers of
`thm:minimiser` which are beyond a threshold depending on `c` satisfy it. -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.eventually_isFrameNumbers {L : ℕ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ K in MinimiserConstants.orbitRegime L hr hG, ∀ ν : FlowNumbers, ν.a₀v = K.a₀v →
      ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → 0 ≤ 1 + (1 + ν.βd) / 2 →
      ν.IsFrameNumbers K.B₃ c := by
  filter_upwards [MinimiserConstants.eventually_holds ⟨0, 0, fun _ _ ↦ c, fun _ _ ↦ hc⟩]
    with K hK ν h₀ h₁ hρ hB hβ
  exact ⟨K.B₃_pos.le, h₀ ▸ K.a₀v_pos.le, h₀ ▸ hK.a₀v_le, h₁ ▸ K.a₁v_pos, hρ, hB, hβ⟩

section Frame

variable {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
  {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}

/-- **The two settings of `lem:frame-base` and their reference field** (Core `lem:frame-base`): `𝔖₂`
is finer than `𝔖`; both satisfy the hypotheses of `thm:minimiser`; `U` is a reference field of `𝔖`
with the constant `t` and of `𝔖₂` with the constant `t₂`, and in the axial gauge of the second
sequence; `Z` and `Z₂` are the centres of the two settings at the averages of `U`, with polydiscs
which are small against `c`. -/
structure IsFrameSetting (𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂')
    (𝔖 : LocalisedSetting he₁ R₁ he₁' R₁') (hr : G.IsLogRadius r) (hG : G.LieInput)
    (ν : FlowNumbers) (B₃ c : ℝ) (U : GField G S.size) (t t₂ : ℝ) (Z Z₂ : MinimiserCentre G S) :
    Prop where
  two_le : 2 ≤ S.mT
  isFiner : 𝔖₂.IsFiner 𝔖
  one_le : 1 ≤ R₂ * S.L ^ e₂
  minimiserHyp : 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃
  hasCollar : 𝔖.D'.HasCollar 𝔖.Y
  minimiserHyp₂ : 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃
  hasCollar₂ : 𝔖₂.D'.HasCollar 𝔖₂.Y
  isReferenceField : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)
  nonneg : 0 ≤ t
  isReferenceField₂ : IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U)
  nonneg₂ : 0 ≤ t₂
  axial : ∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
    ((restrict 𝔖₂.X U).extend 1) m x = 1
  isReferenceCentre : 𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z
  isReferenceCentre₂ : 𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂
  radius_le : Z.radius ≤ c
  bound_mul_radius_le : ν.bound * Z.radius ≤ c
  bound_mul_radius_le₂ : ν.bound * Z₂.radius ≤ c

/-- **The conclusion of `lem:frame-base`(ii), (iii)** (Core), in the repaired form of
MathePhysics#84, for a family of configurations `W(p) = e^{ia₀𝐒(p)}U`, `p ∈ P`, with transformations
`g(p)`; `g♭ = g ḡ⁻¹`, with `ḡ` the restriction of `g` to `𝐁♭`, and `ϑ`, `K` are the numbers `ϑ_fb`
and `K_fb`. -/
structure IsFrameBase (𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂')
    (𝔖 : LocalisedSetting he₁ R₁ he₁' R₁') (hG : G.LieInput) (ν : FlowNumbers) (ϑ K : ℝ)
    (U : GField G S.size) (t₂ : ℝ) (Z₂ : MinimiserCentre G S) (τ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Set E) (W : E → Config N S.size)
    (A : E → Form1 N S.size) (g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- `W = e^{ia₀𝐒}U` satisfies `eq:base` in the first setting. -/
  isBaseRep : ∀ p ∈ P, IsBaseRep 𝔖 hG ν.βd τ U.toConfig (A p) (W p)
  /-- `W` satisfies with `g♭` the hypothesis of `lem:collar-flow` in the second setting:
  `U_{Y♭}(𝖵_W)` is defined, `W` is its transform by `g♭`, and `g♭ = 1` on `𝐁♭`. -/
  isFlowBase : ∀ p ∈ P, 𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ τ
    ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩
  /-- `eq:frame-base`: `‖g♭(x) - 1‖ ≤ K b♭(y)‖𝐒‖_{∞,Δ♭(y)}` for `x ∈ Δ♭(y)`. -/
  norm_gauge_sub_one_le : ∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, ∀ m,
    (∀ z ∈ 𝔖₂.Y, bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
      𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) →
    ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m
  analyticOnNhd_gauge : ∀ x ∈ 𝔖₂.Y, AnalyticOnNhd ℂ
    (fun p ↦ ((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) P
  gauge_mem : ∀ p ∈ P, (∀ x ∈ 𝔖₂.Y, g p x ∈ G.carrier) →
    ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g p)⁻¹ x ∈ G.carrier
  /-- (iii), the second condition of `eq:base` with the constant `K (t♭ + τ♭)`. -/
  current_le : ∀ p ∈ P, ∀ τ₂ ≤ ϑ,
    (∀ x ∈ 𝔖₂.plusSites, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
    ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.spacingAt x ^ 3 *
      ‖fun μ ↦ current (S.spacing 0 : ℂ) hG (W p) μ x‖ ≤ K * (t₂ + τ₂)

omit [NeZero N] [CompactSpace G.carrier] [NeZero R₂'] in
/-- `b♭(x)‖B(x)‖ ≤ N♭(B; x)`: the spacing is at most the unit. -/
theorem spacingAt_mul_norm_le_unitNorm (𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂')
    (U : Config N S.size) (B : Form1 N S.size) (z : Site S.size) :
    𝔖₂.D'.spacingAt z * ‖fun μ ↦ B μ z‖ ≤ unitNorm U B (𝔖₂.D.spacingAt z) z :=
  (mul_le_mul_of_nonneg_right (𝔖₂.spacingAt_le z) (norm_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))

omit [CompactSpace G.carrier] [NeZero R₁'] in
/-- **`lem:frame-base`(iii), the first statement** (Core): if `𝐒` satisfies the first condition of
`eq:base` of the second setting with the constant `τ♭` at the sites of `Y♭`, then
`‖g♭ - 1‖ ≤ K τ♭` there. -/
theorem IsFrameBase.norm_gauge_sub_one_le_of_unitNorm_le {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'}
    {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {hG : G.LieInput} {ν : FlowNumbers} {ϑ K : ℝ}
    {U : GField G S.size} {t₂ : ℝ} {Z₂ : MinimiserCentre G S} {τ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Set E} {W : E → Config N S.size}
    {A : E → Form1 N S.size} {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsFrameBase 𝔖₂ 𝔖 hG ν ϑ K U t₂ Z₂ τ P W A g) {p : E} (hp : p ∈ P) {τ₂ : ℝ}
    (hA : ∀ x ∈ 𝔖₂.Y, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) {x : Site S.size}
    (hx : x ∈ 𝔖₂.Y) :
    ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₂ :=
  h.norm_gauge_sub_one_le p hp x hx τ₂ fun z hz _ ↦
    (𝔖₂.spacingAt_mul_norm_le_unitNorm _ _ z).trans (hA z hz)

end Frame

/-- **The number `ϑ_fb`** (Core, the proof of `lem:frame-base`): for `ϑ > 0` small against the
numbers `ℓ` (`= L²`), `K`, `B₃`, `C_fl`, `c_g` and the bounds `c`, `c'`, `a₁` (`a^v_1`) and `ρ`,
numbers with `t + τ₀ + γ₀ + s ≤ ϑ` satisfy the conditions on a link family, and every `t♭ ≤ ϑ`
those on a reference field. -/
private theorem exists_threshold {ℓ K B₃ Cfl c c' a₁ ρ : ℝ} (cg : ℝ) (hℓ : 0 ≤ ℓ) (hK : 0 ≤ K)
    (hB₃ : 0 ≤ B₃) (hCfl : 0 ≤ Cfl) (hc : 0 < c) (hc' : 0 < c') (ha₁ : 0 < a₁) (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      (∀ {t τ₀ γ₀ s : ℝ}, 0 ≤ t → 0 ≤ τ₀ → 0 ≤ γ₀ → 0 ≤ s → t + τ₀ + γ₀ + s ≤ ϑ →
        γ₀ ≤ 1 ∧ t + 20 * (τ₀ + Cfl * s) ≤ c ∧
        max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s)) ≤ (1 + Cfl) * (t + τ₀ + s) ∧
        (1 + Cfl) * (t + τ₀ + s) ≤ c ∧ K * ((1 + Cfl) * (t + τ₀ + s)) ≤ ρ ∧
        2 * (|cg| * s) + γ₀ ≤ 1 / 32 ∧ 2 * (ℓ * (t + 20 * (τ₀ + Cfl * s))) ≤ a₁ ∧
        B₃ * (2 * (ℓ * (t + 20 * (τ₀ + Cfl * s)))) ≤ c ∧
        2 * (ℓ * (B₃ * (2 * (ℓ * (t + 20 * (τ₀ + Cfl * s)))))) ≤ a₁) ∧
      ∀ {t : ℝ}, t ≤ ϑ → t ≤ c ∧ K * t ≤ ρ ∧ B₃ * (2 * (ℓ * t)) ≤ c ∧ 2 * (ℓ * t) ≤ a₁ ∧
        ℓ * t ≤ c' := by
  have small (M : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ϑ : ℝ in 𝓝[>] 0, M * ϑ ≤ δ :=
    eventually_const_mul_le_nhdsGT_zero M hδ
  obtain ⟨ϑ, h1, hα, hγ, ha, hB, hBa, hKρ, hBt, hat, hct, hϑ⟩ :
      ∃ ϑ : ℝ, 1 * ϑ ≤ 1 ∧ 20 * (1 + Cfl) * ϑ ≤ c ∧ (2 * |cg| + 1) * ϑ ≤ 1 / 32 ∧
        2 * (ℓ * (20 * (1 + Cfl))) * ϑ ≤ a₁ ∧ B₃ * (2 * (ℓ * (20 * (1 + Cfl)))) * ϑ ≤ c ∧
        2 * (ℓ * (B₃ * (2 * (ℓ * (20 * (1 + Cfl)))))) * ϑ ≤ a₁ ∧ K * (1 + Cfl) * ϑ ≤ ρ ∧
        B₃ * (2 * ℓ) * ϑ ≤ c ∧ 2 * ℓ * ϑ ≤ a₁ ∧ ℓ * ϑ ≤ c' ∧ 0 < ϑ :=
    ((small _ one_pos).and <| (small _ hc).and <| (small _ (by norm_num)).and <|
      (small _ ha₁).and <| (small _ hc).and <| (small _ ha₁).and <| (small _ hρ).and <|
      (small _ hc).and <| (small _ ha₁).and <| (small _ hc').and self_mem_nhdsWithin).exists
  have hC := mul_nonneg hCfl hϑ.le
  refine ⟨ϑ, hϑ, fun {t τ₀ γ₀ s} ht hτ₀ hγ₀ hs hsum ↦ ?_, fun {t} ht ↦ ?_⟩
  · have hσ : t + τ₀ + s ≤ ϑ := by linarith
    have hs1 : s ≤ 1 := by linarith
    have hαϑ : t + 20 * (τ₀ + Cfl * s) ≤ 20 * (1 + Cfl) * ϑ := by
      have := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ 20 * (1 + Cfl))
      nlinarith [mul_nonneg hCfl ht, mul_nonneg hCfl hτ₀]
    have hτϑ : (1 + Cfl) * (t + τ₀ + s) ≤ (1 + Cfl) * ϑ := by gcongr
    refine ⟨by linarith, hαϑ.trans hα, max_le ?_ (by nlinarith), hτϑ.trans (by nlinarith), ?_, ?_,
      ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hCfl ht, mul_le_mul_of_nonneg_left hs1 (mul_nonneg hCfl hτ₀)]
    · exact (mul_le_mul_of_nonneg_left hτϑ hK).trans ((mul_assoc _ _ _).symm.trans_le hKρ)
    · have : s ≤ ϑ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg cg)]
    · refine le_trans ?_ ha
      calc _ ≤ 2 * (ℓ * (20 * (1 + Cfl) * ϑ)) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ hB
      calc _ ≤ B₃ * (2 * (ℓ * (20 * (1 + Cfl) * ϑ))) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ hBa
      calc _ ≤ 2 * (ℓ * (B₃ * (2 * (ℓ * (20 * (1 + Cfl) * ϑ))))) := by gcongr
        _ = _ := by ring
  · refine ⟨ht.trans (by nlinarith), (mul_le_mul_of_nonneg_left ht hK).trans ?_, ?_, ?_,
      (mul_le_mul_of_nonneg_left ht hℓ).trans hct⟩
    · nlinarith [mul_nonneg hK hC]
    · refine le_trans ?_ hBt
      rw [← mul_assoc 2, ← mul_assoc B₃]
      gcongr
    · refine le_trans ?_ hat
      rw [← mul_assoc]
      gcongr

/-- **The configuration of a link as a base of a finer sequence** (Core `lem:frame-base`(ii), (iii),
in the repaired form of MathePhysics#84): there is `c > 0`, depending on `G`, `r_G` and `L` only,
and for numbers `ν` with `a^v_0 ≤ c`, `B₃`, `C_fl` and `c_g` there are `ϑ_fb > 0` and `K_fb ≥ 1`,
with the following property.

Let the two settings, the reference field `U` with the constants `t` and `t♭ ≤ ϑ_fb`, and the
centres be as in `IsFrameSetting`.  Let `𝔶`, `g` be the maps of `lem:collar-flow` for the first
setting, and `I(p) = (W₀, 𝐒₀, g₀, 𝒜, E)` a holomorphic family of data with real points
(`IsFlowFamily`), with `t + τ₀ + γ₀ + s ≤ ϑ_fb`.  Then there are forms `𝐒(p)` with which the
configurations `W = e^{ia₀𝔶}W₀ = e^{ia₀𝐒}U` and the transformations `g` satisfy the conclusion of
`lem:frame-base` (`IsFrameBase`), where the constant of the base is `K_fb (t + τ₀ + s)`.

Moreover, if `U` is on `Y'` the minimal configuration in the axial gauge at its averages for the
first localised sequence, then it is so on `Y♭` for the second. -/
theorem exists_isFrameBase (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ν : FlowNumbers} {B₃ Cfl : ℝ} (cg : ℝ), ν.IsFrameNumbers B₃ c → 0 ≤ Cfl →
      ∃ ϑfb Kfb : ℝ, 0 < ϑfb ∧ 1 ≤ Kfb ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'}
      {U : GField G S.size} {t t₂ : ℝ} {Z Z₂ : MinimiserCentre G S},
      IsFrameSetting 𝔖₂ 𝔖 hr hG ν B₃ c U t t₂ Z Z₂ → t₂ ≤ ϑfb →
      ∀ {ϑ : ℝ} {Cβ : ℝ → ℝ} {y : FlowArgument N S → Form1 N S.size}
      {g : FlowArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖.IsCollarFlowMap hG ν ϑ Cfl cg Cβ (restrict 𝔖.X U) Z t y g →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P sℝ : Set E}
      {I : E → FlowArgument N S} {τ₀ γ₀ s : ℝ},
      𝔖.IsFlowFamily hG ν ϑ (restrict 𝔖.X U) Z τ₀ γ₀ s P sℝ I → 0 ≤ τ₀ → 0 ≤ γ₀ → 0 ≤ s →
      t + τ₀ + γ₀ + s ≤ ϑfb →
      (∃ A : E → Form1 N S.size, IsFrameBase 𝔖₂ 𝔖 hG ν ϑfb Kfb U t₂ Z₂ (Kfb * (t + τ₀ + s)) P
        (fun p ↦ expMul (S.spacing 0 : ℂ) (y (I p)) (I p).config) A (fun p ↦ g (I p))) ∧
      ∀ {𝔱 : TransportRule G S}, restrict 𝔖.Y U =
          axialMinimiser hr 𝔖.D' 𝔖.Y hG 𝔱 ν.a₀v ν.a₁v (Data.averages hr U) →
        restrict 𝔖₂.Y U =
          axialMinimiser hr 𝔖₂.D' 𝔖₂.Y hG 𝔱 ν.a₀v ν.a₁v (Data.averages hr U) := by
  obtain ⟨c₁, hc₁, h₁⟩ := IsCollarFlowMap.exists_isLinkFamily (G := G) hr hG L
  obtain ⟨c₂, K₂, hc₂, hK₂, h₂⟩ := IsFiner.exists_isFlowBase.{_} (G := G) hr hG L
  obtain ⟨c₃, K₃, hc₃, hK₃, h₃⟩ :=
    exists_pow_mul_norm_current_le_of_isFlowBase (G := G) hr hG hGc L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, one_pos, fun {ν B₃ Cfl} cg _ _ ↦
      ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩⟩
  have hc₄ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  refine ⟨min c₁ (min c₂ c₃), by positivity, ?_⟩
  intro ν B₃ Cfl cg ⟨hB₃, ha₀, ha₀c, ha₁, hρ, hB₆, hβ⟩ hCfl
  simp only [le_min_iff] at ha₀c
  obtain ⟨K, hKdef⟩ : ∃ K, K = max K₂ K₃ := ⟨_, rfl⟩
  have hK₂K : K₂ ≤ K := hKdef ▸ le_max_left _ _
  have hK₃K : K₃ ≤ K := hKdef ▸ le_max_right _ _
  have hK : 1 ≤ K := hK₂.trans hK₂K
  obtain ⟨ϑfb, hϑ₀, hnum, href⟩ := exists_threshold (ℓ := (L : ℝ) ^ 2) cg (by positivity)
    (by positivity : 0 ≤ K) hB₃ hCfl (by positivity : 0 < min c₁ (min c₂ c₃)) hc₄ ha₁ hρ
  have hKfb : 1 ≤ K * (1 + B₃ + ν.bound) := one_le_mul_of_one_le_of_one_le hK (by linarith)
  have hKle : K ≤ K * (1 + B₃ + ν.bound) * (1 + Cfl) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  refine ⟨ϑfb, K * (1 + B₃ + ν.bound) * (1 + Cfl), hϑ₀,
    one_le_mul_of_one_le_of_one_le hKfb (by linarith), ?_⟩
  intro S hS e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 U t t₂ Z Z₂ hFS ht₂ϑ ϑ Cβ y g
    hfl E _ _ P sℝ I τ₀ γ₀ s hI hτ₀ hγ₀ hs₀ hsum
  obtain ⟨hmT, h, hRM, H, hY, H₂, hY₂, hU, ht, hU₂, ht₂, hax, hZ, hZ₂, hZρ, hZB, hZ₂B⟩ := hFS
  simp only [le_min_iff] at hZρ hZB hZ₂B
  obtain ⟨hγ1, hα, hτ, hτc, hKτ, hγ, hε, hBε, hBaε⟩ := hnum ht hτ₀ hγ₀ hs₀ hsum
  obtain ⟨ht₂c, -, hBt₂, hta₂, -⟩ := href ht₂ϑ
  simp only [le_min_iff] at hα hτc hBε ht₂c hBt₂
  have hσ₀ : 0 ≤ (1 + Cfl) * (t + τ₀ + s) := by positivity
  have hε₀ : 0 ≤ 2 * ((L : ℝ) ^ 2 * (t + 20 * (τ₀ + Cfl * s))) := by positivity
  have hKσ : (1 + Cfl) * (t + τ₀ + s) ≤ K * (1 + B₃ + ν.bound) * (1 + Cfl) * (t + τ₀ + s) := by
    rw [mul_assoc (K * _)]
    exact le_mul_of_one_le_left hσ₀ hKfb
  obtain ⟨A, hA⟩ := h₁ hS hmT H.two_mul_L_le hY ha₀ ha₀c.1 hU ht (hZ.bound_eq ▸ hB₆) hZρ.1
    (hZ.bound_eq ▸ hZB.1) hfl hCfl hI hτ₀ hs₀ hγ1 hα.1
  have hA' := fun p hp ↦ (hA.isBaseRep p hp).mono hτ
  have hunit (p) (hp : p ∈ P) (x) (hx : x ∈ 𝔖₂.Y) :
      unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ (1 + Cfl) * (t + τ₀ + s) :=
    (unitNorm_mono_unit (𝔖₂.D.spacingAt_pos x).le (h.unit_le x hx)).trans
      ((hA' p hp).unitNorm_le x (h.Y_subset hx))
  obtain ⟨hB, hanal, hreal⟩ := h₂ hS hmT h hB₃ ha₀ ha₀c.2.1 hβ H hY H₂ hY₂ hU₂ ht₂ ht₂c.2.1
    hBt₂.2.1 hta₂ hax hZ.toIsRegularCentre hZ₂ (hZ₂.bound_eq ▸ hB₆) (hZ₂.bound_eq ▸ hZ₂B.2.1) hA hγ
    hε₀ hε hBε.2.1 hBaε hσ₀ hτc.2.1 ((mul_le_mul_of_nonneg_right hK₂K hσ₀).trans hKτ) hunit
  -- the bound of `g♭` on a block
  have hblock (p) (hp : p ∈ P) (x) (hx : x ∈ 𝔖₂.Y) (m : ℝ)
      (hm : ∀ z ∈ 𝔖₂.Y, bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
        𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) :
      ‖((𝔖₂.D'.centreGauge (g (I p))⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * (1 + B₃ + ν.bound) * (1 + Cfl) * m := by
    have hm₀ : 0 ≤ m :=
      (mul_nonneg (𝔖₂.D'.spacingAt_pos x).le (norm_nonneg _)).trans (hm x hx rfl)
    refine (((hB p hp).2 x hx).1 (min m ((1 + Cfl) * (t + τ₀ + s)))
      ((min_le_right _ _).trans hτc.2.1) fun z hz hzx ↦ le_min (hm z hz hzx)
        ((𝔖₂.spacingAt_mul_norm_le_unitNorm _ _ z).trans (hunit p hp z hz))).trans ?_
    exact mul_le_mul (hK₂K.trans hKle) (min_le_left _ _) (le_min hm₀ hσ₀) (by linarith)
  refine ⟨⟨A, {
    isBaseRep := fun p hp ↦ (hA' p hp).mono hKσ
    isFlowBase := fun p hp ↦ (hB p hp).1.mono (hτ.trans hKσ)
    norm_gauge_sub_one_le := hblock
    analyticOnNhd_gauge := hanal
    gauge_mem := fun p _ ↦ hreal p
    current_le := fun p hp τ₂ hτ₂ hAτ x hx ↦ ?_ }⟩, fun {𝔱} hmin ↦ ?_⟩
  · have hτ₂₀ : 0 ≤ τ₂ := (unitNorm_nonneg (𝔖₂.D.spacingAt_pos x).le).trans
      (hAτ x (𝔖₂.Y_subset_plusSites hx))
    obtain ⟨hτ₂c, hKτ₂, -⟩ := href hτ₂
    have hK₃τ : K₃ * τ₂ ≤ Z₂.radius :=
      ((mul_le_mul_of_nonneg_right hK₃K hτ₂₀).trans hKτ₂).trans hZ₂.radius_le
    refine (h₃ hS hmT hRM hB₃ H₂ hY₂ hU₂ ht₂ ht₂c.2.2 hBt₂.2.2 hta₂ hZ₂
      (hZ₂.bound_eq ▸ hB₆) (hB p hp).1 ((le_min_iff.1 (le_min_iff.1 hτ₂c).2).2) hK₃τ
      ((mul_le_mul_of_nonneg_left hK₃τ (hZ₂.bound_eq ▸ hB₆)).trans (hZ₂.bound_eq ▸ hZ₂B.2.2))
      (fun z hz ↦ ?_) x hx).trans ?_
    · rw [𝔖₂.unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hz]
      exact hAτ z hz
    · rw [hZ₂.bound_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc K₃ * (1 + B₃ + ν.bound) ≤ K * (1 + B₃ + ν.bound) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  · subst hS
    obtain ⟨-, -, -, hta, htc⟩ := href (by linarith : t ≤ ϑfb)
    exact h.restrict_eq_axialMinimiser_averages H hY H₂ hY₂ hU ht htc hta hmin

end LocalisedSetting

end CoreLean.WilsonLoop

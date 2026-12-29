module

public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.ChainCentreNumbers
public import CoreLean.WilsonLoop.Core.ChainCentreReference
public import CoreLean.WilsonLoop.Core.FrameBaseCurrent

/-!
# Transforms of a minimiser are bases for the links of a chain in a finer setting

Core, `prop:third-pair-base`, "The third configuration as a minimiser of the settings", "The base as
a transform of the minimiser" and "The current".  A configuration `W = e^{ia₀𝐒}U` over a reference
field `U` of a setting on `Y♭` is known to be, on `Y♭`, a transform of the minimiser of a coarser
setting on a larger set.  Then it satisfies the conditions of `def:chain-base` in the setting on
`Y♭`: it is the transform `U_{Y♭}(𝖵_W)^{g♭}` of the minimiser at its own averages, with `g♭`
holomorphic in the parameters, real at the real ones and near the identity, and its current is
bounded by the constant of the reference field and the bound of `𝐒`.

## Main statements

* `HasSupportMovedMinimiser.exists_isReferenceCentre`: a reference field has a centre, the averages
  of the field and their minimal configuration.
* **`LocalisedSetting.IsFiner.exists_isChainBaseAt_of_isMinimiserFamily`**: the conditions of
  `def:chain-base` in one setting, from the bounds of the form and its first differences.

## Implementation notes

* **The current.**  `def:chain-base`(iii) bounds the current of `W`.  It is not a hypothesis here:
  at each parameter the configuration is a base with *some* constant, since the lattice is finite,
  so that `W = U_{Y♭}(𝖵_W)^{g♭}` holds, and this identity bounds the current
  (`LocalisedSetting.exists_pow_mul_norm_current_le_of_isFlowBase`) by a constant which does not
  depend on that with which the configuration was known to be a base.
* **The averages of the base** (`eq:third-base-averages`) are not used: the identity follows from
  the uniqueness of the minimal configuration at the real parameters and extends by holomorphy.
* The centre of the reference field may have any polydisc which contains that of the numbers of the
  flow; only the smallness of the latter is asked.

## References

* Core, `prop:third-pair-base`, `def:chain-base`, `eq:base`, `lem:frame-base`(ii), (iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Transports LatticePaths SupportField RetainedVariational SequenceIndex PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The centre of a reference field** (Core, before `eq:localised-minimiser`;
`lem:support-moved-minimiser`): a gauge field `U` which is a reference field with a small constant
`t` of a setting with a support has a centre, the averages `𝖵_U` with their minimal configuration in
the axial gauge.  The field `U` itself need not be minimal.  The numbers `ν` are those of the
theorems, with a polydisc of a radius at most `C_dε`, for a number `ε` with `2L²t ≤ ε` and
`C'_dε ≤ a^v_1`. -/
theorem _root_.CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isReferenceCentre
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) {S : Scales} {e e' R R' : ℕ} [NeZero R'] {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'} (hD : K.Fits 𝔖.D')
    (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e') (hR : 27 ≤ R') {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (hsupp : 𝔖.IsSupport K.eM₁ heM₁ K.R₂) {ν : FlowNumbers} (h₀ : ν.a₀v = K.a₀v)
    (h₁ : ν.a₁v = K.a₁v) (hb : ν.bound = Kd.B₆) {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v)
    (hν : ν.radius ≤ Kd.Cd * ε) {U : GField G S.size} {t : ℝ}
    (hU : IsReferenceField 𝔖 hG t (restrict 𝔖.X U)) (ht : 0 ≤ t)
    (htc : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L) (htε : 2 * ((S.L : ℝ) ^ 2 * t) ≤ ε) :
    ∃ Z, 𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z := by
  obtain ⟨W, hW⟩ := hsupp
  have H := hK.minimiserHyp hD W
  have hcells := H.containsLayerBlocks
  have hdata := hU.isRegularData_averages (hr := hr) ht htc H.two_mul_L_le (fun _ ↦ subset_rfl)
    𝔖.Y_subset_X (hW ▸ H.hasCollar)
  rw [hW] at hcells
  have hZ := hS.isRegularCentre hK hD hM hR W hε hCd' (Z := ⟨Data.averages hr U, (axialMinimiser hr
    𝔖.D' W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr U)).extend 1,
    Kd.Cd * ε, Kd.B₆⟩) (hW ▸ hdata.mono htε) (restrict_extend _ _) rfl rfl
  rw [hW, ← h₀, ← h₁] at hZ
  exact ⟨_, { hZ with
    data_eq := fun i hi b hb hbY ↦ by
      have hbY' := Scales.mem_bondsWithin.1 hbY
      exact Data.averages_apply_congr_of_restrict_eq (W := 𝔖.X) (restrict_extend _ _).symm hi
        ((hcells i hi b hb hbY'.1 hbY'.2).trans 𝔖.Y_subset_X)
    radius_le := hν
    bound_eq := hb.symm }⟩

/-- **Transforms of a minimiser are bases for the links of a chain in a finer setting** (Core,
`prop:third-pair-base`, "The third configuration as a minimiser of the settings", "The base as a
transform of the minimiser", "The current"): there are `c > 0` and `K ≥ 1`, depending on `G`, `r_G`
and `L` only, with the following property.  Let a setting on `Y♭` be finer than one on `Y'`, and `U`
a reference field of it with a small constant `t♭`, in the axial gauge of its given sequence, which
has a centre.  Let `𝐒(p)` be a family of `1`-forms with values in `𝔤^c` with `N(𝐒; x) ≤ τ♭` at the
sites of `Y♭^∼` and with the Hölder condition of `eq:base` with the constant `τ♭`.  If the
configurations `W = e^{ia₀𝐒}U` are at the real parameters transforms on `Y♭` of the minimisers of
the setting on `Y'` (`IsMinimiserFamily`), then `U` and `W` satisfy the conditions of
`def:chain-base` in the setting on `Y♭` with `t♭` and `K (1 + B₃ + B₆)(t♭ + τ♭)`. -/
theorem IsFiner.exists_isChainBaseAt_of_isMinimiserFamily (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsFiner 𝔖 → 1 ≤ R₂ * S.L ^ e₂ → ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ → 0 ≤ ν.a₀v →
      ν.a₀v ≤ c → 0 ≤ ν.bound → ν.bound * ν.radius ≤ c →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y →
      𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃ → 𝔖₂.D'.HasCollar 𝔖₂.Y →
      ∀ {U : GField G S.size} {t₂ : ℝ}, IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U) → 0 ≤ t₂ →
      t₂ ≤ c → B₃ * (2 * ((L : ℝ) ^ 2 * t₂)) ≤ c → 2 * ((L : ℝ) ^ 2 * t₂) ≤ ν.a₁v →
      (∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖₂.X U).extend 1) m x = 1) →
      (∃ Z₂, 𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P sℝ : Set E}
      {A : E → Form1 N S.size} {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {γ ε τ₂ : ℝ},
      𝔖₂.IsMinimiserFamily 𝔖 hr hG ν.a₀v Z γ ε P sℝ
        (fun p ↦ expMul (S.spacing 0 : ℂ) (A p) U.toConfig) g → γ ≤ 1 / 32 → 0 ≤ ε →
      ε ≤ ν.a₁v → B₃ * ε ≤ c → 2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ₂ → τ₂ ≤ c →
      K * τ₂ ≤ ν.radius → (∀ p ∈ P, ∀ b ∈ bondsIn 𝔖₂.X, A p b.1 b.2 ∈ G.lieC) →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.X, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, ∀ z ∈ 𝔖₂.X, ∀ path, IsShortest x z path →
        d1 x z ≤ S.L ^ 𝔖₂.D'.toDomSeq.sc x →
          𝔖₂.D.spacingAt x * 𝔖₂.D'.spacingAt x * gradIncrement U.toConfig (A p) x z path ≤
            τ₂ * ((d1 x z : ℝ) / S.L ^ 𝔖₂.D'.toDomSeq.sc x) ^ ((1 + ν.βd) / 2)) →
      𝔖₂.IsChainBaseAt hr hG ν P sℝ U A t₂ (K * (1 + B₃ + ν.bound) * (t₂ + τ₂)) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h₁⟩ :=
    IsFiner.exists_isFlowBase_of_isMinimiserFamily.{_} (G := G) hr hG L
  obtain ⟨c₂, K₂, hc₂, hK₂, h₂⟩ :=
    exists_pow_mul_norm_current_le_of_isFlowBase (G := G) hr hG hGc L
  refine ⟨min c₁ c₂, max K₁ K₂, by positivity, hK₁.trans (le_max_left _ _), ?_⟩
  intro S hS hmT e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin hRM ν B₃ hB₃ ha₀ ha₀c
    hB₆ hBρ H hY H₂ hY₂ U t₂ hU ht ht₂ hBt hta hax hcentre Z hZ E _ _ P sℝ A g γ ε τ₂ hF hγ hε hεa
    hBε hBεa hτ₂ hτ₂c hKτ hAm hA hgrad
  obtain ⟨Z₀, hZ₀⟩ := hcentre
  rw [le_min_iff] at ha₀c ht₂ hBt hBρ hBε hτ₂c
  -- the centre with the radius of the numbers of the flow
  have hZ₂ : 𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) (Z₀.withRadius ν.radius) :=
    hZ₀.withRadius le_rfl
  have hbd : (Z₀.withRadius ν.radius).bound = ν.bound := hZ₂.bound_eq
  have hK₁τ : K₁ * τ₂ ≤ ν.radius := (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ₂).trans hKτ
  have hK₂τ : K₂ * τ₂ ≤ ν.radius := (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ₂).trans hKτ
  set M := max K₁ K₂ * (1 + B₃ + ν.bound) * (t₂ + τ₂) with hM
  have hM₂ : K₂ * (1 + B₃ + ν.bound) * (t₂ + τ₂) ≤ M := by
    rw [hM]
    gcongr
    exact le_max_right _ _
  have hM₁ : K₁ * τ₂ ≤ M := by
    rw [hM, mul_assoc]
    refine mul_le_mul (le_max_left _ _) ?_ hτ₂ (zero_le_one.trans (hK₁.trans (le_max_left _ _)))
    nlinarith [mul_nonneg (add_nonneg hB₃ hB₆) (add_nonneg ht hτ₂)]
  have hM₀ : τ₂ ≤ M := (le_mul_of_one_le_left hτ₂ hK₁).trans hM₁
  -- at each parameter the configuration is a base with some constant
  set J : E → Site S.size → ℝ := fun p x ↦ 𝔖₂.D'.spacingAt x ^ 3 * ‖fun μ ↦
    current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (A p) U.toConfig) μ x‖ with hJ
  have hJ₀ (p) (x) : 0 ≤ J p x :=
    mul_nonneg (pow_pos (𝔖₂.D'.spacingAt_pos x) 3).le (norm_nonneg _)
  have hrep {p} (hp : p ∈ P) {τ : ℝ} (hτ : τ₂ ≤ τ) (hcur : ∀ x ∈ 𝔖₂.Y, J p x ≤ τ) :
      IsBaseRep 𝔖₂ hG ν.βd τ U.toConfig (A p)
        (expMul (S.spacing 0 : ℂ) (A p) U.toConfig) :=
    { eq := .refl _ _
      form_mem := hAm p hp
      unitNorm_le := fun x hx ↦ (hA p hp x (𝔖₂.Y_subset_X hx)).trans hτ
      current_le := hcur
      gradIncrement_le := fun x hx z hz path hpath hd ↦
        (hgrad p hp x hx z hz path hpath hd).trans (by gcongr) }
  obtain ⟨hB, han, hreal⟩ := h₁ hS hmT hfin hB₃ ha₀ ha₀c.1 H hY H₂ hY₂ hU ht ht₂.1 hBt.1 hta hax hZ
    hZ₂ (hbd ▸ hB₆) (hbd ▸ hBρ.1) hF (τ := fun p ↦ τ₂ + ∑ x ∈ 𝔖₂.Y, J p x)
    (fun p hp ↦ hrep hp (le_add_of_nonneg_right (sum_nonneg fun x _ ↦ hJ₀ p x)) fun x hx ↦
      (single_le_sum (fun x _ ↦ hJ₀ p x) hx).trans (le_add_of_nonneg_left hτ₂))
    hγ hε hεa hBε.1 hBεa hτ₂ hτ₂c.1 hK₁τ fun p hp x hx ↦ hA p hp x (𝔖₂.Y_subset_X hx)
  have hUU := eqOnBondsIn_toConfig_extend_restrict 𝔖₂.X U 1
  -- the current, from the identity
  have hcur (p) (hp : p ∈ P) (x) (hx : x ∈ 𝔖₂.Y) : J p x ≤ M := by
    refine (h₂ hS hmT hRM hB₃ H₂ hY₂ hU ht ht₂.2 hBt.2 hta hZ₂ (hbd ▸ hB₆) (hB p hp).1 hτ₂c.2 hK₂τ
      ?_ (fun y hy ↦ ?_) x hx).trans (hbd ▸ hM₂)
    · rw [hbd]
      exact (mul_le_mul_of_nonneg_left hK₂τ hB₆).trans hBρ.2
    · rw [𝔖₂.unitNorm_congr_of_mem_plusSites hUU _ _ hy]
      exact hA p hp y (𝔖₂.plusSites_subset_X hy)
  exact ⟨hU, ⟨_, _, hZ₂, han, fun p hp ↦ hreal p (hF.gauge_mem_carrier p hp), fun p hp ↦
    ⟨fun x hx ↦ ((hB p hp).2 x hx).2.trans hM₁, { (hB p hp).1 with
      isBaseRep := (hrep hp hM₀ (hcur p hp)).congr hUU.symm (.refl _ _) }⟩⟩,
    fun p hp x hx ↦ (hA p hp x hx).trans hM₀⟩

end CoreLean.WilsonLoop.LocalisedSetting

end

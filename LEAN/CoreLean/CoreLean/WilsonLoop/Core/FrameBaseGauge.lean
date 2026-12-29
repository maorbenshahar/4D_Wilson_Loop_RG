module

public import CoreLean.WilsonLoop.Core.AxialTransformUnique
public import CoreLean.WilsonLoop.Core.FrameBase

/-!
# The gauge transformation of a base in a finer setting

Let `W = e^{ia₀𝐒}U` be the configuration of a link in a setting, `W = U_{Y'}(𝖣)^g` on `Y'`, and let
a nested setting on `Y♭` be given (`IsNested`, in particular `IsFiner`).
Core `lem:frame-base`(ii) states
that the minimiser `U_{Y♭}(𝖵_W)` of the second setting is defined and that `W = U_{Y♭}(𝖵_W)^{g♭}` on
`Y♭`, where `g♭(x) = g(x)g(x')⁻¹`, `x'` the block centre of `x` in the second sequence.  So `W`
satisfies the hypotheses of `lem:collar-flow` in the second setting.

## Main definitions

* `LocalisedSetting.IsLinkFamily`: a holomorphic family of configurations of links with real points.
* `LocalisedSetting.IsMinimiserFamily`: a holomorphic family of configurations which at the real
  points are transforms, on the domain of a finer setting, of the minimisers of the coarser one.

## Main statements

* `LocalisedSetting.exists_isMinimiserAtDefined_of_isBaseRep`: `U_{Y'}(𝖵_W)` is defined for a
  complex base `W` with a small constant, about the centre of a reference field.
* `LocalisedSetting.IsNested.exists_isFlowBase` covers the common hole of `lem:stage-frame`.
  The minimiser comparison uses only the support and layer inclusions. Its gauge is trivial
  at every block centre, including the centres next to the hole.
* `LocalisedSetting.IsFiner.exists_eqOnBondsIn_gauge_minimiserAt`: the identity `eq:frame-base` at
  real parameters.
* `LocalisedSetting.IsFiner.exists_isFlowBase_of_isMinimiserFamily`: `lem:frame-base`(ii) for a
  family which is a base in the finer setting only (`prop:third-pair-base`).
* **`LocalisedSetting.IsFiner.exists_isFlowBase`: `lem:frame-base`(ii)** and the first statement of
  (iii), for a holomorphic family with real points.

## Implementation notes

* **The parameters.**  The Core obtains the identity from `lem:complex-minimisers`, at every complex
  configuration of a link.  Here it is proved at the real points of a family, by the uniqueness of
  the minimal configuration, and extended by holomorphy.  So the family has to be connected to its
  real points: the holomorphic functions on `P` which vanish on `sℝ` vanish
  (`IsLinkFamily.eq_zero`).  A polydisc in `𝔤^c` has this property with its points in `𝔤`
  (`eqOn_rowPolydiscC_of_eqOn_rowPolydisc`).
* **The size of `g♭`** is that of the form on the block (`eq:frame-base`), and with a bound `τ♭` of
  the first condition of `eq:base` on `Y♭` it is `C_f τ♭`.
* The reference field `U` need not be critical: the centres are those of its averages.

## References

* Core `lem:frame-base`, `lem:minimiser-function`(ii), (iii), `prop:comparison`(i),
  `lem:average-domain`(ii), `prop:relative-average-order`(vi), `lem:gauged-bound`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SmallFieldBlocks RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LocalisedSetting

/-! ### The minimiser at the averages of a base is defined -/

section Defined

variable {S : Scales} {e e' R R' : ℕ} [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {B₃ t : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}

/-- **The field of the centre of a reference field is regular** (Core, the proof of
`lem:frame-base`(ii), "The minimiser of the reference field"; `thm:minimiser`(i)): with the constant
`B₃ 2L²t`, as the averages of the reference field are regular with `2L²t`. -/
theorem IsReferenceCentre.restrict_field_mem_regularFields (hZ : 𝔖.IsReferenceCentre hr hG ν U Z)
    (H : 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃) (hY : 𝔖.D'.HasCollar 𝔖.Y)
    (hU : IsReferenceField 𝔖 hG t U) (ht : 0 ≤ t)
    (hc : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L)
    (ha : 2 * ((S.L : ℝ) ^ 2 * t) ≤ ν.a₁v) :
    restrict 𝔖.Y Z.field ∈ regularFields 𝔖.D' 𝔖.Y hG (B₃ * (2 * ((S.L : ℝ) ^ 2 * t))) := by
  have hU' : IsReferenceField 𝔖 hG t (restrict 𝔖.X (U.extend 1)) := by rwa [restrict_extend]
  have hreg := hU'.isRegularData_averages (hr := hr) ht hc H.two_mul_L_le (fun _ ↦ subset_rfl)
    𝔖.Y_subset_X hY
  have heq : Z.data.EqOnLayers 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) :=
    ⟨fun i hi b hb h₁ h₂ ↦ hZ.data_eq i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
  rw [hZ.restrict_field]
  exact H.axialMinimiser_mem_regularFields _ (by positivity) ha
    ((heq.isRegularData_iff_of_containsPlaquetteBlocks H.two_mul_L_le
      (hY.containsPlaquetteBlocks H.two_mul_L_le)).2 hreg)

/-- **The minimiser at the averages of a base is defined** (Core `lem:frame-base`(ii), "the
configuration `U_{Y♭}(𝖵_W)` of the second setting is defined"): there are `c > 0` and `K ≥ 1`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `U` be a reference field
with a small constant `t`, `Z` its centre, and `W = e^{ia₀𝐒}U` on `Y'` with `𝐒` in `𝔤^c` and
`b(x)‖𝐒(x)‖ ≤ τ` at the sites of `Y'`, with `τ ≤ c`, `K τ` at most the radius of the polydisc and
`B₆ K τ ≤ c`.  Then the averages of `W` on the bonds in `Y'` of the layers are defined, and so is
the minimiser at them. -/
theorem exists_isMinimiserAtDefined_of_isBaseRep (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
      {ν : FlowNumbers} {B₃ : ℝ}, 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t : ℝ},
      IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c → B₃ * (2 * ((L : ℝ) ^ 2 * t)) ≤ c →
      2 * ((L : ℝ) ^ 2 * t) ≤ ν.a₁v → 𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound →
      ∀ {A : Form1 N S.size} {W : Config N S.size} {τ : ℝ},
      EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) →
      (∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn 𝔖.Y, 𝔖.D'.spacingAt b.2 * ‖A b.1 b.2‖ ≤ τ) → 0 ≤ τ → τ ≤ c →
      K * τ ≤ Z.radius → Z.bound * (K * τ) ≤ c →
      (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        S.IsAverageDefined i hi W b) ∧
      𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z (S.complexAverages W) := by
  obtain ⟨c, K, hc, hK, h⟩ :=
    DomainSeq.IsSupportBackgroundBase.exists_isMinimiserAtDefined_expMul (G := G) hr hG L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hL2 : 0 < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hL) 2
  refine ⟨min c (regAvgSmallConst G r L / (L : ℝ) ^ 2), K, by positivity, hK, ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν B₃ H hY U Z t hU ht htc hBt hta hZ hB₆ A W τ hW hA hAτ hτ
    hτc hKτ hBτ
  subst hS
  obtain ⟨htc₁, htc₂⟩ := le_min_iff.1 htc
  rw [le_div_iff₀' hL2] at htc₂
  have hcells := hY.containsLayerBlocks H.two_mul_L_le
  -- the two fields are regular with one constant
  set α := max t (B₃ * (2 * ((S.L : ℝ) ^ 2 * t)))
  have hUY : restrict 𝔖.Y (U.extend 1) ∈ regularFields 𝔖.D' 𝔖.Y hG α := by
    refine regularFields_mono (le_max_left _ _) (restrict_mem_regularFields_of_inter_subset
      (D := 𝔖.D) 𝔖.Y_subset_X (fun j ↦ inter_subset_left.trans (𝔖.Ω_subset j)) ?_)
    rw [restrict_extend]
    exact hU.mem_regularFields
  have hU₀ := regularFields_mono (le_max_right t _)
    (hZ.restrict_field_mem_regularFields H hY hU ht htc₂ hta)
  -- the form, continued by zero
  classical
  set F : Form1 N S.size := fun μ x ↦ if (μ, x) ∈ bondsIn 𝔖.Y then A μ x else 0
  have hWF : EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) F (U.extend 1).toConfig) := by
    intro b hb
    rw [hW b hb]
    simp only [expMul, F, ite_eq_left hb]
  have hFm (μ x) : F μ x ∈ G.lieC := by
    simp only [F]
    split_ifs with hb
    exacts [hA _ hb, (G.lieCSubmodule hG).zero_mem]
  have hFτ (μ x) : 𝔖.D'.spacingAt x * ‖F μ x‖ ≤ τ := by
    simp only [F]
    split_ifs with hb
    exacts [hAτ _ hb, by simpa using hτ]
  obtain ⟨hav, hdef⟩ := h rfl hmT H.two_mul_L_le hY (F := F) (t := τ) hZ.isBase hB₆
    hZ.data_eq (ht.trans (le_max_left _ _)) (max_le htc₁ (hBt.trans (min_le_left _ _))) hU₀ hUY
    hFm hFτ (hτc.trans (min_le_left _ _)) hKτ
    (hBτ.trans (min_le_left _ _))
  have hbc (i hi) (b) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
      EqOnBondsIn (S.bondCells hi b) W (expMul (S.spacing 0 : ℂ) F (U.extend 1).toConfig) :=
    hWF.mono (hcells i hi b hb (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2)
  refine ⟨fun i hi b hb hbY ↦ (Scales.isAverageDefined_congr (hbc i hi b hb hbY)).2
    (hav i hi b hb hbY), (DomainSeq.isMinimiserAtDefined_congr fun i hi b hb hbY ↦ ?_).2 hdef⟩
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  exact Scales.complexAverage_congr (hbc i hi b hb hbY)

end Defined

/-! ### The block centres -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The block centre of a site of `Y` lies in `Y`**, if `Y` contains the first domain: `Y` is a
union of blocks of the layers (Core, `def:support`). -/
theorem _root_.CoreLean.WilsonLoop.DomainSeq.bc_mem_of_Ω_one_subset {S : Scales} {e R : ℕ}
    {he : e ≤ S.mT} (D : DomainSeq S e he R) {Y : Finset (Site S.size)} (hY : D.Ω 1 ⊆ Y)
    {x : Site S.size} (hx : x ∈ Y) : bc D.toDomSeq x ∈ Y := by
  refine DomainSeq.isBlockUnion_of_Ω_one_subset hY x hx (CubeGrid.mem_sites.2 ?_)
  rw [bc, D.toDomSeq_L, ← S.centre_cubeOf_cells _ (D.toDomSeq.sc_le x)]
  exact CubeGrid.cubeOf_centre _

/-- The transformation of Core `eq:frame-base` is trivial on the entire determining set,
including the centres next to the common hole in `lem:stage-frame`. -/
theorem _root_.CoreLean.WilsonLoop.DomainSeq.centreGauge_eq_one_of_mem_detB
    {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R)
    {Γ : Type*} [Group Γ] (u : Site S.size → Γ) {x : Site S.size} (hx : x ∈ detB D.toDomSeq) :
    D.centreGauge u x = 1 := by
  rw [DomainSeq.centreGauge, (mem_detB_iff_bc_eq _ x).1 hx, inv_mul_cancel]

/-! ### The identity at real parameters -/

/-- **`W = U_{Y♭}(𝖵_W)^{g♭}` at real parameters** (Core `lem:frame-base`(ii), `eq:frame-base`; the
restriction by `prop:comparison`(i), the transformation as in `lem:minimiser-function`(iii)): there
is `c > 0`, depending on `G`, `r_G` and `L` only, with the following property.  Let a second setting
be nested, let `Z` and `Z₂` be regular centres of the two, and `V` data which on the layers in `Y'`
have values in `G` and are regular with a constant `ε ≤ a^v_1`, `B₃ε ≤ c`, `2L²B₃ε ≤ a^v_1`.  If
`W = U_{Y'}(V)^g` on `Y♭` with `g` with values in `G` there, then `W = U_{Y♭}(𝖵_W)^{g♭}` on `Y♭`,
where `g♭(x) = g(x)g(x')⁻¹`, `x'` the block centre of `x` in the second sequence, if the two
minimisers are defined. -/
theorem IsNested.exists_eqOnBondsIn_gauge_minimiserAt (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁']
      [NeZero R₂'] {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsNested 𝔖 → ∀ {a₀v a₁v B₃ : ℝ}, 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG a₀v a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG a₀v a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {Z Z₂ : MinimiserCentre G S},
      𝔖.D'.IsRegularCentre hr hG 𝔖.Y a₀v a₁v Z → 𝔖₂.D'.IsRegularCentre hr hG 𝔖₂.Y a₀v a₁v Z₂ →
      ∀ {V : ComplexData N S} {V' : Data G S} {ε : ℝ}, 0 ≤ B₃ → 0 ≤ ε → ε ≤ a₁v → B₃ * ε ≤ c →
      2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ a₁v → IsRegularData hr 𝔖.D' 𝔖.Y V' ε →
      (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        V i b.1 b.2 = V' i b.1 b.2) → 𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y a₀v Z V →
      ∀ {W : Config N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ x ∈ 𝔖₂.Y, g x ∈ G.carrier) → EqOnBondsIn 𝔖₂.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z V).gauge g) →
      𝔖₂.D'.IsMinimiserAtDefined hG 𝔖₂.Y a₀v Z₂ (S.complexAverages W) →
      EqOnBondsIn 𝔖₂.Y W ((𝔖₂.D'.minimiserAt hG 𝔖₂.Y Z₂ (S.complexAverages W)).gauge
        (𝔖₂.D'.centreGauge g⁻¹)) := by
  obtain ⟨c, hc, h⟩ := DomainSeq.MinimiserUniquenessHyp.exists_eq_gauge_averages (G := G) hr hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin a₀v a₁v B₃ H hY H₂ hY₂ Z
    Z₂ hZ hZ₂ V V' ε hB₃ hε hεa hBc hBa hV' hVV' hdef W g hg hW hdef₂
  -- the minimiser of the first setting is a gauge field
  obtain ⟨m, hm, hmin⟩ := hZ.exists_centredMinimiser_eq H hY hVV' (hV'.mono hεa) hdef
  change 𝔖.D'.minimiserAt hG 𝔖.Y Z V = _ at hm
  classical
  set u : Site S.size → G.carrier :=
    fun x ↦ if hx : x ∈ 𝔖₂.Y then ⟨(g x)⁻¹, inv_mem (hg x hx)⟩ else 1
    with hu
  have hug (x) (hx : x ∈ 𝔖₂.Y) : (u x : GLN) = (g x)⁻¹ := by simp [hu, hx]
  have hM : (m.gauge u⁻¹).gauge u = m := by
    rw [GField.gauge_gauge, mul_inv_cancel, GField.gauge_one]
  obtain ⟨F, hF, hFreg, hFmin, hav⟩ := h hS H hY H₂ hY₂ hfin.Y_subset hfin.Ω_subset
    (mul_nonneg hB₃ hε) hBc hBa (hV'.mono hεa) (M := m.gauge u⁻¹) (u := u) (by rw [hM, hmin])
    (by rw [hM, hmin]; exact H.axialMinimiser_mem_regularFields _ hε hεa hV')
  have hWM : EqOnBondsIn 𝔖₂.Y W (m.gauge u⁻¹).toConfig := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rw [hW b hb, hm]
    change g b.2 * (m b.1 b.2 : GLN) * (g (b.2 + unit _ b.1))⁻¹ =
      ((u b.2)⁻¹ * m b.1 b.2 * ((u (b.2 + unit _ b.1))⁻¹)⁻¹ : G.carrier)
    simp [hug _ h₁, hug _ h₂]
  -- the averages read the configuration on `Y♭`
  have hcells := hY₂.containsLayerBlocks H₂.two_mul_L_le
  have havW : ∀ i hi, ∀ b ∈ 𝔖₂.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖₂.Y →
      S.complexAverages (m.gauge u⁻¹).toConfig i b.1 b.2 = S.complexAverages W i b.1 b.2 := by
    intro i hi b hb hbY
    have hbY' := Scales.mem_bondsWithin.1 hbY
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
    exact Scales.complexAverage_congr (hWM.symm.mono (hcells i hi b hb hbY'.1 hbY'.2))
  rw [← hF] at hav havW
  have key := hZ₂.eqOnBondsIn_gauge_minimiserAt H₂ hY₂ hFreg hFmin hav
    ((DomainSeq.isMinimiserAtDefined_congr havW).2 hdef₂)
  rw [DomainSeq.minimiserAt_congr havW, hF] at key
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  have hbc (x) (hx : x ∈ 𝔖₂.Y) : ((𝔖₂.D'.centreGauge u x : G.carrier) : GLN) =
      𝔖₂.D'.centreGauge g⁻¹ x := by
    rw [DomainSeq.centreGauge, DomainSeq.centreGauge, Subgroup.coe_mul, Subgroup.coe_inv,
      hug _ hx, hug _ (𝔖₂.D'.bc_mem_of_Ω_one_subset hY₂.Ω_one_subset hx)]
    rfl
  rw [hWM b hb, key b hb]
  simp only [Config.gauge, hbc _ h₁, hbc _ h₂]

/-- Core `eq:frame-base` at real parameters for a finer setting. -/
theorem IsFiner.exists_eqOnBondsIn_gauge_minimiserAt (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁']
      [NeZero R₂'] {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsFiner 𝔖 → ∀ {a₀v a₁v B₃ : ℝ}, 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG a₀v a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG a₀v a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {Z Z₂ : MinimiserCentre G S},
      𝔖.D'.IsRegularCentre hr hG 𝔖.Y a₀v a₁v Z → 𝔖₂.D'.IsRegularCentre hr hG 𝔖₂.Y a₀v a₁v Z₂ →
      ∀ {V : ComplexData N S} {V' : Data G S} {ε : ℝ}, 0 ≤ B₃ → 0 ≤ ε → ε ≤ a₁v → B₃ * ε ≤ c →
      2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ a₁v → IsRegularData hr 𝔖.D' 𝔖.Y V' ε →
      (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        V i b.1 b.2 = V' i b.1 b.2) → 𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y a₀v Z V →
      ∀ {W : Config N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ x ∈ 𝔖₂.Y, g x ∈ G.carrier) → EqOnBondsIn 𝔖₂.Y W ((𝔖.D'.minimiserAt hG 𝔖.Y Z V).gauge g) →
      𝔖₂.D'.IsMinimiserAtDefined hG 𝔖₂.Y a₀v Z₂ (S.complexAverages W) →
      EqOnBondsIn 𝔖₂.Y W ((𝔖₂.D'.minimiserAt hG 𝔖₂.Y Z₂ (S.complexAverages W)).gauge
        (𝔖₂.D'.centreGauge g⁻¹)) := by
  obtain ⟨c, hc, H⟩ :=
    IsNested.exists_eqOnBondsIn_gauge_minimiserAt (G := G) hr hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin
  exact H hS hfin.isNested

/-! ### `lem:frame-base`(ii) -/

/-- **A holomorphic family of configurations of links with real points** (Core `lem:frame-base`,
`lem:collar-flow`(i)), on a set `P` of parameters with the real points `sℝ`: the data
`V` (`𝖣₁`), the configurations `W = e^{ia₀𝐒}U`, their forms `𝐒` (here `A`) and the transformations
`g` with `W = U_{Y'}(V)^g`, about a centre `Z`.  The configurations are bases with the constant `τ`,
and `‖g - 1‖ ≤ γ`.  At the real points `g` has values in `G`, and the data are data in `G`
which are regular with the constant `ε`.  A single real link is the case `P = sℝ` of a point, with
constant functions. -/
structure IsLinkFamily {S : Scales} {e e' R R' : ℕ} [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (𝔖 : LocalisedSetting he R he' R')
    (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers) (U : GField G S.size)
    (Z : MinimiserCentre G S) (τ γ ε : ℝ) (P sℝ : Set E) (V : E → ComplexData N S)
    (W : E → Config N S.size) (A : E → Form1 N S.size)
    (g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  isBaseRep : ∀ p ∈ P, IsBaseRep 𝔖 hG ν.βd τ U.toConfig (A p) (W p)
  isDefined : ∀ p ∈ P, 𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z (V p)
  eq_gauge : ∀ p ∈ P, EqOnBondsIn 𝔖.Y (W p) ((𝔖.D'.minimiserAt hG 𝔖.Y Z (V p)).gauge (g p))
  gauge_mem : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, g p x ∈ G.complexified
  norm_gauge_sub_one_le : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, ‖(g p x : Mat) - 1‖ ≤ γ
  analyticOnNhd_config : ∀ b ∈ bondsIn 𝔖.Y, AnalyticOnNhd ℂ (fun p ↦ (W p b.1 b.2 : Mat)) P
  analyticOnNhd_gauge : ∀ x ∈ 𝔖.Y, AnalyticOnNhd ℂ (fun p ↦ (g p x : Mat)) P
  real_subset : sℝ ⊆ P
  gauge_mem_carrier : ∀ p ∈ sℝ, ∀ x ∈ 𝔖.Y, g p x ∈ G.carrier
  exists_data : ∀ p ∈ sℝ, ∃ V' : Data G S, IsRegularData hr 𝔖.D' 𝔖.Y V' ε ∧
    ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → V p i b.1 b.2 = V' i b.1 b.2
  /-- The holomorphic functions on `P` are determined by their values at the real points. -/
  eq_zero : ∀ f : E → Mat, AnalyticOnNhd ℂ f P → (∀ p ∈ sℝ, f p = 0) → ∀ p ∈ P, f p = 0

/-- **A holomorphic family of configurations which at the real parameters are transforms of a
minimiser on a smaller domain** (Core `lem:frame-base`, and `prop:third-pair-base`, "The third
configuration as a minimiser of the settings" and "The base as a transform of the minimiser"), for a
setting on `Y♭` and one on a larger `Y'`: the configurations `W` and the complex gauge
transformations `g` are holomorphic on `Y♭`, and `‖g - 1‖ ≤ γ`.  At the real points `g` has values
in `G` and `W = U_{Y'}(V)^g` on `Y♭`, for the minimiser of the setting on `Y'` at data in `G` which
are regular with the constant `ε`.  Nothing is asked of `W` and `g` outside `Y♭`. -/
structure IsMinimiserFamily {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁']
    {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂')
    (𝔖 : LocalisedSetting he₁ R₁ he₁' R₁') (hr : G.IsLogRadius r) (hG : G.LieInput)
    (a₀v : ℝ) (Z : MinimiserCentre G S) (γ ε : ℝ) (P sℝ : Set E) (W : E → Config N S.size)
    (g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  gauge_mem : ∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, g p x ∈ G.complexified
  norm_gauge_sub_one_le : ∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, ‖(g p x : Mat) - 1‖ ≤ γ
  analyticOnNhd_config : ∀ b ∈ bondsIn 𝔖₂.Y, AnalyticOnNhd ℂ (fun p ↦ (W p b.1 b.2 : Mat)) P
  analyticOnNhd_gauge : ∀ x ∈ 𝔖₂.Y, AnalyticOnNhd ℂ (fun p ↦ (g p x : Mat)) P
  real_subset : sℝ ⊆ P
  gauge_mem_carrier : ∀ p ∈ sℝ, ∀ x ∈ 𝔖₂.Y, g p x ∈ G.carrier
  exists_data : ∀ p ∈ sℝ, ∃ V : Data G S, IsRegularData hr 𝔖.D' 𝔖.Y V ε ∧
    𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y a₀v Z V.toComplex ∧
    EqOnBondsIn 𝔖₂.Y (W p) ((𝔖.D'.minimiserAt hG 𝔖.Y Z V.toComplex).gauge (g p))
  /-- The holomorphic functions on `P` are determined by their values at the real points. -/
  eq_zero : ∀ f : E → Mat, AnalyticOnNhd ℂ f P → (∀ p ∈ sℝ, f p = 0) → ∀ p ∈ P, f p = 0

/-- **A link family is a family of transforms of the minimiser in every nested setting** (Core
`lem:frame-base`, the restriction to `Y♭`). -/
theorem IsLinkFamily.isMinimiserFamily_of_isNested {S : Scales}
    {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁']
    {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'}
    {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {ν : FlowNumbers} {U : GField G S.size} {Z : MinimiserCentre G S} {τ γ ε : ℝ} {P sℝ : Set E}
    {V : E → ComplexData N S} {W : E → Config N S.size} {A : E → Form1 N S.size}
    {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsLinkFamily hr hG ν U Z τ γ ε P sℝ V W A g) (hfin : 𝔖₂.IsNested 𝔖) :
    𝔖₂.IsMinimiserFamily 𝔖 hr hG ν.a₀v Z γ ε P sℝ W g where
  gauge_mem p hp x hx := h.gauge_mem p hp x (hfin.Y_subset hx)
  norm_gauge_sub_one_le p hp x hx := h.norm_gauge_sub_one_le p hp x (hfin.Y_subset hx)
  analyticOnNhd_config b hb := h.analyticOnNhd_config b (bondsIn_mono hfin.Y_subset hb)
  analyticOnNhd_gauge x hx := h.analyticOnNhd_gauge x (hfin.Y_subset hx)
  real_subset := h.real_subset
  gauge_mem_carrier p hp x hx := h.gauge_mem_carrier p hp x (hfin.Y_subset hx)
  exists_data p hp := by
    obtain ⟨V', hV', hVV'⟩ := h.exists_data p hp
    refine ⟨V', hV', (DomainSeq.isMinimiserAtDefined_congr hVV').1
      (h.isDefined p (h.real_subset hp)), ?_⟩
    rw [← DomainSeq.minimiserAt_congr hVV']
    exact (h.eq_gauge p (h.real_subset hp)).mono hfin.Y_subset
  eq_zero := h.eq_zero

/-- Restriction in Core `lem:frame-base` (ii) to a finer setting. -/
theorem IsLinkFamily.isMinimiserFamily {S : Scales} {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁']
    {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'}
    {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {ν : FlowNumbers} {U : GField G S.size} {Z : MinimiserCentre G S} {τ γ ε : ℝ} {P sℝ : Set E}
    {V : E → ComplexData N S} {W : E → Config N S.size} {A : E → Form1 N S.size}
    {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsLinkFamily hr hG ν U Z τ γ ε P sℝ V W A g) (hfin : 𝔖₂.IsFiner 𝔖) :
    𝔖₂.IsMinimiserFamily 𝔖 hr hG ν.a₀v Z γ ε P sℝ W g :=
  h.isMinimiserFamily_of_isNested hfin.isNested

/-- **The first statements of `lem:frame-base`(ii) and (iii) for a family of transforms of a
minimiser on a smaller domain** (Core `lem:frame-base`, and `prop:third-pair-base`, "The third
configuration as a minimiser of the settings"): the statement of `exists_isFlowBase` for a family
which is related to the minimiser of the coarser setting on `Y♭` and at the real parameters only
(`IsMinimiserFamily`), and whose members are bases of the nested setting, over a reference field
of that setting, with constants `τ(p)` which may depend on the parameter. -/
theorem IsNested.exists_isFlowBase_of_isMinimiserFamily (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsNested 𝔖 → ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ → 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {U : GField G S.size} {t₂ : ℝ},
      IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U) → 0 ≤ t₂ → t₂ ≤ c →
      B₃ * (2 * ((L : ℝ) ^ 2 * t₂)) ≤ c → 2 * ((L : ℝ) ^ 2 * t₂) ≤ ν.a₁v →
      (∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖₂.X U).extend 1) m x = 1) →
      ∀ {Z Z₂ : MinimiserCentre G S}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z →
      𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂ → 0 ≤ Z₂.bound →
      Z₂.bound * Z₂.radius ≤ c → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {P sℝ : Set E} {W : E → Config N S.size} {A : E → Form1 N S.size}
      {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {τ : E → ℝ} {γ ε τ₂ : ℝ},
      𝔖₂.IsMinimiserFamily 𝔖 hr hG ν.a₀v Z γ ε P sℝ W g →
      (∀ p ∈ P, IsBaseRep 𝔖₂ hG ν.βd (τ p) U.toConfig (A p) (W p)) → γ ≤ 1 / 32 →
      0 ≤ ε → ε ≤ ν.a₁v → B₃ * ε ≤ c → 2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ₂ → τ₂ ≤ c →
      K * τ₂ ≤ ν.radius →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, 𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ (τ p)
          ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩ ∧
        ∀ x ∈ 𝔖₂.Y, (∀ m ≤ c, (∀ z ∈ 𝔖₂.Y, bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
            𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) →
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m) ∧
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₂) ∧
      (∀ x ∈ 𝔖₂.Y, AnalyticOnNhd ℂ
        (fun p ↦ ((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) P) ∧
      ∀ p, (∀ x ∈ 𝔖₂.Y, g p x ∈ G.carrier) →
        ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g p)⁻¹ x ∈ G.carrier := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h₁⟩ := exists_isMinimiserAtDefined_of_isBaseRep (G := G) hr hG L
  obtain ⟨c₂, hc₂, h₂⟩ := IsNested.exists_eqOnBondsIn_gauge_minimiserAt (G := G) hr hG L
  obtain ⟨c₃, K₃, hc₃, hK₃, h₃⟩ := exists_norm_gauge_sub_one_le_of_block (G := G) hr hG L
  refine ⟨min c₁ (min c₂ c₃), max K₁ K₃, by positivity, hK₁.trans (le_max_left _ _), ?_⟩
  intro S hS hmT e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin ν B₃ hB₃ ha₀ ha₀c
    H hY H₂ hY₂ U t₂ hU ht ht₂ hBt hta hax Z Z₂ hZ hZ₂ hB₆ hBρ E _ _ P sℝ W A g τ γ ε τ₂ hF hrep hγ
    hε hεa hBε hBεa hτ₂ hτ₂c hKτ hA
  simp only [le_min_iff] at ha₀c ht₂ hBt hBρ hBε hτ₂c
  have hΩ := hY₂.Ω_one_subset
  have hbc {x : Site S.size} (hx : x ∈ 𝔖₂.Y) : bc 𝔖₂.D'.toDomSeq x ∈ 𝔖₂.Y :=
    𝔖₂.D'.bc_mem_of_Ω_one_subset hΩ hx
  have hUU := eqOnBondsIn_toConfig_extend_restrict 𝔖₂.X U 1
  have hKτ₁ : K₁ * τ₂ ≤ Z₂.radius := (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ₂).trans
    (hKτ.trans hZ₂.radius_le)
  -- (i): the configurations are bases of the second setting
  have hbase (p) (hp : p ∈ P) :
      IsBaseRep 𝔖₂ hG ν.βd (τ p) ((restrict 𝔖₂.X U).extend 1).toConfig (A p) (W p) :=
    (hrep p hp).congr hUU.symm (.refl _ _)
  have hsize (p) (hp : p ∈ P) (x) (hx : x ∈ 𝔖₂.Y) :
      𝔖₂.D'.spacingAt x * ‖fun μ ↦ A p μ x‖ ≤ τ₂ := by
    refine le_trans ?_ (hA p hp x hx)
    refine (mul_le_mul_of_nonneg_right (𝔖₂.spacingAt_le x) (norm_nonneg _)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  -- the minimiser of the second setting is defined
  have hdef (p) (hp : p ∈ P) := h₁ hS hmT H₂ hY₂ hU ht ht₂.1 hBt.1 hta hZ₂ hB₆
    (A := A p) (W := W p) (τ := τ₂) ((hbase p hp).eq.mono 𝔖₂.Y_subset_X)
    (fun b hb ↦ (hbase p hp).form_mem b (bondsIn_mono 𝔖₂.Y_subset_X hb))
    (fun b hb ↦ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ A p μ b.2) b.1)
      (𝔖₂.D'.spacingAt_pos _).le).trans (hsize p hp b.2 (mem_bondsIn.1 hb).1)) hτ₂ hτ₂c.1 hKτ₁
    ((mul_le_mul_of_nonneg_left hKτ₁ hB₆).trans hBρ.1)
  have hcells := hY₂.containsLayerBlocks H₂.two_mul_L_le
  have hWan (b) (hb : b ∈ bondsIn 𝔖₂.Y) := hF.analyticOnNhd_config b hb
  -- the transformation is holomorphic
  have hgan (x) (hx : x ∈ 𝔖₂.Y) :
      AnalyticOnNhd ℂ (fun p ↦ ((𝔖₂.D'.centreGauge (g p)⁻¹ x : GLN) : Mat)) P := fun p hp ↦ by
    simp only [DomainSeq.centreGauge, Pi.inv_apply, inv_inv, Units.val_mul]
    exact (hF.analyticOnNhd_gauge x hx p hp).fun_mul
      (hF.analyticOnNhd_gauge _ (hbc hx) p hp).val_units_inv
  -- the identity at the real points, and its continuation
  have hreal (p) (hp : p ∈ sℝ) : EqOnBondsIn 𝔖₂.Y (W p)
      ((𝔖₂.D'.minimiserAt hG 𝔖₂.Y Z₂ (S.complexAverages (W p))).gauge
        (𝔖₂.D'.centreGauge (g p)⁻¹)) := by
    obtain ⟨V, hV, hVdef, hWV⟩ := hF.exists_data p hp
    exact h₂ hS hfin H hY H₂ hY₂ hZ hZ₂.toIsRegularCentre hB₃ hε hεa hBε.2.1 hBεa hV
      (fun _ _ _ _ _ ↦ rfl) hVdef (hF.gauge_mem_carrier p hp) hWV (hdef p (hF.real_subset hp)).2
  have heq (p) (hp : p ∈ P) := DomainSeq.eqOnBondsIn_gauge_minimiserAt_of_analyticOnNhd
    hF.eq_zero hΩ hWan (fun i hi b hb hbY d hd ↦ hWan d (bondsIn_mono
      (hcells i hi b hb (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2) hd))
    hgan (fun p hp ↦ (hdef p hp).1) (fun p hp ↦ (hdef p hp).2) hreal hp
  -- the hypothesis of `lem:collar-flow` in the second setting
  have hflow (p) (hp : p ∈ P) : 𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ (τ p)
      ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩ := by
    refine ⟨hbase p hp, (hdef p hp).2, heq p hp, fun x hx ↦ ?_, fun x _ ↦ by simp,
      fun x hx X ↦ ?_⟩
    · simp only [DomainSeq.centreGauge, Pi.inv_apply, inv_inv]
      exact mul_mem (hF.gauge_mem p hp x hx) (inv_mem (hF.gauge_mem p hp _ (hbc hx)))
    · have hinv (y) (hy : y ∈ 𝔖₂.Y) : ‖(((g p)⁻¹ y : GLN) : Mat) - 1‖ ≤ 1 / 16 :=
        ((g p y).norm_inv_sub_one_le_two_mul (hF.norm_gauge_sub_one_le p hp y hy)
          (by linarith)).trans (by linarith)
      simpa using norm_Ad_mul_le_two ((𝔖₂.D'.norm_centreGauge_sub_one_le (hinv x hx)
        (hinv _ (hbc hx)) (by norm_num)).trans (by norm_num)) (one_mem G.carrier) X
  refine ⟨fun p hp ↦ ⟨hflow p hp, fun x hx ↦ ?_⟩, hgan, fun p hp x hx ↦ ?_⟩
  · have key (m : ℝ) (hm : m ≤ c₃) (hAm : ∀ z ∈ 𝔖₂.Y,
        bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
          𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) :
        ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : GLN) : Mat) - 1‖ ≤ max K₁ K₃ * m := by
      have hm₀ : 0 ≤ m := (mul_nonneg (𝔖₂.D'.spacingAt_pos x).le (norm_nonneg _)).trans
        (hAm x hx rfl)
      exact (h₃ hS 𝔖₂ ν B₃ H₂ hY₂ ha₀ ha₀c.2.2 _ Z₂ t₂ (τ p) _ hU ht ht₂.2.2 hax hZ₂ hB₆ hBρ.2.2
        (hflow p hp) x hx m hm hAm).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₀)
    exact ⟨fun m hm ↦ key m (hm.trans ((min_le_right _ _).trans (min_le_right _ _))),
      key τ₂ hτ₂c.2.2 fun z hz _ ↦ hsize p hp z hz⟩
  · simp only [DomainSeq.centreGauge, Pi.inv_apply, inv_inv]
    exact mul_mem (hp x hx) (inv_mem (hp _ (hbc hx)))

/-- Core `lem:frame-base` (ii) for transforms of minimisers in a finer setting. -/
theorem IsFiner.exists_isFlowBase_of_isMinimiserFamily (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsFiner 𝔖 → ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ → 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {U : GField G S.size} {t₂ : ℝ},
      IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U) → 0 ≤ t₂ → t₂ ≤ c →
      B₃ * (2 * ((L : ℝ) ^ 2 * t₂)) ≤ c → 2 * ((L : ℝ) ^ 2 * t₂) ≤ ν.a₁v →
      (∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖₂.X U).extend 1) m x = 1) →
      ∀ {Z Z₂ : MinimiserCentre G S}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z →
      𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂ → 0 ≤ Z₂.bound →
      Z₂.bound * Z₂.radius ≤ c → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {P sℝ : Set E} {W : E → Config N S.size} {A : E → Form1 N S.size}
      {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {τ : E → ℝ} {γ ε τ₂ : ℝ},
      𝔖₂.IsMinimiserFamily 𝔖 hr hG ν.a₀v Z γ ε P sℝ W g →
      (∀ p ∈ P, IsBaseRep 𝔖₂ hG ν.βd (τ p) U.toConfig (A p) (W p)) → γ ≤ 1 / 32 →
      0 ≤ ε → ε ≤ ν.a₁v → B₃ * ε ≤ c → 2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ₂ → τ₂ ≤ c →
      K * τ₂ ≤ ν.radius →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, 𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ (τ p)
          ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩ ∧
        ∀ x ∈ 𝔖₂.Y, (∀ m ≤ c, (∀ z ∈ 𝔖₂.Y, bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
            𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) →
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m) ∧
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₂) ∧
      (∀ x ∈ 𝔖₂.Y, AnalyticOnNhd ℂ
        (fun p ↦ ((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) P) ∧
      ∀ p, (∀ x ∈ 𝔖₂.Y, g p x ∈ G.carrier) →
        ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g p)⁻¹ x ∈ G.carrier := by
  obtain ⟨c, K, hc, hK, H⟩ :=
    IsNested.exists_isFlowBase_of_isMinimiserFamily.{_} (G := G) hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin
  exact H hS hmT hfin.isNested

/-- **`lem:frame-base`(ii), and the first statement of (iii)** (Core), for a holomorphic family of
configurations of links with real points (`IsLinkFamily`): there are `c > 0` and `K ≥ 1`, depending
on `G`, `r_G` and `L` only, with the following property.  Let a second setting be nested, and `U`
a reference field of it with a small constant `t♭`, in the axial gauge of its given sequence, with
the centre `Z₂`.  If the forms satisfy the first condition of `eq:base` of the second setting with a
small constant `τ♭`, then `U_{Y♭}(𝖵_W)` is defined and `W = U_{Y♭}(𝖵_W)^{g♭}` on `Y♭` with
`g♭(x) = g(x)g(x')⁻¹`, so that `W` satisfies the hypothesis of `lem:collar-flow` in the second
setting.  On every block of the second localised sequence on which `b♭‖𝐒‖ ≤ m`, `‖g♭ - 1‖ ≤ K m`;
and `‖g♭ - 1‖ ≤ K τ♭` on `Y♭`.  The transformation `g♭` is holomorphic in the parameters, and it has
values in `G` where `g` has. -/
theorem IsNested.exists_isFlowBase (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsNested 𝔖 → ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ → 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      0 ≤ 1 + (1 + ν.βd) / 2 → 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {U : GField G S.size} {t₂ : ℝ},
      IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U) → 0 ≤ t₂ → t₂ ≤ c →
      B₃ * (2 * ((L : ℝ) ^ 2 * t₂)) ≤ c → 2 * ((L : ℝ) ^ 2 * t₂) ≤ ν.a₁v →
      (∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖₂.X U).extend 1) m x = 1) →
      ∀ {Z Z₂ : MinimiserCentre G S}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z →
      𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂ → 0 ≤ Z₂.bound →
      Z₂.bound * Z₂.radius ≤ c → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {P sℝ : Set E} {V : E → ComplexData N S} {W : E → Config N S.size}
      {A : E → Form1 N S.size} {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {τ γ ε τ₂ : ℝ}, 𝔖.IsLinkFamily hr hG ν U Z τ γ ε P sℝ V W A g → γ ≤ 1 / 32 → 0 ≤ ε →
      ε ≤ ν.a₁v → B₃ * ε ≤ c → 2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ₂ → τ₂ ≤ c →
      K * τ₂ ≤ ν.radius →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, 𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ τ
          ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩ ∧
        ∀ x ∈ 𝔖₂.Y, (∀ m ≤ c, (∀ z ∈ 𝔖₂.Y, bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
            𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) →
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m) ∧
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₂) ∧
      (∀ x ∈ 𝔖₂.Y, AnalyticOnNhd ℂ
        (fun p ↦ ((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) P) ∧
      ∀ p, (∀ x ∈ 𝔖₂.Y, g p x ∈ G.carrier) →
        ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g p)⁻¹ x ∈ G.carrier := by
  obtain ⟨c, K, hc, hK, h⟩ := IsNested.exists_isFlowBase_of_isMinimiserFamily.{_} (G := G) hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin ν B₃ hB₃ ha₀ ha₀c hβ
    H hY H₂ hY₂ U t₂ hU ht ht₂ hBt hta hax Z Z₂ hZ hZ₂ hB₆ hBρ E _ _ P sℝ V W A g τ γ ε τ₂ hF
  exact h hS hmT hfin hB₃ ha₀ ha₀c H hY H₂ hY₂ hU ht ht₂ hBt hta hax hZ hZ₂ hB₆ hBρ
    (hF.isMinimiserFamily_of_isNested hfin) fun p hp ↦ (hF.isBaseRep p hp).of_isNested hfin hβ

/-- Core `lem:frame-base` (ii) and the gauge bound of (iii) for a finer setting. -/
theorem IsFiner.exists_isFlowBase (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' : ℕ} [NeZero R₁'] [NeZero R₂'] {he₁ : e₁ ≤ S.mT}
      {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
      {𝔖₂ : LocalisedSetting he₂ R₂ he₂' R₂'} {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'},
      𝔖₂.IsFiner 𝔖 → ∀ {ν : FlowNumbers} {B₃ : ℝ}, 0 ≤ B₃ → 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      0 ≤ 1 + (1 + ν.βd) / 2 → 𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖.D'.HasCollar 𝔖.Y → 𝔖₂.D'.MinimiserUniquenessHyp hr 𝔖₂.Y hG ν.a₀v ν.a₁v B₃ →
      𝔖₂.D'.HasCollar 𝔖₂.Y → ∀ {U : GField G S.size} {t₂ : ℝ},
      IsReferenceField 𝔖₂ hG t₂ (restrict 𝔖₂.X U) → 0 ≤ t₂ → t₂ ≤ c →
      B₃ * (2 * ((L : ℝ) ^ 2 * t₂)) ≤ c → 2 * ((L : ℝ) ^ 2 * t₂) ≤ ν.a₁v →
      (∀ x ∈ 𝔖₂.X, ∀ m < 𝔖₂.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔖₂.X U).extend 1) m x = 1) →
      ∀ {Z Z₂ : MinimiserCentre G S}, 𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z →
      𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z₂ → 0 ≤ Z₂.bound →
      Z₂.bound * Z₂.radius ≤ c → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {P sℝ : Set E} {V : E → ComplexData N S} {W : E → Config N S.size}
      {A : E → Form1 N S.size} {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {τ γ ε τ₂ : ℝ}, 𝔖.IsLinkFamily hr hG ν U Z τ γ ε P sℝ V W A g → γ ≤ 1 / 32 → 0 ≤ ε →
      ε ≤ ν.a₁v → B₃ * ε ≤ c → 2 * ((L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ τ₂ → τ₂ ≤ c →
      K * τ₂ ≤ ν.radius →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, 𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ τ
          ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩ ∧
        ∀ x ∈ 𝔖₂.Y, (∀ m ≤ c, (∀ z ∈ 𝔖₂.Y, bc 𝔖₂.D'.toDomSeq z = bc 𝔖₂.D'.toDomSeq x →
            𝔖₂.D'.spacingAt z * ‖fun μ ↦ A p μ z‖ ≤ m) →
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * m) ∧
          ‖((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₂) ∧
      (∀ x ∈ 𝔖₂.Y, AnalyticOnNhd ℂ
        (fun p ↦ ((𝔖₂.D'.centreGauge (g p)⁻¹ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ)) P) ∧
      ∀ p, (∀ x ∈ 𝔖₂.Y, g p x ∈ G.carrier) →
        ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g p)⁻¹ x ∈ G.carrier := by
  obtain ⟨c, K, hc, hK, H⟩ :=
    IsNested.exists_isFlowBase.{_} (G := G) hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e₁ e₁' e₂ e₂' R₁ R₁' R₂ R₂' _ _ he₁ he₁' he₂ he₂' 𝔖₂ 𝔖 hfin
  exact H hS hmT hfin.isNested

end LocalisedSetting

end CoreLean.WilsonLoop

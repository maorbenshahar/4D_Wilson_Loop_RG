module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.FrameBaseGauge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.RealPointsStarConvex
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# The configurations of `lem:collar-flow` form a link family

Core `lem:frame-base` is a statement on the configuration `W = e^{ia₀𝔶}W₀` of `lem:collar-flow`(i).
Its Lean form (`LocalisedSetting.IsFiner.exists_isFlowBase`) is proved for a holomorphic family of
such configurations with real points (`LocalisedSetting.IsLinkFamily`).  This file constructs that
family from the data `(W₀, 𝐒₀, g₀, 𝒜, E)` of `lem:collar-flow`, given as holomorphic functions of
parameters, with real points at which they are real.

## Main definitions

* `HasRealPoints`: an open set of parameters on which the holomorphic functions are determined by
  their values at the real points.
* `LocalisedSetting.IsFlowFamily`: a holomorphic family of data of `lem:collar-flow` with real
  points.

## Main statements

* `eq_zero_of_starConvex_lieC`, `hasRealPoints_of_starConvex_lieC`, `hasRealPoints_ball_lieC`: an
  open set of functions with values in `𝔤^c`, star-shaped about a real point, has the points with
  values in `𝔤` as its real points.
* `LocalisedSetting.IsCollarFlow.exists_isRegularData`: the data `𝖣₁` of a real link are regular
  data in `G`.
* **`LocalisedSetting.IsCollarFlowMap.exists_isLinkFamily`**: the configurations `e^{ia₀𝔶}W₀` form a
  link family.

## Implementation notes

* **The parameters.**  The set `P` is open, since the holomorphy of `𝔶` and `g` is that of
  `IsCollarFlowMap`, near a parameter.  So for rows or forms with values in `𝔤^c` the space of the
  parameters is that of the functions with values in the subspace `𝔤^c`, not in the matrices.  A
  single real link is the case of a point (`IsOpen.hasRealPoints_self`).
* **The data at the real points.**  The Core bounds `log(𝖣₁𝖵_U⁻¹)`.  Here the minimiser `ĉ` at `𝖣₁`
  is the transform of `W`, a gauge field with small plaquettes, and the data are its averages, so
  that they are regular with a multiple of `t + τ₀ + s`.

## References

* Core `lem:frame-base`, `lem:collar-flow`(i), `lem:real-points`, `cor:moved-plaquette`,
  `prop:regular-averages`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SupportField SmallFieldBlocks RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Real points -/

/-- **An open set of parameters with real points** (Core `lem:real-points`(i)): the holomorphic
functions on `P` with values in the matrices are determined by their values at the points of
`sℝ`. -/
structure HasRealPoints (N : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P sℝ : Set E) : Prop where
  isOpen : IsOpen P
  real_subset : sℝ ⊆ P
  eq_zero : ∀ f : E → Matrix (Fin N) (Fin N) ℂ, AnalyticOnNhd ℂ f P → (∀ p ∈ sℝ, f p = 0) →
    ∀ p ∈ P, f p = 0

/-- An open set all of whose points are real, for instance a point: the case of real data. -/
theorem _root_.IsOpen.hasRealPoints_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Set E} (hP : IsOpen P) : HasRealPoints N P P :=
  ⟨hP, subset_rfl, fun _ _ h ↦ h⟩

/-- **The holomorphic functions on an open star-shaped set of functions with values in `𝔤^c` are
determined by their values at the real points** (Core `lem:real-points`(i)): for an open set `P` of
functions `ι → 𝔤^c`, star-shaped about a point `p₀` with values in `𝔤`, a holomorphic function on
`P` which vanishes at the points of `P` with values in `𝔤` vanishes.  An open ball or polydisc about
`0`, and an open convex set with a real point, are such sets. -/
theorem eq_zero_of_starConvex_lieC (hG : G.LieInput) {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {P : Set (ι → G.lieCSubmodule hG)}
    (hPo : IsOpen P) {p₀ : ι → G.lieCSubmodule hG} (hP : StarConvex ℝ p₀ P)
    (hp₀ : ∀ i, (p₀ i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) {f : (ι → G.lieCSubmodule hG) → F}
    (hf : AnalyticOnNhd ℂ f P)
    (h0 : ∀ p ∈ P, (∀ i, (p i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → f p = 0) :
    ∀ p ∈ P, f p = 0 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have hpP : p₀ ∈ P := by simpa using hP hq zero_le_one le_rfl (add_zero (1 : ℝ))
  refine (RealForm.pi fun _ : ι ↦ LieSpace.realForm hG).eq_zero_of_starConvex
    (T := {p ∈ P | ∀ i, (p i : Mat) ∈ G.lie}) hf hP ?_ fun p hp ↦ h0 p hp.1 hp.2
  filter_upwards [hPo.mem_nhds hpP] with p hp a ha
  refine ⟨hp, fun i ↦ ?_⟩
  rw [ha, Pi.add_apply, Submodule.coe_add, RealForm.pi_incl_apply, LieSpace.coe_realForm_incl_apply]
  exact hG.add_mem _ (hp₀ i) _ (LieSpace.val_mem _)

/-- **An open star-shaped set of functions with values in `𝔤^c` has its real points** (Core
`lem:real-points`(i)), the points with values in `𝔤`, if it is star-shaped about one of them. -/
theorem hasRealPoints_of_starConvex_lieC (hG : G.LieInput) {ι : Type*} [Fintype ι]
    {P : Set (ι → G.lieCSubmodule hG)} (hPo : IsOpen P) {p₀ : ι → G.lieCSubmodule hG}
    (hP : StarConvex ℝ p₀ P) (hp₀ : ∀ i, (p₀ i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) :
    HasRealPoints N P {p ∈ P | ∀ i, (p i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie} :=
  ⟨hPo, Set.sep_subset _ _, fun _ hf h0 ↦
    eq_zero_of_starConvex_lieC hG hPo hP hp₀ hf fun p hp hr ↦ h0 p ⟨hp, hr⟩⟩

/-- **The open ball about `0`** in the functions with values in `𝔤^c`, with the sup norm, has its
real points. -/
theorem hasRealPoints_ball_lieC (hG : G.LieInput) (ι : Type*) [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ) :
    HasRealPoints N (Metric.ball (0 : ι → G.lieCSubmodule hG) ρ)
      {p ∈ Metric.ball 0 ρ | ∀ i, (p i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie} :=
  hasRealPoints_of_starConvex_lieC hG Metric.isOpen_ball
    ((convex_ball 0 ρ).starConvex (Metric.mem_ball_self hρ)) fun _ ↦ G.zero_mem_lie

namespace LocalisedSetting

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

section Flow

variable {S : Scales} {e e' R R' : ℕ} [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (ν : FlowNumbers)

/-- **A holomorphic family of data of `lem:collar-flow` with real points** (Core
`lem:collar-flow`(i), `lem:frame-base`), on an open set `P` of parameters with the real points `sℝ`:
the data `I(p) = (W₀, 𝐒₀, g₀, 𝒜, E)` satisfy the hypotheses of `lem:collar-flow` with the number `ϑ`
(`ϑ_col`) and the constant `τ₀` of the base, `‖g₀ - 1‖ ≤ γ₀` and `n_𝒜 + e_E ≤ s`, and they are
holomorphic in `p`.  At the real points `W₀` and `g₀` have values in `G`, and `𝒜` and `E` in `𝔤`.
The first condition on the base is asked at the sites of `Y'^+` (MathePhysics#84). -/
structure IsFlowFamily (ϑ : ℝ) (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (τ₀ γ₀ s : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P sℝ : Set E) (I : E → FlowArgument N S) :
    Prop extends HasRealPoints N P sℝ where
  isFlowArgument : ∀ p ∈ P, 𝔖.IsFlowArgument hG ν ϑ U Z τ₀ (I p)
  unitNorm_form_le : ∀ p ∈ P, ∀ x ∈ 𝔖.plusSites,
    unitNorm (U.extend 1).toConfig (I p).form (𝔖.D.spacingAt x) x ≤ τ₀
  norm_gauge_sub_one_le : ∀ p ∈ P, ∀ x ∈ 𝔖.Y, ‖((I p).gauge x : Mat) - 1‖ ≤ γ₀
  source_le : ∀ p ∈ P, ∀ x ∈ 𝔖.Y,
    𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (I p).move x +
      𝔖.dataNorm ν.rate (I p).exponent x ≤ s
  isHolomorphicAt : ∀ p ∈ P, 𝔖.IsHolomorphicAt I p
  config_mem : ∀ p ∈ sℝ, ∀ b ∈ bondsIn 𝔖.X, (I p).config b.1 b.2 ∈ G.carrier
  gauge_mem : ∀ p ∈ sℝ, ∀ x ∈ 𝔖.Y, (I p).gauge x ∈ G.carrier
  move_mem : ∀ p ∈ sℝ, ∀ b ∈ bondsIn 𝔖.X, (I p).move b.1 b.2 ∈ G.lie
  exponent_mem : ∀ p ∈ sℝ, ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    (I p).exponent i b.1 b.2 ∈ G.lie

variable {𝔖 hG ν}

omit [CompactSpace G.carrier] in
/-- **The transformation `g = θg₀` of `lem:collar-flow` is close to `1`** (Core, the proof of
`lem:frame-base`(ii), "The transformation"): if `‖g₀ - 1‖ ≤ γ₀ ≤ 1` and `n_𝒜 + e_E ≤ s`, then
`‖g - 1‖ ≤ 2|c_g|s + γ₀`. -/
theorem IsCollarFlow.norm_gauge_sub_one_le_add {Cfl cg t τ₀ s γ₀ : ℝ} {Cβ : ℝ → ℝ}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {I : FlowArgument N S} {y : Form1 N S.size}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g) (hs₀ : 0 ≤ s) (hγ : γ₀ ≤ 1)
    (hs : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x ≤ s)
    (hg₀ : ∀ x ∈ 𝔖.Y, ‖(I.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ γ₀) {x : Site S.size}
    (hx : x ∈ 𝔖.Y) : ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (|cg| * s) + γ₀ := by
  set θ : GLN := g x * (I.gauge x)⁻¹ with hθ
  have hq : 𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) / 𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x) ≤ 1 :=
    (div_le_one (𝔖.D.spacingAt_pos _)).2 (𝔖.spacingAt_le _)
  have hq₀ : 0 ≤ 𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) / 𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x) :=
    div_nonneg (𝔖.D'.spacingAt_pos _).le (𝔖.D.spacingAt_pos _).le
  have hθ₁ : ‖(θ : Mat) - 1‖ ≤ |cg| * s := by
    refine (h.norm_gauge_sub_one_le x hx s fun z hz _ ↦ hs z hz).trans
      (mul_le_mul_of_nonneg_right ?_ hs₀)
    exact (mul_le_mul_of_nonneg_right (le_abs_self cg) hq₀).trans
      (mul_le_of_le_one_right (abs_nonneg cg) hq)
  have hn := norm_le_one_add_of_norm_sub_one_le norm_one_mat_le (hg₀ x hx)
  have e : (g x : Mat) - 1 = ((θ : Mat) - 1) * (I.gauge x : Mat) + ((I.gauge x : Mat) - 1) := by
    rw [sub_mul, ← Units.val_mul, hθ, inv_mul_cancel_right]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    ((mul_le_mul hθ₁ hn (norm_nonneg _) (by positivity)).trans ?_)) (hg₀ x hx))
  nlinarith [mul_nonneg (abs_nonneg cg) hs₀]

/-- **The data of a real link are regular data in `G`** (Core, the proof of `lem:frame-base`(ii),
"The data of the link"; `cor:moved-plaquette`, `prop:regular-averages`(ii)): there is `c > 0`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `Z` be a base of the
background field with `a^v_0 ≤ c` and a small polydisc, `U` a reference field with the constant `t`,
and `𝔶`, `g` as in `lem:collar-flow` for a base `W₀` with values in `G`, with `𝔶` in `𝔤` and `g` in
`G`.  If `n_𝒜 + e_E ≤ s` and `α = t + 20(τ₀ + C_fl s)` is small, then on the bonds of the layers in
`Y'` the data `𝖣₁` are data in `G` which are regular with the constant `2L²α`. -/
theorem IsCollarFlow.exists_isRegularData (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' R R' : ℕ} [NeZero R']
      {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {ν : FlowNumbers}, 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      ∀ {U : SupportField G 𝔖.X} {t : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t →
      ∀ {Z : MinimiserCentre G S}, 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ {Cfl cg τ₀ s : ℝ} {Cβ : ℝ → ℝ} {I : FlowArgument N S} {y : Form1 N S.size}
      {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, 0 ≤ Cfl → 0 ≤ τ₀ → 0 ≤ s →
      IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config →
      𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g →
      (∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x ≤ s) →
      (∀ b ∈ bondsIn 𝔖.X, I.config b.1 b.2 ∈ G.carrier) → (∀ x ∈ 𝔖.Y, g x ∈ G.carrier) →
      (∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lie) → t + 20 * (τ₀ + Cfl * s) ≤ c →
      ∃ V : Data G S, IsRegularData hr 𝔖.D' 𝔖.Y V
          (2 * ((L : ℝ) ^ 2 * (t + 20 * (τ₀ + Cfl * s)))) ∧
        ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
          I.data i b.1 b.2 = V i b.1 b.2 := by
  obtain ⟨c₁, hc₁, h₁⟩ := DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L
  obtain ⟨c₂, hc₂, h₂⟩ :=
    DomainSeq.HasSmallPlaquettesOn.exists_complexAverages_eq_averages (G := G) hr L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hc₃ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hL2 : 0 < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hL) 2
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min c₁ (min (c₂ / (L : ℝ) ^ 2) (min (regAvgSmallConst G r L / (L : ℝ) ^ 2)
    (min (1 / 1024) (1 / 512 / √(N : ℝ))))), by positivity, ?_⟩
  intro S hS hmT e e' R R' _ he he' 𝔖 hRM hY ν ha₀ ha₀c U t hU ht Z hB₆ hρ hBρ Cfl cg τ₀ s Cβ I y g
    hCfl hτ₀ hs₀ hB h hs hW hg hy hα
  subst hS
  simp only [le_min_iff] at ha₀c hρ hBρ hα
  obtain ⟨-, hα₂, hα₃, hα₄, hα₅⟩ := hα
  rw [le_div_iff₀ hL2] at hα₂ hα₃
  rw [le_div_iff₀ hN] at hα₅
  have hCs : 0 ≤ Cfl * s := mul_nonneg hCfl hs₀
  have hα₀ : 0 ≤ t + 20 * (τ₀ + Cfl * s) := by positivity
  have hcells := hY.containsLayerBlocks hRM
  -- the minimiser at the data is a gauge field with small plaquettes
  obtain ⟨F, hF, hFp⟩ := hB.exists_gField_of_eq_gauge hU (m := Cfl * s) (k := g⁻¹)
    (fun x hx ↦ (h.isFormBoundAt x hx).1.trans (mul_le_mul_of_nonneg_left (hs x hx) hCfl)) ht
    (by nlinarith) (by linarith) hW hy (fun x hx ↦ inv_mem (hg x hx))
    (c := 𝔖.D'.minimiserAt hG 𝔖.Y Z I.data) fun b hb ↦ by
      have := h.eq_expMul b hb
      simp only [Config.gauge, Pi.inv_apply, ← this]
      group
  have hsmall : 𝔖.D'.HasSmallPlaquettesOn 𝔖.Y F (t + 20 * (τ₀ + Cfl * s)) :=
    ((DomainSeq.hasSmallPlaquettesOn_iff_plaqDevLE hα₀).2 hFp).mono 𝔖.Ω_subset subset_rfl
  refine ⟨Data.averages hr F, hsmall.isRegularData_averages hr hRM (fun _ ↦ subset_rfl) subset_rfl
    hY hα₀ (by linarith), fun i hi b hb hbY ↦ ?_⟩
  have hbc := hcells i hi b hb (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2
  rw [← h₂ rfl hRM hα₀ hα₂ hsmall i hi b hb hbc, ← h₁ rfl hmT 𝔖.D' hRM 𝔖.Y hY ν.a₀v Z ha₀ ha₀c.1
    hB₆ hρ.1 hBρ.1 I.data h.isDefined i hi b hb hbc, Scales.complexAverages_of_le _ hi,
    Scales.complexAverages_of_le _ hi]
  exact Scales.complexAverage_congr (hF.mono hbc)

/-- **The configurations of `lem:collar-flow` form a link family** (Core `lem:frame-base`, the
hypotheses on `W`; `lem:collar-flow`(i)): there is `c > 0`, depending on `G`, `r_G` and `L` only,
with the following property.  Let `Z` be a centre with `a^v_0 ≤ c` and a small polydisc, `U` a
reference field with the constant `t`, and `𝔶`, `g` the maps of `lem:collar-flow`.  For a
holomorphic family `I(p)` of data with real points (`IsFlowFamily`), with `n_𝒜 + e_E ≤ s` and
`t + 20(τ₀ + C_fl s) ≤ c`, there are forms `𝐒(p)` such that the configurations
`e^{ia₀𝔶}W₀ = e^{ia₀𝐒}U`, with the data `𝖣₁` and the transformations `g`, are a link family: with
the constant `max {(1 + C_fl s)τ₀ + C_fl s, C_fl (t + τ₀ + s)}` of the bases,
`‖g - 1‖ ≤ 2|c_g|s + γ₀`, and the constant `2L²(t + 20(τ₀ + C_fl s))` of the real data. -/
theorem IsCollarFlowMap.exists_isLinkFamily (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' R R' : ℕ} [NeZero R']
      {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {ν : FlowNumbers}, 0 ≤ ν.a₀v → ν.a₀v ≤ c →
      ∀ {U : GField G S.size} {t : ℝ}, IsReferenceField 𝔖 hG t (restrict 𝔖.X U) → 0 ≤ t →
      ∀ {Z : MinimiserCentre G S}, 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ {ϑ Cfl cg : ℝ} {Cβ : ℝ → ℝ} {y : FlowArgument N S → Form1 N S.size}
      {g : FlowArgument N S → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖.IsCollarFlowMap hG ν ϑ Cfl cg Cβ (restrict 𝔖.X U) Z t y g → 0 ≤ Cfl →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P sℝ : Set E}
      {I : E → FlowArgument N S} {τ₀ γ₀ s : ℝ},
      𝔖.IsFlowFamily hG ν ϑ (restrict 𝔖.X U) Z τ₀ γ₀ s P sℝ I → 0 ≤ τ₀ → 0 ≤ s → γ₀ ≤ 1 →
      t + 20 * (τ₀ + Cfl * s) ≤ c →
      ∃ A : E → Form1 N S.size, 𝔖.IsLinkFamily hr hG ν U Z
        (max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s))) (2 * (|cg| * s) + γ₀)
        (2 * ((L : ℝ) ^ 2 * (t + 20 * (τ₀ + Cfl * s)))) P sℝ (fun p ↦ (I p).data)
        (fun p ↦ expMul (S.spacing 0 : ℂ) (y (I p)) (I p).config) A (fun p ↦ g (I p)) := by
  obtain ⟨c, hc, hdata⟩ := IsCollarFlow.exists_isRegularData (G := G) hr hG L
  refine ⟨c, hc, ?_⟩
  intro S hS hmT e e' R R' _ he he' 𝔖 hRM hY ν ha₀ ha₀c U t hU ht Z hB₆ hρ hBρ ϑ Cfl cg Cβ y g hfl
    hCfl E _ _ P sℝ I τ₀ γ₀ s hI hτ₀ hs₀ hγ hα
  have hflow (p) (hp : p ∈ P) := hfl.isCollarFlow τ₀ (I p) (hI.isFlowArgument p hp)
  have hholo (p) (hp : p ∈ P) := hfl.holomorphic E I p
    ((hI.isOpen.eventually_mem hp).mono fun q hq ↦ ⟨τ₀, hI.isFlowArgument q hq⟩)
    (hI.isHolomorphicAt p hp)
  have hreal (p) (hp : p ∈ sℝ) := hfl.real τ₀ (I p) (hI.isFlowArgument p (hI.real_subset hp))
    (hI.config_mem p hp) (hI.gauge_mem p hp) (hI.move_mem p hp) (hI.exponent_mem p hp)
  choose! A hA using fun p hp ↦ (hflow p hp).exists_isBaseBoundAt (hI.unitNorm_form_le p hp)
    (hI.source_le p hp)
  refine ⟨A, ?_⟩
  exact {
    isBaseRep := fun p hp ↦ (isBaseRep_iff.2 ⟨(hA p hp).2.1, (hA p hp).1, fun x hx ↦
      ((hA p hp).2.2 x hx).mono (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)⟩).congr
        (eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1) (.refl _ _)
    isDefined := fun p hp ↦ (hflow p hp).isDefined
    eq_gauge := fun p hp ↦ (hflow p hp).eq_expMul.symm
    gauge_mem := fun p hp ↦ (hflow p hp).gauge_mem
    norm_gauge_sub_one_le := fun p hp x hx ↦ (hflow p hp).norm_gauge_sub_one_le_add hs₀ hγ
      (hI.source_le p hp) (hI.norm_gauge_sub_one_le p hp) hx
    analyticOnNhd_config := fun b hb p hp ↦
      have hb' := bondsIn_mono 𝔖.Y_subset_X hb
      analyticAt_expMul ((hholo p hp).1 b hb') ((hI.isHolomorphicAt p hp).config b hb')
    analyticOnNhd_gauge := fun x hx p hp ↦ (hholo p hp).2 x hx
    real_subset := hI.real_subset
    gauge_mem_carrier := fun p hp ↦ (hreal p hp).1
    exists_data := fun p hp ↦
      have hpP := hI.real_subset hp
      hdata hS hmT hRM hY ha₀ ha₀c hU ht hB₆ hρ hBρ hCfl hτ₀ hs₀
        (hI.isFlowArgument p hpP).isFlowBase.isBaseRep (hflow p hpP) (hI.source_le p hpP)
        (hI.config_mem p hp) (hreal p hp).1 (hreal p hp).2 hα
    eq_zero := hI.eq_zero }

end Flow

end LocalisedSetting

end CoreLean.WilsonLoop

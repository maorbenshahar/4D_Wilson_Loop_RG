module

public import CoreLean.WilsonLoop.Core.LevelFluctuationStep
public import CoreLean.WilsonLoop.Core.StepDataMonoClass
public import CoreLean.WilsonLoop.Core.StepFrameSeq
public import CoreLean.WilsonLoop.Core.StepWorld
public import CoreLean.WilsonLoop.Proof.FrameChainSetting

/-!
# The first family of a step of the construction is a step family of its level

The step of a density `ϱ_n` on a frame (Core `thm:step-density`) forms its first family
`𝐄^{(n+1)}` on the torus from upstream's step `TorusStep.X₀` of `thm:small-field-step`.  This file
shows that, on the regular minimal configurations of the level `n + 1` of a setting whose torus
sequence is the frame's, the total of the family gives the step functional of the level
(`ZeroCouplingSetting.IsStepFamilyOn`, [WL] `lem:zero-coupling-family`): the identity (iii) of the
step at other data with the configuration `U` (Core `eq:step-torus-identity`) is our level identity,
once the old families of the step are old families on the torus (`IsOldFamiliesOn`).

## Main definitions

* `TorusStep.IsCoreStep`: the facts of the step on the torus which `TorusStep` does not keep.
* `TorusStep.IsLevelStepFamily`: the new family of the step gives the step functional of its
  levels in a setting `P`.
* `StepFrame.IsFirstStepFamily`: the family `𝐄^{(n+1)}` is the first family of a step of `ϱ_n`
  on the torus with the facts of `IsCoreStep` (Core `thm:step-density`(ii), first family; the first
  clause of upstream's proposal X2 of `MathePhysics/4D_Wilson_Loop_RG#96`).

## Main statements

* `TorusStep.stepTheorem`: a torus step with trivial data has the conclusions of
  `thm:small-field-step` (from the potentials of its `StepWorld`).
* `TorusStep.exists_fluctStep_withD`: the step at other data with the same cut-off exists.
* `TorusStep.eventually_isLevelStepFamily`: **the first family of the step gives the step
  functional of its level** on the regular minimal configurations.
* `StepFrame.IsFirstStepFamily.exists_eventually_isLevelStepFamily`: the same for the family of
  `IsFirstStepFamily`.

## Implementation notes

* **What the torus step does not keep.**  Upstream's `StepWorld.exists_torusStep_of` forms the
  step at data with `ε₁ = 0` and with the whole torus as its domain of cells
  (`StepWorld.exists_torus`), but `TorusStep` keeps neither fact.  Both are needed: `ε₁ = 0` for
  `thm:small-field-step` (`TorusStep.stepTheorem`), `Ω_D = 𝕋` for the Gaussian integral of the step
  at other data (`ZeroCouplingSetting.exists_levelPrefactor`).  They are clauses of
  `TorusStep.IsCoreStep`, with the data of steps at the regular configurations
  (`StepDataExist`, a conclusion of upstream's small-field statements) and `c_loc > 0` (a field of
  upstream's ground stage), which `StepWorld` does not keep either.
* **The setting.**  The statements hold in the regime of the settings (`∀ᶠ P in regime`), for a
  setting whose level sequence is the frame's (`eS`).  The frame's block exponent `e_M` is fixed,
  so whether such a setting is in the regime is left to the users of the statements
  (`MathePhysics/4D_Wilson_Loop_RG#96`).

## References

* Core `thm:step-density`(ii), `thm:small-field-step`(iii), `eq:step-torus-identity`.
* [WL] `lem:zero-coupling-family`, `lem:infinite-volume`.
-/

@[expose] public section

open Set Filter MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedVariational
  RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- **Data of a step on an equal sequence** with the whole torus as support: data of a step on `S`
are data of a step on `S' = S`, with the same constant and configuration. -/
theorem StepData.exists_of_eq {hG : G.LieInput} {S S' : SeqDom} (e : S' = S)
    {W : Set (Site (SequenceAverages.N0 S'))} (hW : W = univ) {aV0 aV1 B₃ εBF : ℝ}
    (D : StepData hG S aV0 aV1 B₃ εBF) {k : ℕ} {U : Config N k} (hk : k = SequenceAverages.N0 S)
    (hU : D.U = U.cast hk) :
    ∃ D' : StepData hG S' aV0 aV1 B₃ εBF W, D'.ε₁ = D.ε₁ ∧
      D'.U = U.cast (hk.trans (congrArg SequenceAverages.N0 e.symm)) := by
  subst e hW
  exact ⟨D, rfl, hU⟩

/-- **The facts of the step on the torus which `TorusStep` does not keep** (Core
`thm:small-field-step`, `thm:step-density`(ii)): the data of steps exist at the numbers of the
world (`StepDataExist`, a conclusion of upstream's small-field statements), `c_loc > 0` (a field of
upstream's ground stage), and the step has trivial data (`ε₁ = 0`) and the whole torus as its domain
of cells (both given by upstream's `StepWorld.exists_torus`). -/
structure TorusStep.IsCoreStep {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ}
    {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
    {Dc : DensityCouplings N C} (𝒯 : TorusStep 𝒲 hk Rf Dc) : Prop where
  /-- The data of steps exist at the numbers of the world. -/
  stepDataExist : StepDataExist G.lieInput_of_compactSpace C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF
  /-- The constant of the localisation is positive. -/
  cloc_pos : 0 < 𝒲.cloc
  /-- The data of the step are trivial. -/
  ε₁_eq_zero : 𝒯.ε₁ = 0
  /-- The domain of cells of the step is the whole torus. -/
  ΩD_eq_univ : 𝒯.ΩD = univ

namespace TorusStep

variable {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {Dc : DensityCouplings N C}
  (𝒯 : TorusStep 𝒲 hk Rf Dc)

/-- **The sequence of a step over a torus sequence is a level sequence** (Core `def:sequence`): if
the frame's sequence is the torus sequence of the scale `n + 1`, and the scales of the frame are
those of the chain `n'`, `m` of a setting `P` with the frame's block exponent and separation, then
the sequence of the step is the level sequence of the order `n`
(`CubeSystem.toSeqDom_torus_eq_levelSeqDom`). -/
theorem geo_S_eq_levelSeqDom (hD : Φ.D₀ = .torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)
    {L : ℕ} (P : ZeroCouplingSetting G L) {n' m : ℕ} (hL : C.L = L) (hkn : C.k = n' + 1)
    (hm : C.mT = P.e + m + 1) (he : C.eM = P.e) (hR : Φ.R₁ = P.R) (hn : n ≤ n') :
    𝒯.geo.S = P.levelSeqDom n' m n hn := by
  change Φ.D₀.toSeqDom = _
  rw [hD]
  exact C.toSeqDom_torus_eq_levelSeqDom P hL hkn hm he hR hk hn

/-- **A torus step with trivial data has the conclusions of `thm:small-field-step`** (Core
`thm:small-field-step`, for the potentials of the `StepWorld`): its first step `X₀` is a step on the
torus with full old terms and a cut-off which does not depend on the bond, so (i)–(vi) hold when
its data have `ε₁ = 0` (`StepWorld.steps`). -/
theorem stepTheorem (h : 𝒯.ε₁ = 0) : StepTheorem 𝒯.X₀ (𝒲.pot hk) :=
  ((𝒲.steps n (5 / 3 * Φ.s.ϑ n) (𝒲.thr_pos n hk) (𝒲.thr_le n hk)).2 𝒯.geo 𝒯.𝒞₀ 𝒯.X₀ 𝒯.full₀
    𝒯.isTorus rfl h ⟨_, fun b ↦ funext (𝒯.cut₀ b)⟩).2.1

/-- **The step of the first family at other data** (Core `thm:small-field-step`, every setting is a
step): for data `D` of a step on the sequence of `𝒯` with `B₃ ε₁ ≤ c_loc`, there is a step with
the couplings and the old terms of `X₀` and its cut-off. -/
theorem exists_fluctStep_withD
    (D : StepData Φ.c.hG 𝒯.geo.S Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒯.geo.W)
    (h : 𝒲.B₃ * D.ε₁ ≤ 𝒲.cloc) :
    ∃ Y : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) (𝒯.geo.withD D h) (𝒯.𝒞₀.withD D h),
      Y.cut = 𝒯.X₀.cut := by
  obtain ⟨H, -⟩ := 𝒲.steps n (5 / 3 * Φ.s.ϑ n) (𝒲.thr_pos n hk) (𝒲.thr_le n hk)
  have hL : (𝒲.R₀.L : ℝ) = C.L := congrArg Nat.cast 𝒲.L_eq.symm
  have hκ : 0 ≤ Φ.c.κ := 𝒲.κ_nonneg
  -- the two thresholds of a step, as in `StepWorld.exists_step_torus`
  have h₁ : c11n 𝒲.𝔫.cA 𝒲.E₁ Φ.c.κ 𝒲.R₀.L ((𝒲.R₀.L : ℝ) ^ C.eM) 𝒲.𝔫.C₁₀ 𝒲.𝔫.q *
      (5 / 3 * Φ.s.ϑ n) ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) := by
    rw [hL]
    have h2 := 𝒲.thr_c11 n hk
    have hc : 0 < PolymerGrid.c7 := PolymerGrid.c7_pos
    have h3 : PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) ≤
        PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hκ])) hc.le
    have h4 : 0 < PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) := mul_pos hc (Real.exp_pos _)
    linarith only [h2, h3, h4]
  have h₂ : Real.exp (-(5 / 3 * Φ.s.ϑ n / (𝒯.𝒞₀.withD D h).g) ^ (2 : ℕ) /
      c11n 𝒲.𝔫.cA 𝒲.E₁ Φ.c.κ 𝒲.R₀.L ((𝒲.R₀.L : ℝ) ^ C.eM) 𝒲.𝔫.C₁₀ 𝒲.𝔫.q) ≤
      5 / 3 * Φ.s.ϑ n := by
    rw [hL, show (𝒯.𝒞₀.withD D h).g = Φ.s.g n from 𝒯.g₀]
    exact 𝒲.thr_exp n hk
  exact H (𝒯.geo.withD D h) (𝒯.𝒞₀.withD D h) (bgArgs_of_isFull _ 𝒯.full₀ _)
    (by rw [𝒯.isTorus.Λ]; exact isInner_univ (𝒯.isTorus.Ω _ le_rfl))
    (by rw [𝒯.isTorus.Λ, bStarΛ_univ]; exact 𝒯.isTorus.bs) 𝒯.X₀.cut h₁ h₂

/-- **The first family of a torus step gives the step functional of its levels** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`; [WL] `lem:zero-coupling-family`) for the
setting `P`: there is `ρ₀ > 0` such that for every `0 < ρ ≤ ρ₀` there is a threshold `ε > 0` with
the following property.  Let `g`, `β`, `χ`, `t` be couplings, coefficients, cut-offs and thresholds
`t_i ≤ ε`, which are those of the step at the order `n` (`g_n`, the cut-off `1[s < ϑ_n]` with the
threshold `(5/3)ϑ_n`, `β_{i+1}` for `i < n`), and let the level sequence of the order `n` on the
torus `𝕋_m` of the chain of `P` be the step's sequence (`eS`; `geo_S_eq_levelSeqDom`).  If the old
families of the step are old families `T` on this torus (`IsOldFamiliesOn`), then its new family
`X₀.newE`, read on the level, gives the step functional of the level on the regular minimal
configurations (`IsStepFamilyOn`), with the constant `exp(-levelZeroConstant)`. -/
def IsLevelStepFamily (P : ZeroCouplingSetting G C.L) : Prop :=
  ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ ε > (0 : ℝ),
    ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
    (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → g n = Φ.s.g n → t n = 5 / 3 * Φ.s.ϑ n →
    (∀ s, χ n s = if s < Φ.s.ϑ n then 1 else 0) →
    ∀ {n' m : ℕ} (hn : n ≤ n') (eS : 𝒯.geo.S = P.levelSeqDom n' m n hn)
      {T : Fin n → TermFamily (N := N) (P.levelSeqDom n' m n hn)},
      P.IsOldFamiliesOn (j := ⟨n, Nat.lt_succ_of_le hn⟩) ρ g β χ T →
      (∀ i : Fin n, 𝒯.𝒞₀.β (i + 1) = β (i + 1)) →
      (∀ i : Fin n, (𝒯.𝒞₀.T (i + 1)).E = eS.symm ▸ T i) →
      ∀ E : TermFamily (N := N) (P.levelSeqDom n' m n hn),
        eS.symm ▸ E = 𝒯.X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq →
        P.IsStepFamilyOn g β χ (P.regularLevelSets ρ ⟨n, Nat.lt_succ_of_le hn⟩ m) E
          (Complex.exp (-(P.levelZeroConstant n' m n hn 𝒲.𝔫.F.γr : ℂ)))

/-- **The first family of a torus step gives the step functional of its levels** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`; [WL] `lem:zero-coupling-family`), in the
regime of the settings, for a step with the facts of `IsCoreStep` (the data of steps exist,
`c_loc > 0`, trivial data, the whole torus as its domain of cells): `IsLevelStepFamily`.  The
identity (iii) of the step at the data with the configuration `U`
(`eventually_levelFluctuationStep_of_stepTheorem`), for data of a step at `U`
(`eventually_exists_stepData_of_mem_chainRegularLevel`) and the step at these data
(`exists_fluctStep_withD`). -/
theorem eventually_isLevelStepFamily [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)] (h𝒯 : 𝒯.IsCoreStep) :
    ∀ᶠ P in ZeroCouplingSetting.regime G C.L, 𝒯.IsLevelStepFamily P := by
  have hB₃ : 1 ≤ 𝒲.B₃ := Φ.c.minimiser.one_le_B₃.trans 𝒲.minB₃
  have hB : 0 < 2 * 𝒲.B₃ := by linarith only [hB₃]
  filter_upwards [ZeroCouplingSetting.eventually_levelFluctuationStep_of_stepTheorem
    h𝒯.stepDataExist hB₃,
    ZeroCouplingSetting.eventually_exists_stepData_of_mem_chainRegularLevel h𝒯.stepDataExist hB₃]
    with P ⟨ρ₁, hρ₁, H⟩ ⟨c, hc, hD⟩
  rw [IsLevelStepFamily]
  refine ⟨min ρ₁ (min (c / 2) (𝒲.cloc / (2 * 𝒲.B₃))),
    lt_min hρ₁ (lt_min (half_pos hc) (div_pos h𝒯.cloc_pos hB)), fun ρ hρ hρ₀ ↦ ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ : ρ ≤ ρ₁ ∧ ρ ≤ c / 2 ∧ ρ ≤ 𝒲.cloc / (2 * 𝒲.B₃) := by
    simpa only [le_min_iff] using hρ₀
  have hrM : 0 < 𝒲.𝔫.rM := by
    rw [𝒲.rM_eq]
    exact div_pos Φ.c.hr.pos (by have := C.L_pos; positivity)
  obtain ⟨ε, hε, H⟩ := H ρ hρ hr₁ 𝒲.𝔫.rM hrM
  refine ⟨ε, hε, fun g β χ t hg hχ hgn htn hχn n' m hn eS T hT hβ hterms E he U hU ↦ ?_⟩
  -- data of a step with the configuration `U`, on the sequence of the step
  obtain ⟨D₀, -, hDε, hDU⟩ := hD ρ (2 * ρ) hρ.le le_rfl (by linarith only [hr₂]) n' m n hn U hU
  obtain ⟨D, hDε', hDU'⟩ := StepData.exists_of_eq eS 𝒯.isTorus.W_eq D₀ _ hDU
  have hDc : 𝒲.B₃ * D.ε₁ ≤ 𝒲.cloc := by
    rw [hDε', hDε, ← mul_assoc, mul_comm _ (2 : ℝ)]
    exact (le_div_iff₀' hB).1 hr₃
  obtain ⟨Y, hY⟩ := 𝒯.exists_fluctStep_withD D hDc
  have hcut (b) : 𝒯.X₀.cut.χ b = χ n := funext fun s ↦ (𝒯.cut₀ b s).trans (hχn s).symm
  exact ((H g β χ t hg hχ hT U hU 𝒯.X₀ (𝒲.pot hk) eS 𝒯.isTorus.Λ h𝒯.ΩD_eq_univ 𝒯.isTorus.OD
    (𝒯.g₀.trans hgn.symm) hβ hterms rfl htn.symm hcut E he D hDc Y hY hDU' _ rfl).2
    (𝒯.stepTheorem h𝒯.ε₁_eq_zero)).step

end TorusStep

namespace StepFrame

variable {C : CubeSystem} (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k)
  (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n)

/-- **The first family of the step of a density on a frame** (Core `thm:step-density`(ii), its first
family; the first clause of upstream's proposal X2 of `MathePhysics/4D_Wilson_Loop_RG#96`): `E` is
the first family `𝒯.E` of a step `𝒯` of `ϱ_n` on the torus, over a world of the frame whose
sequence is the torus sequence of the scale `n + 1`, with the facts of `TorusStep.IsCoreStep`. -/
def IsFirstStepFamily (E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)) : Prop :=
  ∃ (𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)))
    (𝒯 : TorusStep 𝒲 hk Rf ϱ.couplings), 𝒯.IsCoreStep ∧ E = 𝒯.E

variable {Φ hk Rf ϱ}

/-- **The first family of the step of a density gives the step functional of its levels** (Core
`thm:step-density`(ii), `thm:small-field-step`(iii); [WL] `lem:zero-coupling-family`): `E` is the
first family of a step on the torus whose new family gives the step functional of the levels of the
settings of the regime (`TorusStep.eventually_isLevelStepFamily`). -/
theorem IsFirstStepFamily.exists_eventually_isLevelStepFamily [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)]
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    (h : Φ.IsFirstStepFamily hk Rf ϱ E) :
    ∃ (𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)))
      (𝒯 : TorusStep 𝒲 hk Rf ϱ.couplings), E = 𝒯.E ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G C.L, 𝒯.IsLevelStepFamily P := by
  obtain ⟨𝒲, 𝒯, h𝒯, rfl⟩ := h
  exact ⟨𝒲, 𝒯, rfl, 𝒯.eventually_isLevelStepFamily h𝒯⟩

end StepFrame

end CoreLean.WilsonLoop

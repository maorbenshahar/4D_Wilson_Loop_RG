module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.LevelStepData

/-!
# The small-field step at the levels of the chain — `thm:small-field-step`

Upstream proves Core `thm:small-field-step` for a step with any sequence of domains
(`WalkFamilies.small_field_step`).  Its numbers are chosen in the order of the core: the numbers of
the reference coefficients, the numbers `ν` of the walks, `κ` and `γ`, then `M = L^{m_M}` large, the
radii `ᾱ₀`, `ᾱ₁` and the bound `E₀`, `c_loc`, and at last `ε^f`.  This file makes these choices
once for the step `j → j + 1` at all the levels of the tori of the chain, in our order: the numbers
before the regime, and the constants in it.

## Main definitions

* `LevelStepNumbers`: the numbers before the regime: `K` of the families of regular terms, `ν` of
  the walks, `ρ` of the reference coefficients, and those of the data of a step.
* `ZeroCouplingSetting.IsLevelStep`: `thm:small-field-step` holds in a setting at every level with
  the constants `α = (ᾱ₀, ᾱ₁, E₀)`, `c_loc`, `γ` and `C`.

## Main statements

* `ZeroCouplingSetting.exists_levelStepNumbers`: there are such numbers, and constants in the
  regime with `M (ᾱ₀ + ᾱ₁)` as small as one likes.
* `ZeroCouplingSetting.IsLevelStep.exists_fluctStep`: for couplings and thresholds of a small step
  (`IsStepRegime`) the fluctuation integral with the cut-off of the construction is one of the
  theorem.

## Implementation notes

* **The potentials do not depend on the torus.**  `𝔫` and `𝒱` are given for `ε^f`, `n` and `j`,
  before the torus `𝕋_m`, the data and the couplings: so the families of two tori are formed with
  the same potentials, as `thm:small-field-step`(ii) asks.
* The bounds `c_J` of `c_Γ` and `γ_J` of `γ` are for the families of order zero of the same step
  ([WL] `lem:zero-coupling-family`), which hold below thresholds that depend on `P₀`; hence `P₀` is
  an argument.
* `M (ᾱ₀ + ᾱ₁) ≤ γ`, as `ᾱ₁ ≤ γ^f/2` and `γ^f ≤ γ/(8M)` (`eq:fluctuation-radius`).

## References

* Core `thm:small-field-step`, `def:step-setting`, `eq:fluctuation-radius`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge RetainedUnit WalkFamilies Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

variable (G L) in
/-- **The numbers of the small-field step which are chosen before the regime** (Core
`thm:small-field-step`): the numbers `K` of the families of regular terms and `ν` of the walks,
`κ ≥ 2^{15}`; numbers `ρ` with which the coefficients of the counterterms are reference coefficients
of the old families; and numbers at which the data of a step exist. -/
structure LevelStepNumbers where
  /-- The numbers of the families of regular terms. -/
  K : RegularFamilyNumbers G L
  /-- The numbers of the setting: those of the walks among them. -/
  ν : SettingNumbers
  /-- The numbers of the reference coefficients. -/
  ρ : RefNumbers
  /-- The radius `r_M` of the coordinates of the step, below which `ε^f` is to be small. -/
  rM : ℝ
  /-- The radius `a^v_0` of the class of the data. -/
  aV0 : ℝ
  /-- The radius `a^v_1` of the class of the data. -/
  aV1 : ℝ
  /-- The number `B₃` of the regularity of the minimal configuration. -/
  B₃ : ℝ
  /-- The bound of the background fields. -/
  εBF : ℝ
  hasNumbers : K.A.HasNumbers ν K.κ
  le_κ : kappaL ≤ K.κ
  rM_pos : 0 < rM
  Ct_pos : 0 < ρ.Ct
  one_le_Cs : 1 ≤ ρ.Cs
  aV1_pos : 0 < aV1
  one_le_B₃ : 1 ≤ B₃
  εBF_pos : 0 < εBF
  stepDataExist : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF
  /-- The coefficients of the counterterms are reference coefficients of the old families
  (`ZeroCouplingSetting.exists_isRefCoefficient_oldRegularTerms`). -/
  isRefCoefficient : ∀ {P : ZeroCouplingSetting G L} {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ}
    {j : Fin (n + 1)} {α₀ α₁ E₀ r : ℝ} {ϑ g β : ℕ → ℝ}
    {T : ∀ (i : Fin j) (l : ℕ),
      RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
    0 < α₀ → 0 < α₁ → ∀ hE₀ : 0 < E₀,
      ZeroCouplingSetting.IsOldFamilyChain r g β (ZeroCouplingSetting.stepCutoff ϑ) T →
      P.HasLimitCoefficients ϑ g β j → ∀ (l i : ℕ), 1 ≤ i → i ≤ j →
        ∀ (hi : i ≤ (P.levelSeqDom n (m + l) j j.is_le).k)
          (c : ZoneChart (P.levelSeqDom n (m + l) j j.is_le)
            (P.levelPairSetting K.A hM n (m + l) j j.is_le) univ i hi),
          IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs (P.levelSeqDom n (m + l) j j.is_le)
            (P.levelPairSetting K.A hM n (m + l) j j.is_le) hi c
            (oldRegularTerms hE₀.le (fun i ↦ T i l) i) (β i / N)
            (32 * gridSide (P.levelSeqDom n (m + l) j j.is_le) (L ^ P.e) j)

/-- `M (ᾱ₀ + ᾱ₁) ≤ γ` for the radii of `thm:small-field-step` (`eq:fluctuation-radius`,
`eq:fluctuation-space-radii`). -/
theorem mul_stepα₀_add_stepα₁_le {CA Lr M cΓ γ csp a₆ b C₁₈ Br : ℝ}
    (hCA : 0 ≤ CA) (hM : 1 ≤ M) (hγ : 0 < γ) (hBr : 1 ≤ Br)
    (hα : 0 ≤ stepα₁ (gamF CA Lr M cΓ γ csp) a₆ b) :
    M * (stepα₀ (stepα₁ (gamF CA Lr M cΓ γ csp) a₆ b) C₁₈ M Br +
      stepα₁ (gamF CA Lr M cΓ γ csp) a₆ b) ≤ γ := by
  set a := stepα₁ (gamF CA Lr M cΓ γ csp) a₆ b with ha
  have hM0 : 0 < M := by linarith
  have h1 : a ≤ γ / (8 * M) := by
    have hγf : gamF CA Lr M cΓ γ csp ≤ γ / (8 * M) := by
      refine (min_le_left _ _).trans ?_
      refine div_le_div₀ hγ.le (min_le_right _ _) (by positivity) ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    have h2 : 2 * a = min (gamF CA Lr M cΓ γ csp) (min a₆ b) := by
      rw [ha, stepα₁]
      ring
    linarith [min_le_left (gamF CA Lr M cΓ γ csp) (min a₆ b)]
  have h2 : stepα₀ a C₁₈ M Br ≤ a := by
    refine div_le_self hα ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 5) (le_max_left 1 C₁₈)) hM) hBr
  calc M * (stepα₀ a C₁₈ M Br + a) ≤ M * (γ / (8 * M) + γ / (8 * M)) := by
        gcongr
        exact h2.trans h1
    _ = γ / 4 := by
        field_simp
        ring
    _ ≤ γ := by linarith

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **Core `thm:small-field-step` at the levels of a setting**, with the numbers `𝔰`, the constants
`α = (ᾱ₀, ᾱ₁, E₀)` and `c_loc`, for thresholds `ε^f ≤ γ` with `e^{-(ε^f/g)²/C} ≤ ε^f`.  For each
such `ε^f` and each level `j + 1` there are numbers `𝔫` and potentials `𝒱`, the same for all the
tori `𝕋_m`, all data and all couplings, such that every cut-off gives a step (`FluctStep`), and the
conclusions of the theorem hold for the step (`StepTheorem`) if the data have `ε₁ = 0` and the
cut-off is the same function at every bond. -/
structure IsLevelStep (𝔰 : LevelStepNumbers G L) (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
    (α : RegularFamilyConstants) (cJ γJ cloc γ C : ℝ) : Prop where
  cloc_pos : 0 < cloc
  γ_pos : 0 < γ
  C_pos : 0 < C
  exists_potentials : ∀ εf : ℝ, 0 < εf → εf ≤ γ → ∀ (n j : ℕ) (hj : j ≤ n),
    ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
      (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc
      (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
      𝔫.εf = εf ∧ 𝔫.rM = 𝔰.rM ∧ 𝔫.F.cGam ≤ cJ ∧ 𝔫.γ ≤ γJ ∧
      ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
          𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
        (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
          α.α₀ α.α₁ α.E₀),
        (∀ cut : StepCut (Bd (P.levelSeqDom n m j hj) j) 𝔫.εf,
          Real.exp (-(εf / 𝒞.g) ^ 2 / C) ≤ εf → ∃ X : FluctStep 𝔫 _ 𝒞, X.cut = cut) ∧
        ∀ X : FluctStep 𝔫 _ 𝒞,
          X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧ (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧
          (D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) → StepTheorem X 𝒱)

/-- **Core `thm:small-field-step` at the levels of the chain**, for a compact connected group with
simple Lie algebra and odd `L ≥ 49`: let `P₀` be constants with the conditions of the grid maps, and
let `B_r ≥ 1`, `c_J > 0` and `γ_J > 0`.  There are numbers `𝔰` with the constants `P₀` and the
number `B_r` such that for every `c > 0`, in every setting of the regime, the theorem holds at every
level (`IsLevelStep`) with constants `α` for which `M (ᾱ₀ + ᾱ₁) ≤ c`, and with `c_Γ ≤ c_J` and
`γ ≤ γ_J` in the numbers of the step. -/
theorem exists_levelStepNumbers [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    (hβb : 0 < P₀.βb) (hgrid : GridGood G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hS (refSeqDom L hL (by omega)))
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) P₀)
    {Br cJ γJ : ℝ} (hBr : 1 ≤ Br) (hcJ : 0 < cJ) (hγJ : 0 < γJ) :
    ∃ 𝔰 : LevelStepNumbers G L, 𝔰.K.P₀ = P₀ ∧ 𝔰.K.A.Br = Br ∧ ∀ c > (0 : ℝ),
      ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
        (α : RegularFamilyConstants) (cloc γ C : ℝ),
        (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c ∧ P.IsLevelStep 𝔰 hM α cJ γJ cloc γ C := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨a₆', C₂₀, δ₆, Ct, Cs, ha₆', hC₂₀, hδ₆, hCt, hCs, hpol, href⟩ :=
    exists_isRefCoefficient_oldRegularTerms hL h3 hsimple hP₀
  let ρ : RefNumbers := ⟨a₆', C₂₀, δ₆, Ct, Cs⟩
  obtain ⟨F, rM, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, hrM, hcΓ', hFJ, hcA, hCA, ha₆, hb,
    hC₁₈, haV1, hB₃, hεBF, hData, H⟩ :=
    small_field_step G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hsimple.simpleLie _) (refSeqDom L hL h3) h49 P₀ hP₀
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
      ρ ha₆' hC₂₀ hδ₆ hCt hCs hpol P₀.βb hβb le_rfl cJ hcJ
  obtain ⟨mw, H⟩ := H RW₀ le_rfl
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, H⟩ := H mw le_rfl
  obtain ⟨ν, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hK⟩ :=
    exists_regularFamilyNumbers h3 hP₀ hβb le_rfl RW₀ mw hδ₁
  obtain ⟨q, H⟩ := H ν h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨K, rfl, hKκ, hKBr, hKν⟩ := hK (le_refl kappaL) hBr
  refine ⟨⟨K, ν, ρ, rM, aV0, aV1, B₃, εBF, hKκ ▸ hKν, hKκ.ge, hrM, hCt, hCs, haV1, hB₃, hεBF,
    hData, href rfl⟩, rfl, hKBr, fun c hc ↦ ?_⟩
  subst hKBr
  let γ := min (min γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * K.κ)))) (min c γJ)
  have hγ : 0 < γ := lt_min (lt_min hγ₀ (mul_pos hcrl (Real.exp_pos _))) (lt_min hc hγJ)
  obtain ⟨m₀, H⟩ := H K.κ hKκ.ge γ hγ ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) K.A.Br hBr
  filter_upwards [eventually_blockThreshold_le K.A, eventually_le_pow_e G L (L ^ m₀)] with P hM hm₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hM1 : (1 : ℝ) ≤ (L : ℝ) ^ P.e := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hM0 : (0 : ℝ) < (L : ℝ) ^ P.e := by linarith
  let α₁ := stepα₁ (gamF CA L ((L : ℝ) ^ P.e) F.cGam' γ
    (cs * min γ cΓ / ((L : ℝ) ^ P.e) ^ (2 : ℕ))) a₆ b
  let α₀ := stepα₀ α₁ C₁₈ ((L : ℝ) ^ P.e) K.A.Br
  let E₀ := stepE₀ F (Module.finrank ℝ (JacReal.VR G.lieInput_of_compactSpace)) L P.e K.κ
  have hα₁ : 0 < α₁ := by
    have hmin := lt_min hγ hcΓ
    exact mul_pos (by norm_num) (lt_min (lt_min (div_pos (lt_min (mul_pos hL0 hcΓ') hγ)
      (by positivity)) (by positivity)) (lt_min ha₆ hb))
  have hBr0 : 0 < K.A.Br := by linarith
  have hα₀ : 0 < α₀ := div_pos hα₁ (by positivity)
  have hE₀ : 0 < E₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hcloc : 0 < cs * min α₀ (min γ cΓ) / ((L : ℝ) ^ P.e) ^ (2 : ℕ) :=
    div_pos (mul_pos hcs (lt_min hα₀ (lt_min hγ hcΓ))) (by positivity)
  obtain ⟨C₁₀, εf₀, hC₁₀, hεf₀, H⟩ := H P.e ((Nat.pow_le_pow_iff_right (by omega)).1 hm₀) α₀ α₁ E₀ _
    rfl rfl rfl rfl
  let C := c11n cA E₀ K.κ L ((L : ℝ) ^ P.e) C₁₀ q
  have hC : 0 < C := lt_max_of_lt_right (lt_max_of_lt_right (by positivity))
  refine ⟨hM, ⟨α₀, α₁, E₀, hα₀, hα₁, hE₀⟩, _,
    min εf₀ (PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * K.κ)) / C), C, ?_, hcloc,
    lt_min hεf₀ (div_pos (mul_pos PolymerGrid.c7_pos (Real.exp_pos _)) hC), hC, ?_⟩
  · exact (mul_stepα₀_add_stepα₁_le hCA hM1 hγ hBr hα₁.le).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  intro εf hεf hεfγ n j hj
  obtain ⟨𝔫, 𝒱, h𝔫γ, h𝔫ε, h𝔫F, h𝔫r, -, -, -, hrad, hstep, hthm⟩ :=
    H εf hεf (hεfγ.trans (min_le_left _ _)) (n + 1) j
  refine ⟨𝔫, 𝒱, h𝔫ε, h𝔫r, h𝔫F ▸ hFJ, h𝔫γ ▸ (min_le_right _ _).trans (min_le_right _ _),
    fun m D hD 𝒞 ↦ ⟨fun cut hexp ↦ ?_, fun X ↦ ⟨(hrad X).1, (hrad X).2, fun h0 hcut ↦ ?_⟩⟩⟩
  · have hT := P.isTorus_levelStepGeometry (hKκ ▸ hKν) hM hα₀ n m j hj D hD
    refine hstep _ 𝒞 (isInner_univ (hT.Ω _ le_rfl)) (bStarΛ_univ _ _).symm cut ?_ hexp
    have h := hεfγ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC, mul_comm] at h
  · exact hthm _ 𝒞 X (P.isTorus_levelStepGeometry _ _ _ _ _ _ _ _ _) rfl h0 hcut

/-- **The step with the cut-off of the construction**: if the theorem holds at the levels of a
setting with `γ` and `C`, then for thresholds `ϑ` and couplings `g` of a small step
(`IsStepRegime`) and each level `j + 1` the numbers `𝔫` and potentials `𝒱` for `ε^f = ϑ_j`, which
depend on neither the torus nor the couplings, give a step with the cut-off `stepCutoff ϑ j` at
every bond, for all data; and for data with `ε₁ = 0` the conclusions of `thm:small-field-step`
hold. -/
theorem IsLevelStep.exists_fluctStep {P : ZeroCouplingSetting G L} {𝔰 : LevelStepNumbers G L}
    {hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e} {α : RegularFamilyConstants} {cJ γJ cloc γ C : ℝ}
    (h : P.IsLevelStep 𝔰 hM α cJ γJ cloc γ C) {ϑ : ℕ → ℝ} {n j : ℕ} (hj : j ≤ n)
    (hϑ : 0 < ϑ j) (hϑγ : ϑ j ≤ γ) :
    ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
      (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc
      (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
      𝔫.εf = ϑ j ∧ 𝔫.rM = 𝔰.rM ∧ 𝔫.F.cGam ≤ cJ ∧ 𝔫.γ ≤ γJ ∧
      ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
          𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
        (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
          α.α₀ α.α₁ α.E₀) {g : ℕ → ℝ}, IsStepRegime γ C ϑ g → 𝒞.g = g j →
        ∃ X : FluctStep 𝔫 _ 𝒞, (∀ b, X.cut.χ b = stepCutoff ϑ j) ∧
          X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧ (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧
          (D.ε₁ = 0 → StepTheorem X 𝒱) := by
  obtain ⟨𝔫, 𝒱, hε, hr, hF, hγ, H⟩ := h.exists_potentials (ϑ j) hϑ hϑγ n j hj
  refine ⟨𝔫, 𝒱, hε, hr, hF, hγ, fun m D hD 𝒞 g hg hgj ↦ ?_⟩
  obtain ⟨hex, hX⟩ := H m D hD 𝒞
  have hcutoff : IsStepCutoff (stepCutoff ϑ j) 𝔫.εf := by
    rw [hε]
    exact isStepCutoff_stepCutoff hϑ
  obtain ⟨X, hcut⟩ := hex (hcutoff.toStepCut (stepCutoff_mem_Icc ϑ j) _)
    (by rw [hgj]; exact hg.exp_le j)
  have hχ (b) : X.cut.χ b = stepCutoff ϑ j := by rw [hcut]; rfl
  exact ⟨X, hχ, (hX X).1, (hX X).2.1, fun h0 ↦ (hX X).2.2 h0 ⟨_, hχ⟩⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end

module

public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist
public import CoreLean.WilsonLoop.Proof.StepNeighbourhood

/-!
# The background of the run with its current lies in `𝒮_n(U_n)` — [WL] `sec:carried-complex`(b)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:carried-complex`(b), its
last sentence) uses that "for `γ` small the pair of `U_{k+1}` and its current `J_{k+1}` is a point
of `𝒮_{k+1}(U_{k+1})`", on the term without large-field regions.  With the sets `𝒮_n(U)` of
`eq:space-of-step` (`stepNbhd`) the pair lies there as soon as the plaquettes of the background are
less than `c_F 𝖺_n L^{-2n}` and its current, multiplied by `a_n³`, is less than `𝖺_n`
(`ofCurrent_mem_stepNbhd`, the case `α = 0`, `K = 0`, `ψ = 0`).  [WL] obtains the two bounds from
the Core: `|U_n(∂p) - 1| ≤ 2 B₃ ε_n L^{-2n}` (Core `lem:old-tests`(ii)) and
`a_n³ |J_n| ≤ C_J K_b ε̄_n` (Core `lem:critical-current`, as in `prop:chain-membership`), and both
are small against the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` for small couplings.

This file states the two bounds along the run of a tube as named theorems and proves the leaf
`exists_ofCurrent_mem_stepNbhd` from them.

## Main statements

* `ParameterConstants.TubeSetting.exists_plaq_backgroundConfig_le` (`sorry`): the plaquettes of the
  backgrounds of the run on the terms without large-field regions are at most `B ε̄_n (a₀/a_n)²`.
* `ParameterConstants.TubeSetting.exists_current_backgroundConfig_le` (`sorry`): the current of
  these backgrounds satisfies `a_n³ |J_n(b)| ≤ C ε̄_n` at every bond.
* `ParameterConstants.TubeSetting.exists_ofCurrent_mem_stepNbhd`: **[WL] `sec:carried-complex`(b)**,
  the pair of the background with its current lies in `𝒮_n(U_n)` for small `ḡ`.
* `ParameterConstants.p₀_add_cascadeExponent_add_one_lt_q₀`: [WL]'s `p₀ + 3r < q₀`
  (`app:constants`) gives the Core's `p₀ + r_F + 1 < q₀` (`prop:chain-membership`(i)).
* `eventually_couplingThreshold_lt_stepRadius`: a threshold of a smaller exponent is small against
  the radius `𝖺(g) = ½ c_𝖿 min(α_0(g), α_1(g))`.

## Implementation notes

* **The bound of the plaquettes** is stated with `ε̄_n = (log ĝ_n⁻²) δ̄_n`
  (`AdmissibleConstants.cascadeBackgroundThreshold`), the bound `K_b ε̄_n` of Core
  `prop:history-regular`(ii) (`eq:layer-plaquettes-all`, on the term without large-field regions
  every plaquette lies in the layer `n`), and not with the smaller `ε_n` of [WL]'s sentence
  (Core `lem:old-tests`(ii)).  The bound with `ε̄_n` follows from either, and also from
  `lem:critical-regular` with the regularity of the data with a history
  (`prop:history-regular`(i), the constant `δ̄_n ≤ ε̄_n`); it is what the leaf needs.
* **The constants** `B` and `C` of the two bounds are chosen by the theorems (`∃`), for the
  constants `PC`.  They absorb the norms: Lean measures the plaquettes in the Hilbert–Schmidt norm
  and the current in the operator norm, [WL] both in the operator norm, and `hs X ≤ √N ‖X‖`.
* **Small couplings.**  The two bounds and the leaf hold for tubes with `ḡ ≤ γ₀`; the reference
  couplings of such a tube are at most `ḡ` (`Tube.ref_le_gbar`).
* **The terms with large-field regions.**  [WL] states (b) on the term without large-field regions
  only, and there it is what puts the pair of the background in the space of the step.  On the
  other terms [WL] (`sec:old-regions`, "The points of the constructions") reads the space of the
  step as the pairs of the points of the constructions, the inner attached space formed with the
  sets `𝔈_n(Y; ρ^♯)` of Core `def:evaluation-pairs`, and the background at a point of the support,
  with its current and its outer fields, is such a point by Core `prop:chain-membership`(i): its
  plaquettes in a layer `l < n` are only bounded by `K_b ε̄_l (a₀/a_l)²`, which is not below
  `c_F 𝖺_n (a₀/a_n)²`, so that the pair need not lie in `𝒮_n(U_n)` on the whole torus there.

## References

* [WL] `sec:carried-complex`(b), `eq:space-of-step`, `eq:step-radius`, `app:constants`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:old-tests`(ii), `lem:critical-current`,
  `prop:history-regular`, `prop:chain-membership`(i), `prop:membership-background`,
  `lem:cascade-factor`.
-/

@[expose] public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The comparison of the thresholds with the radius -/

/-- **A threshold of a smaller exponent is small against the radius `𝖺`** (`eq:step-radius`): for
`c_𝖿, c₀, c₁ > 0` and `p < q₀`, `p < q₁`, the threshold `c g (log g⁻²)^p` is less than
`𝖺(g) = ½ c_𝖿 min(c₀ g (log g⁻²)^{q₀}, c₁ g (log g⁻²)^{q₁})` for all small `g > 0`
(`eventually_couplingThreshold_lt`). -/
theorem eventually_couplingThreshold_lt_stepRadius (c : ℝ) {cf c₀ c₁ p q₀ q₁ : ℝ} (hcf : 0 < cf)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (h₀ : p < q₀) (h₁ : p < q₁) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), couplingThreshold c p g <
      stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g) := by
  have hcf' : 0 < cf / 2 := half_pos hcf
  filter_upwards [eventually_couplingThreshold_lt c (mul_pos hcf' hc₀) h₀,
    eventually_couplingThreshold_lt c (mul_pos hcf' hc₁) h₁] with g h₀ h₁
  rw [stepRadius, mul_min_of_nonneg _ _ hcf'.le, mul_couplingThreshold, mul_couplingThreshold]
  exact lt_min h₀ h₁

/-- **[WL]'s exponent condition gives the Core's** for the bound `ε̄_n` of the backgrounds: at
stage 0 of [WL] `app:constants`, `p₀ + 3r < q₀` (`ConstructionExponents.IsStageZero`), so that
`p₀ + r_F + 1 < q₀` with `r_F = r log 4 / log L < 2r` for `L ≥ 3`: the condition of the proof of
Core `prop:chain-membership`(i), under which `ε̄_n / α_{0,n} → 0` (`prop:membership-background`). -/
theorem ParameterConstants.p₀_add_cascadeExponent_add_one_lt_q₀ {L : ℕ} (PC : ParameterConstants L)
    (hPC : PC.toConstructionExponents.IsStageZero) :
    PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1 < PC.q₀ := by
  have hF := PC.admissibleConstants.cascadeExponent_lt_two_mul PC.three_le_L
  have hr : (2 : ℝ) ≤ PC.r := by exact_mod_cast PC.two_le_r
  have := hPC.p₀_add_three_mul_r_lt
  change _ < 2 * (PC.r : ℝ) at hF
  linarith

namespace ParameterConstants.TubeSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

/-! ### The bounds of the backgrounds of the run -/

/-- **The plaquettes of the backgrounds of the run** (`sorry`; Core `prop:history-regular`(ii),
`eq:layer-plaquettes-all`, and `lem:old-tests`(ii); [WL] `sec:carried-complex`(b)): for the
constants `PC` there are a number `B` and a bound `γ₁ > 0` such that on the run of every chain run
along a flow with `ḡ ≤ γ₁`, at every step `1 ≤ n ≤ k`, on every term of `ϱ^h_n` without
large-field regions and at every field of its support, the plaquettes of the background satisfy

`|U_n(∂p) - 1| ≤ B ε̄_n (a₀/a_n)²`,

with `ε̄_n = (log ĝ_n⁻²) δ̄_n` (`AdmissibleConstants.cascadeBackgroundThreshold`).  The Core's bound
is `K_b ε̄_j (a₀/a_j)²` in the layer `j` (`prop:history-regular`(ii); without large-field regions
`Ω_j` is the torus for `j ≤ n`, so every plaquette lies in the layer `n`); [WL] quotes the smaller
`2 B₃ ε_n L^{-2n}` of `lem:old-tests`(ii).  The background at a field of the support is minimal
(`CoreTerm.IsDensityTerm.background_isMinimal`), so that `lem:critical-regular` with the regularity
of the data (`prop:history-regular`(i)) gives the bound `B_lc δ̄_n (a₀/a_n)²` as well. -/
theorem exists_plaq_backgroundConfig_le [NeZero L] (PC : ParameterConstants L) :
    ∃ B γ₁ : ℝ, 0 < γ₁ ∧
      ∀ (tube : Tube PC.toTubeClass) (K : ℕ) (R : PC.ChainRun G tube K) (S : PC.TubeSetting)
        (hS : S.tube = tube ∧ S.K = K),
      S.tube.gbar ≤ γ₁ →
      S.tube.IsHistory S.K S.k R.x →
      (∀ j < S.k, (R.runData ⟨S, hS⟩).IsStepNumbers (S.parameterSystem R.x).coupling j) →
      (∀ j < S.k, historyCoeff R.β R.x j = 0) →
      ∀ (n : ℕ) (hn : n ≤ S.k), 1 ≤ n →
      ∀ i, ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).label.NoLargeFields →
      ∀ y, ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).integrand y ≠ 0 →
      ∀ x μ ν, μ ≠ ν →
        hs (((plaq (((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).backgroundConfig
            y) μ ν x : GLN) : Mat) - 1) ≤
          B * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n *
            (S.cubeSystem.toScales.spacing 0 / S.cubeSystem.toScales.spacing n) ^ 2 := by
  sorry

/-- **The current of the backgrounds of the run** (`sorry`; Core `lem:critical-current`, as in
`prop:chain-membership`; [WL] `sec:carried-complex`(b)): for the constants `PC` there are a number
`C ≥ 0` and a bound `γ₂ > 0` such that on the run of every chain run along a flow with `ḡ ≤ γ₂`,
at every step `1 ≤ n ≤ k`, on every term of `ϱ^h_n` without large-field regions and at every field
of its support, the current of the background at the fine spacing `a₀` satisfies

`a_n³ |J_n(b)| ≤ C ε̄_n`

at every bond `b` of the torus.  Core `lem:critical-current` gives `|J(U)(b)| ≤ C_J ε_p a_j^{-3}`
for a critical configuration whose plaquettes are at most `ε_p (a₀/a_j)²`, in the layer `j` of the
bond; the background at a field of the support is minimal, hence critical, and its plaquettes are
those of `exists_plaq_backgroundConfig_le`, all in the layer `n`.  [WL] writes `C_J K_b ε̄_n`. -/
theorem exists_current_backgroundConfig_le [NeZero L] (PC : ParameterConstants L) :
    ∃ C γ₂ : ℝ, 0 ≤ C ∧ 0 < γ₂ ∧
      ∀ (tube : Tube PC.toTubeClass) (K : ℕ) (R : PC.ChainRun G tube K) (S : PC.TubeSetting)
        (hS : S.tube = tube ∧ S.K = K),
      S.tube.gbar ≤ γ₂ →
      S.tube.IsHistory S.K S.k R.x →
      (∀ j < S.k, (R.runData ⟨S, hS⟩).IsStepNumbers (S.parameterSystem R.x).coupling j) →
      (∀ j < S.k, historyCoeff R.β R.x j = 0) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ S.k), 1 ≤ n →
      ∀ i, ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).label.NoLargeFields →
      ∀ y, ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).integrand y ≠ 0 →
      ∀ b : Fin 4 × Site S.cubeSystem.size,
        S.cubeSystem.toScales.spacing n ^ 3 *
            ‖current (S.cubeSystem.toScales.spacing 0 : ℂ) hG
              (((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).backgroundConfig y)
              b.1 b.2‖ ≤
          C * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n := by
  sorry

/-! ### The background pair in its own set -/

/-- **The background with its current lies in its own set `𝒮_n(U_n)`** ([WL]
`sec:carried-complex`(b), its last sentence: "for `γ` small the pair of `U_{k+1}` and its current
`J_{k+1}` is a point of `𝒮_{k+1}(U_{k+1})`"): for the constants `PC`, the constants
`c_𝖿, c_F > 0` of the radius `𝖺_n` and of the plaquettes, and every Hölder exponent `β_d`, there
is a bound `γ₀ > 0` such that on the run of every chain run along a flow with `ḡ ≤ γ₀`, at every
step `1 ≤ n ≤ k`, on every term of `ϱ^h_n` without large-field regions and at every field of its
support, the pair of the background `U_n` with its current lies in `𝒮_n(U_n)` on the whole
torus, with the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})`.

The current is taken at the fine spacing `a₀` of the scales of the run, the units in which
`stepNbhd` measures the second entry and in which the dressed loops of the run evaluate their
insertions (`IsEnsembleDressedAt`): with `CoreTerm.ofCurrent_mem_stepNbhdPoints` it puts the pair
of the clause `ofCurrent_mem_stepSpace` of `DressedLoopForm.IsDressed` among the pairs of
`stepNbhdPoints`, on the terms without large-field regions.  [WL] works on the term without
large-field regions (`sec:carried-complex`).

The proof: the plaquettes are at most `B ε̄_n (a₀/a_n)²` (`exists_plaq_backgroundConfig_le`) and
`a_n³ |J_n| ≤ C ε̄_n` (`exists_current_backgroundConfig_le`), and `ε̄_n` is small against `𝖺_n`
for small couplings (`eventually_couplingThreshold_lt_stepRadius`); then `ofCurrent_mem_stepNbhd`
(with `α = 0`, `K = 0`, `ψ = 0`).  The constants are those of [WL] `app:constants`, with the
conditions of its stage 0 on the exponents (`ConstructionExponents.IsStageZero`).  Among them is
[WL]'s `p₀ + 3r < q₀`, which implies the Core's `q₀ > p₀ + r_F + 1`, `r_F = r log 4 / log L` (the
proof of `prop:chain-membership`(i), applying `prop:membership-background`;
`p₀_add_cascadeExponent_add_one_lt_q₀`), under which `ε̄_n / α_{0,n} → 0`: the bounds are in terms
of `ε̄_n = (log ĝ_n⁻²) δ̄_n`, the threshold `ĝ_n (log ĝ_n⁻²)^{p₀ + r_F + 1}` up to a constant, and
not of `ε_n` only. -/
theorem exists_ofCurrent_mem_stepNbhd [NeZero L] (PC : ParameterConstants L)
    (hPC : PC.toConstructionExponents.IsStageZero) {cf cF : ℝ} (hcf : 0 < cf) (hcF : 0 < cF)
    (βd : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (tube : Tube PC.toTubeClass) (K : ℕ) (R : PC.ChainRun G tube K) (S : PC.TubeSetting)
        (hS : S.tube = tube ∧ S.K = K),
      S.tube.gbar ≤ γ₀ →
      S.tube.IsHistory S.K S.k R.x →
      (∀ j < S.k, (R.runData ⟨S, hS⟩).IsStepNumbers (S.parameterSystem R.x).coupling j) →
      (∀ j < S.k, historyCoeff R.β R.x j = 0) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ S.k), 1 ≤ n →
      ∀ i, ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).label.NoLargeFields →
      ∀ y, ((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).integrand y ≠ 0 →
        PairOn.ofCurrent (S.cubeSystem.toScales.spacing 0 : ℂ) hG univ
            (((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).backgroundConfig y) ∈
          stepNbhd G S.cubeSystem.toScales βd cF n
            (stepRadius cf ((S.parameterSystem R.x).α₀ n) ((S.parameterSystem R.x).α₁ n))
            (((S.historyDensity (R.runData ⟨S, hS⟩) R.β R.x n hn).term i).backgroundConfig y)
            univ := by
  obtain ⟨B, γ₁, hγ₁, hplaq⟩ := exists_plaq_backgroundConfig_le (G := G) PC
  obtain ⟨C, γ₂, hC, hγ₂, hcur⟩ := exists_current_backgroundConfig_le (G := G) PC
  -- the exponents: `p₀ + r_F + 1 < q₀ ≤ q₁`
  have hq₀ := PC.p₀_add_cascadeExponent_add_one_lt_q₀ hPC
  have hq₁ := hq₀.trans_le hPC.q₀_le_q₁
  -- for small couplings `B ε̄ < c_F 𝖺` and `C ε̄ < 𝖺`
  set c := PC.admissibleConstants.cascadeCoeff L * PC.A₀
  obtain ⟨γ₃, hγ₃, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_couplingThreshold_lt_stepRadius (B * c) (mul_pos hcF hcf) PC.Cα₀_pos PC.Cα₁_pos
      hq₀ hq₁).and
      (eventually_couplingThreshold_lt_stepRadius (C * c) hcf PC.Cα₀_pos PC.Cα₁_pos hq₀ hq₁))
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun tube K R S hS hg hx hnum hflow
    hG n hn h1 i hi y hy ↦ ?_⟩
  have hg₁ : S.tube.gbar ≤ γ₁ := hg.trans (min_le_left _ _)
  have hg₂ : S.tube.gbar ≤ γ₂ := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ : S.tube.gbar ≤ γ₃ := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hP, hJ⟩ := hsmall ⟨S.ref_pos n, (S.tube.ref_le_gbar (S.K - n)).trans hg₃⟩
  set ε := PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n
  have hεc : ε = couplingThreshold c (PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1)
      (S.ref n) :=
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (S.ref_pos n)
      (S.ref_lt_one n)
  rw [← mul_couplingThreshold, ← hεc] at hP hJ
  set a := stepRadius cf ((S.parameterSystem R.x).α₀ n) ((S.parameterSystem R.x).α₁ n)
  have hr : 0 < (S.cubeSystem.toScales.spacing 0 / S.cubeSystem.toScales.spacing n) ^ 2 :=
    pow_pos (div_pos (S.cubeSystem.toScales.spacing_pos 0) (S.cubeSystem.toScales.spacing_pos n)) 2
  have hε : 0 ≤ ε := (PC.admissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) PC.three_le_L) (S.ref_pos n) (S.ref_lt_one n)).le
  refine ofCurrent_mem_stepNbhd (by simp) hG
    (CoreTerm.isGField_backgroundConfig _ y)
    (stepRadius_pos hcf ((S.parameterSystem R.x).α₀_pos n hn) ((S.parameterSystem R.x).α₁_pos n hn))
    (fun x μ ν hμν _ ↦ ?_) (mul_nonneg hC hε) hJ
    (fun b _ ↦ hcur tube K R S hS hg₂ hx hnum hflow hG n hn h1 i hi y hy b)
  refine (hplaq tube K R S hS hg₁ hx hnum hflow n hn h1 i hi y hy x μ ν hμν).trans_lt ?_
  have hP' : B * ε < cF * a := by
    change B * ε < stepRadius (cF * cf) ((S.parameterSystem R.x).α₀ n)
      ((S.parameterSystem R.x).α₁ n) at hP
    rwa [show stepRadius (cF * cf) _ _ = cF * a by simp only [a, stepRadius]; ring] at hP
  exact mul_lt_mul_of_pos_right hP' hr

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean

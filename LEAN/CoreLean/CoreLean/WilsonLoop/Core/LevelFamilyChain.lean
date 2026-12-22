import CoreLean.ZoneFull
import CoreLean.WilsonLoop.Core.ChainOldActionMeasurable
import CoreLean.WilsonLoop.Core.ChainRegularLevel
import CoreLean.WilsonLoop.Core.ChainRegularPairs
import CoreLean.WilsonLoop.Core.DeterminantPolymerTerms
import CoreLean.WilsonLoop.Core.FluctuationIntegralTheorem
import CoreLean.WilsonLoop.Core.JacobianDomainTerms
import CoreLean.WilsonLoop.Core.JacobianLevelPassage
import CoreLean.WilsonLoop.Core.LevelCubeSystem
import CoreLean.WilsonLoop.Core.LevelMinimalOrbit
import CoreLean.WilsonLoop.Core.LevelRegularFamily
import CoreLean.WilsonLoop.Core.LogNormalisation
import CoreLean.WilsonLoop.Core.PairQuadAdmissible
import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
import CoreLean.WilsonLoop.Core.RegularTermsAdd
import CoreLean.WilsonLoop.Core.StepMomentDilation

/-!
# The families of the levels along the chain — `lem:infinite-volume`(ii)

The first family of the step `j + 1` is `𝐄^{(j+1)} = 𝐄^{(j+1)}_0 + 𝐄^{(j+1)}_fl` ([WL]
`eq:beta-split`, Core `eq:step-family`), with the family of order zero `𝐄_0 = (𝖤^d + 𝖹)/N_X`, whose
total at the minimal configurations is `log Z^{(j)}` ([WL] `lem:zero-coupling-family`), and the
family `𝐄_fl = 𝖤/N_X` of the fluctuation integral, whose total is the logarithm of that integral
(Core `thm:fluctuation-integral`, `eq:step-torus-identity`).  Core `thm:small-field-step` says that
these are families of regular terms with constants which depend on neither the step nor the torus,
and [WL] `lem:infinite-volume`(ii) that the families of two tori of the chain `𝔗_∞` agree on the
domains which are small in the smaller torus, because the earlier steps are made on both tori with
the same couplings and the same coefficients `β_1, β_2, …`.

This file states both together as one sorried theorem, for all the levels `j + 1 ≤ n + 1` of the
tori of the chain for a step `n + 1`, with one choice of the numbers of the families before the
regime and one of their constants in it.  The statements for the two parts are its projections:
`exists_localRegularTerms_normalisationFamily_chain` (`Core/LevelOrderZeroFamily.lean`) for `𝐄_0`,
and `exists_regularTerms_fluctFunctional_chain` (`Core/FluctuationFamilyChain.lean`) for `𝐄_fl` at
the last level.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_level_chain` (sorried): along the
  chain and at every level, the families of order zero and the families of the fluctuation integral
  are regular with common constants, give the two parts of the step functional, and agree on the
  small domains.
* `ZeroCouplingSetting.HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional`: families of
  the two parts of a level along the chain, with the same numbers, give families of its whole step
  functional, the sums of the two ([WL] `eq:beta-split`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_levelStepFunctional_chain`: hence the
  same for the whole first families and the step functionals of the levels.

## Implementation notes

* **One statement for the two parts and all levels.**  The potentials of the step `j + 1` contain
  the whole families `𝐄^{(i)}` of the earlier levels (Core `def:old-terms`), so the proof for the
  part `𝐄_fl` needs both parts of the old families, in one pair setting and with one choice of the
  constants (`HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional`).  Two theorems which
  each choose their own cannot be combined.  And families of regular terms are not transported
  between the units of two steps (`def:regular-terms` is stated in the units of a sequence of
  domains), so the old families are needed on the tori of the one chain of the step `n + 1`: hence
  every level `j`, as the family of order zero has it.  The Core states `thm:small-field-step` in
  this way, at every `n < k` for the spacings `a_0, …, a_k` of a torus.
* **What it says beyond its two projections**: the numbers `K` and the constants `α` are the same
  for both parts, and the part `𝐄_fl` is given at every level and not at the last one only.  Both
  are in Core `thm:small-field-step`, whose numbers `κ` and `M ≥ M''(κ, B_r)` are any large ones and
  whose constants `(ᾱ₀, ᾱ₁, E₀)` depend on `κ`, `M`, `B_r`, `L` and `G` only.
* **The order of the choices** is that of the Core: `K` (with `κ`) before the regime, that is,
  before `M = L^e`; then `α`, and after it the bounds `γ`, `C` of the couplings and thresholds, all
  of them before the step `n`, the torus `𝕋_m`, the level `j` and `ϑ`, `g`, `β`.
* **The coefficients** are a sequence `β` of which the statement assumes, at the level `j + 1`, that
  `β_{i+1}` is the limit of the moments of the step `i + 1` for `i < j`.  At `j = 0` nothing is
  assumed: the first step has no old terms (`torusOldAction_zero`) and reads no coefficient.

## What is owed

The part `𝐄_0` uses the results listed in the proof below.  Upstream has proved the agreement of its
terms under grid maps (Core `lem:pair-terms`(iii), `PairTerms.pair_terms_iii`) and
`lem:minimal-sums` (`minimal_sums_complete`) in its own setting `PairTerms.Setting`; what remains is
the dictionary from that setting to the pair settings of the levels (`levelPairSetting`), and the
assembly of the terms into one family.  The part `𝐄_fl` is an induction on the level `j`, and needs

* Core `prop:localised-action` (the potentials `𝐕(Y; A)` of the step and their transport by grid
  maps; upstream has (i), `localised_action_i`) and `thm:fluctuation-integral`(ii) at the pairs of
  the spaces `𝔘^c_{j+1}`; the theorem for abstract data is
  `IsFluctuationIntegralSetting.fluctuation_integral`;
* Core `prop:activity-locality`, the transport of the activities and of `𝖤(X)` by grid maps, from
  which `thm:small-field-step`(ii) and with it the agreement and the covariance
  `def:regular-terms`(v), (vi) follow;
* the covariance of the sum, `def:regular-terms`(iv), which the Core proves in
  `thm:small-field-step`(i) through the density of the averages of the fluctuation field;
* **an induction hypothesis stronger than the statement**: `IsFamilyOf` gives the function of a
  level near `B = 0`, on a neighbourhood which may depend on the torus, and that is all that the
  moments read; `IsNormalisationFamily` has its own `ε` on each torus in the same way. The step
  reads the old functionals at the averages of `U_j(A)` for all the fluctuations `A` with `g_j
  ‖A(b)‖ < ϑ_j` (`torusOldAction`, `torusExponent`), so the induction has to carry the identity
  `eq:step-torus-identity` on a set which does not shrink with the torus or the depth, as the Core
  states it (`thm:small-field-step`(iii), at regular data). The set is that of the regular minimal
  configurations of the level, `chainRegularLevel n m ρ (j + 1)`, with one constant `ρ` for all the
  levels. It closes under the induction: `U_j(A)` is regular at the level `j` with the constant
  `ρ/L² + C ϑ_j`, `C` independent of the depth, which is at most `ρ` for small thresholds
  (`eventually_mapsTo_chainRegularLevel`), and the minimal configurations of its averages at the
  levels `1 ≤ i ≤ j` are regular with the same `ρ`
  (`exists_chainAverageMinimiser_mem_chainRegularLevel`). The pairs of these configurations lie in
  the pair spaces for `ρ` small against `α₀`
  (`eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel`). A bound of the data `e^{iB}` of
  the level does not close in this way: the data of the level below are `e^{iB'}` up to a gauge
  transformation with `‖B'‖_∞ ≤ C ϑ_j + C' ‖B‖_∞`, and nothing makes `C'` less than `1`. Near `B =
  0` the configurations `U_{j+1}(e^{iB})` are in the set
  (`eventually_mem_chainRegularLevel_expChart`), so the identity on the set gives the statement; the
  Core's identity is one of exponentials, whose logarithms agree near `B = 0` up to one constant by
  continuity.

The change of units is proved: the step functionals, the old actions and the moments of the earlier
levels on the tori of the step `n + 1` are those of their own chains
(`Core/StepMomentDilation.lean`).

## References

* [WL] `lem:infinite-volume`(ii), `lem:zero-coupling-family`, `eq:zero-coupling-family`,
  `eq:beta-split`, `eq:beta-definition`.
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `def:old-terms`, `lem:pair-terms`(ii), (iii),
  `prop:localised-action`, `thm:fluctuation-integral`, `prop:activity-locality`,
  `thm:small-field-step`, `def:reference-coefficient`, `eq:small-domain-agreement`.
-/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The whole first families of a level along the chain, from their two parts** ([WL]
`eq:beta-split`, Core `eq:step-family`): if families along the chain give the normalisations
`Z^{(j)}` of the level `j + 1` at the minimal configurations, with the numbers `K` and the constants
`α` (`HasNormalisationFamilyChain`, the families `𝐄_0` of order zero), and families along the chain
with the same numbers and constants `α'` give the logarithms of the fluctuation integrals of the
level (`HasFamilyChain`, the families `𝐄_fl`), then the sums `𝐄 = 𝐄_0 + 𝐄_fl` are families along
the chain which give the step functionals of the level (`levelStepFunctional`), with the numbers `K`
and the constants `α.add α'`. -/
theorem HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α α' : RegularFamilyConstants}
    {n : ℕ} {j : Fin (n + 1)} {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    (h₀ : P.HasNormalisationFamilyChain K α j)
    (hfl : P.HasFamilyChain K α' j fun m ↦ P.levelFluctFunctional g β χ n m j) :
    P.HasFamilyChain K (α.add α') j fun m ↦ P.levelStepFunctional g β χ n m j := by
  simp only [levelStepFunctional_eq_add]
  exact h₀.hasFamilyChain_levelFunction.add hfl

/-- **The families of the levels along the chain** ([WL] `lem:infinite-volume`(ii) for the two parts
of the first family, `eq:beta-split`; Core `thm:small-field-step`(i)–(iii), with
`lem:pair-terms`(iii); [WL] `lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`):
for `L` odd and at least `49` and `𝔤` simple there are good derived constants `P₀`, admissible
numbers `A` of a pair setting for them and a rate `κ` (`RegularFamilyNumbers`), such that in the
regime there are constants `α₀, α₁, E₀ > 0` (`RegularFamilyConstants`) with the following two
properties.

* **The families of order zero.**  When the block size `L^e` is above the threshold of the numbers,
  for every torus `𝕋_m` of the chain which admits the step `n + 1` and every level `j + 1 ≤ n + 1`
  there are on the tori `𝕋_m, 𝕋_{m+1}, …` families with the properties of `def:regular-terms` other
  than the covariance of the sum (`LocalRegularTerms`), which give the normalisations `Z^{(j)}` at
  the minimal configurations (`IsNormalisationFamily`) and agree on the small domains
  (`HasNormalisationFamilyChain`).  This is `exists_localRegularTerms_normalisationFamily_chain`,
  whose docstring has the details.
* **The families of the fluctuation integral.**  There are `γ > 0` and `C > 0` such that, for
  couplings `g` and thresholds `ϑ` of a small step (`IsStepRegime γ C`), for every step `n + 1` and
  every level `j + 1 ≤ n + 1`, if `β_{i+1}` is the limit of the moments of the first family of the
  step `i + 1` for `i < j`, then the functions `B ↦ log ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` of the
  level on the tori of the chain for the step `n + 1` (`levelFluctFunctional`) are given by families
  of regular terms, with the same numbers and constants, which agree on the small domains
  (`HasFamilyChain`).  At `j = n` this is `exists_regularTerms_fluctFunctional_chain`.

The numbers are chosen before the regime, the constants `α` in it and before `γ` and `C`, and none
of them depends on `n`, `m`, `j`, `ϑ`, `g` or `β`: Core `thm:small-field-step` has `κ ≥ κ₃` and
`B_r` first, then the power `M ≥ M''(κ, B_r)` of `L`, then `(ᾱ₀, ᾱ₁, E₀)`, which are functions of
these, and then the bound of `ε^f`.  The one `E₀` bounds both parts; it may be larger than the
Core's, which bounds the whole family.

The potentials of the step contain the counterterms `β_i A(U)` of the earlier steps, `i ≤ j`.  They
are local with bounds uniform in the torus only when `β_i` removes the marginal part of `𝐄^{(i)}`:
Core `thm:small-field-step` asks that `β_i` be a coefficient of `𝐄^{(i)}` with a reference length
(`def:reference-coefficient`), and in infinite volume these are the limits of the moments ([WL]
`lem:infinite-volume`(i)).  The limits are taken along the chains of the steps `i + 1`, and are
those along the chain of the step `n + 1` (`tendsto_levelStepMoment`).

What is missing is Core `prop:activity-locality` and `thm:small-field-step`(ii); see the module
documentation, also for the induction on the level. -/
theorem exists_regularTerms_level_chain [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants,
        (∀ (n : ℕ) (j : Fin (n + 1)), P.HasNormalisationFamilyChain K α j) ∧
        ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ, IsStepRegime γ C ϑ g →
          ∀ (n : ℕ) (j : Fin (n + 1)),
            P.HasLimitCoefficients ϑ g β j →
              P.HasFamilyChain K α j fun m ↦ P.levelFluctFunctional g β (stepCutoff ϑ) n m j := by
  -- ### The families of order zero
  -- the input for choosing the numbers `A` with `m_c` large: pair settings of every size `m_c`
  -- with a chart at the trivial pair on the tori of the chain
  have _ := @exists_good_eventually_pairSetting_zoneChart
  -- the constant and the terms `𝗓_c` of the family: `log Z^{(j)}` splits into
  -- `3dN_c log L + Σ_c 𝗓_c + (N/2) log(2π/γ) - ½ tr log(Γ/γ)`, and `𝗓_c` at the complex
  -- configurations near the real ones is local, bounded, holomorphic, gauge invariant,
  -- `e^{-𝗓_c} = det (I + E_c)`, and the real `𝗓_c` at the real ones
  have _ := @ZeroCouplingSetting.log_levelNormalisation_eq
  have _ := @ZeroCouplingSetting.log_levelNormalisation_eq_sub_trace
  have _ := @IsNearTrivialWith.isJacobianGauge
  have _ := @IsRealNearTrivial.exists_isJacobianGauge
  have _ := @norm_jacobianTerm_le
  have _ := @IsJacobianGauge.exp_neg_jacobianTerm
  have _ := @jacobianTerm_congr_config
  have _ := @exists_differentiableOn_jacobianTerm_moveC
  have _ := @jacobianTerm_gauge
  have _ := @IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm
  -- the determinant terms `𝖤^d(X)` of the family of order zero (Core `lem:determinant-polymers`):
  -- (iii), the sum `-½ tr log(Γ/γ_r)` of `log Z^{(j)}` as a sum over the polymers, and (ii), the
  -- bound which gives the clause `bound` of the regular terms
  have _ := @IsLogWalks.sum_domains_determinantPolymerTerm_of_isLogOn
  have _ := @IsLogWalks.norm_determinantPolymerTerm_le
  -- the determinant terms at the pairs (Core `lem:space-admissible`, `lem:pair-terms`(ii)): the
  -- quadruple `q₁` of a pair of `𝔓_X` and forms of its second entry (which exist with `K` a
  -- `2`-form) is admissible on `X⁻`, as are the `q_t` (`q_1 = q₁`), and `𝖤^d(X)` at `q₁` does not
  -- depend on the forms; `𝔓_X` contains the space and is gauge invariant, and a function of the
  -- polymers which reads the second entry at the interior bonds only gives a family of terms with
  -- `def:regular-terms`(vii)
  have _ := @IsPairSpaceRep.exists_isPairSpaceFormsRep
  have _ := @admissible_pairQuad
  have _ := @IsWalkStep.toSpaceAdmissibleSetting
  have _ := @admissible_qXT_pairQuad
  have _ := @admissible_pairQuadMix
  have _ := @IsPairSpaceConfigRep.pairQuadMix_one
  have _ := @WalkTermFamily.IsPairFunction.determinantPolymerTerm_pairQuad_eq
  have _ := @CubeGrid.innerSites_cast_subset
  have _ := @pairSpace_subset_pairConditionsSet
  have _ := @PairOn.gauge_mem_pairConditionsSet
  have _ := @CubeSystem.domainTerm_eq_of_interior
  -- the Jacobian terms `𝖹(X) = Σ_{c : X_c = X} 𝗓_c` of the family of order zero (Core
  -- `lem:pair-terms`, `eq:jacobian-polymer`): the bound `22 d (M + 1)⁴` and the vanishing unless
  -- `d(X) ≤ 15` of (ii), the locality, the gauge invariance, the holomorphy at the configuration,
  -- and `Σ_X 𝖹(X) = Σ_c 𝗓_c`
  have _ := @sum_domains_jacobianPolymerTerm
  have _ := @norm_jacobianPolymerTerm_le
  have _ := @jacobianPolymerTerm_eq_zero_of_lt
  have _ := @jacobianPolymerTerm_gauge
  have _ := @jacobianPolymerTerm_congr_config
  have _ := @differentiableOn_jacobianPolymerTerm_moveC
  -- the terms `𝖹(X; U) = 𝖹(X; M^n(U))` of the fine configurations (Core `lem:pair-terms`(i), (ii)):
  -- the bound, the sum, the gauge invariance, and the holomorphy at a fixed real part on the
  -- representatives of the pairs of the space of `X`, from the passage of the pairs of the space of
  -- `X_c` to the hypotheses of `lem:jacobian-factor` at `c`
  have _ := @CubeSystem.norm_jacobianLevelTerm_le
  have _ := @CubeSystem.sum_domains_jacobianLevelTerm
  have _ := @CubeSystem.jacobianLevelTerm_gauge
  have _ := @CubeSystem.jacobianLevelTerm_congr
  have _ := @CubeSystem.exists_differentiableOn_jacobianLevelTerm_moveC
  -- the terms `𝖹(X; q)` of the pairs on `X` (`lem:pair-terms`(ii)): they read the pair on the bonds
  -- of `X` only, and are invariant under the gauge transformations of the sites of `X`
  have _ := @CubeSystem.jacobianPairTerm_gauge
  have _ := @CubeSystem.jacobianPairTerm_eq_of_eqOnBondsIn
  have _ := @CubeSystem.jacobianPairTerm_restrict
  have _ := @CubeSystem.norm_jacobianPairTerm_le
  have _ := @CubeSystem.jacobianPairTerm_eq_zero_of_lt
  -- the cube system of the level (`def:parameters`, `def:grids`), and its dictionary with the
  -- domains of the level: the domains of `𝐃_{j+1}` are the empty or connected unions of cubes of
  -- its grid `π_{j+1}`, with the same linear size (`def:localisation`(i), (iii), (iv))
  have _ := @PairSettingNumbers.two_le_of_blockThreshold_le
  have _ := @ZeroCouplingSetting.levelCubeSystem
  have _ := @ZeroCouplingSetting.isLocDomain_levelSeqDom_iff
  have _ := @ZeroCouplingSetting.linearSize_levelSeqDom
  -- the pairs of upstream's `𝔘^c_{j+1}(X')` on a domain `X'` of the level are pairs of
  -- `IsPairSpaceConfigRep` on the fine sites of `X'` (`def:pair-space`(i), (ii) and the plaquettes
  -- of (iii)), for `e^{20 L M B_r α₀} - 1 ≤ r_G`: the hypotheses of the Jacobian terms above
  have _ := @exists_isPairSpaceConfigRep_of_mem_pairSpace
  -- the Jacobian terms `𝖹` of the level as a family of terms of upstream on its sequence of
  -- domains (`lem:pair-terms`(i), (ii) for `def:regular-terms`(i)–(iii), (vii)): the bound, the
  -- gauge invariance, the independence of the second entry, and the holomorphy, at a fixed real
  -- part and on the pairs of upstream's space under the strict `eq:space-admissible`
  have _ := @ZeroCouplingSetting.levelJacobianTerms
  have _ := @CubeSystem.norm_jacobianDomainTerm_le_mul_exp
  have _ := @CubeSystem.jacobianDomainTerm_gaugePair
  have _ := @CubeSystem.jacobianDomainTerm_eq_of_fst_eq
  have _ := @CubeSystem.exists_differentiableOn_jacobianDomainTerm
  have _ := @CubeSystem.holomorphicOnPairs_jacobianDomainTerm
  -- ### The families of the fluctuation integral
  -- Core `thm:fluctuation-integral` for abstract data: (i), the bound (iii), and the logarithm of
  -- the integral as the sum of the `𝖤(X)`
  have _ := @IsFluctuationIntegralSetting.fluctuation_integral.{0, 0}
  -- the change of units: on the tori of the chain of the step `n + 1` the steps `i + 1 ≤ j` have
  -- the step functionals and the old actions of their own chains, hence the limits `β_{i+1}`, which
  -- the counterterms `β_{i+1} A(U)` of the potentials need there
  have _ := @levelStepFunctional_eq_comp
  have _ := @torusOldAction_chainScales_cast
  have _ := @tendsto_levelStepMoment
  -- the marginal part of the family of the level `i + 1` less its counterterm `β_{i+1} A(U)`: the
  -- distance of its moment on a torus of the step `n + 1` to `β_{i+1}`; the same for the
  -- fluctuation part, when the parts of [WL] `eq:beta-split` are bounded one by one
  have _ := @abs_levelStepMoment_sub_le
  have _ := @tendsto_levelFluctMoment
  have _ := @abs_levelFluctMoment_sub_le
  -- the whole old family of a level is the sum of its two parts, with one choice of the constants:
  -- it gives the step functional of the level, the total which the old action reads
  have _ := @HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional
  -- the set of the induction on the level: the regular minimal configurations with one constant for
  -- all the levels are kept by the moves of small fluctuations, and by passing to the minimal
  -- configurations of the averages at the lower levels, at which the old action is read
  have _ := @eventually_mapsTo_chainRegularLevel
  have _ := @exists_chainAverageMinimiser_mem_chainRegularLevel
  -- the pairs of the configurations of the set lie in the pair spaces (`lem:critical-membership`)
  have _ := @eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel
  sorry

/-- **Along the chain, the whole first families of the levels are regular, give the step functionals
and agree on the small domains** ([WL] `lem:infinite-volume`(ii) for `𝐄^{(j+1)}`; Core
`thm:small-field-step`(i)–(iii)): with the hypotheses, the order of the choices and the coefficients
of `exists_regularTerms_level_chain`, the step functionals
`B ↦ log Z^{(j)}(U_{j+1}(e^{iB})) + log ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` of every level
`j + 1 ≤ n + 1` on the tori of the chain for the step `n + 1` (`levelStepFunctional`), whose moments
define the coefficients `β_{j+1}`, are given by families of regular terms which agree on the small
domains (`HasFamilyChain`).  The families are the sums `𝐄 = 𝐄_0 + 𝐄_fl` of the two parts ([WL]
`eq:beta-split`, `HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional`), so the bound is
twice that of the parts. -/
theorem exists_regularTerms_levelStepFunctional_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ,
        IsStepRegime γ C ϑ g → ∀ (n : ℕ) (j : Fin (n + 1)),
          P.HasLimitCoefficients ϑ g β j →
            P.HasFamilyChain K α j fun m ↦ P.levelStepFunctional g β (stepCutoff ϑ) n m j := by
  obtain ⟨K, hB⟩ := exists_regularTerms_level_chain (G := G) hL h49 hsimple
  exact ⟨K, hB.mono fun P ⟨α, h₀, γ, hγ, C, hC, hfl⟩ ↦ ⟨α.add α, γ, hγ, C, hC,
    fun ϑ g β h n j hβ ↦ (h₀ n j).hasFamilyChain_levelStepFunctional (hfl ϑ g β h n j hβ)⟩⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop

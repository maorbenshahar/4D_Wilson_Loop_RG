import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
import CoreLean.WilsonLoop.Core.ZeroCouplingStep
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic

/-!
# `F_m(B) = log Z^{(n)}(U_{n+1}(e^{iB}))` is analytic at `B = 0`

The function `F_m` of `Core/ZeroCoupling.lean`, whose polarisation coefficients define the
coefficients `b_{n+1}` at zero coupling ([WL] `eq:beta-split`, `lem:zero-coupling-family`), is
analytic at `B = 0`, in the regime of the settings and on every torus of the chain which admits
the step.  This file proves it from three analytic inputs of the Core, stated here as named
theorems about the defined objects (the first two sorried, the third proved):

* the moved minimiser `U_{n+1}(e^{iB})` is analytic in `B` at `0` (Core `thm:background-field`(iii),
  `eq:moved-minimiser`: `U(B) = (e^{ia₀ℋ(𝔟_B)} U_0)^{w_B}`, `ℋ(𝔟_B)` and `w_B` holomorphic in `B`);
* the form `Γ = C^* Δ^{(n)} C` of the data of the step at a configuration is analytic in the
  configuration near the trivial one (Core `thm:unit-lattice`(iii) at the trivial background);
* the maps `L q_c` of the data of the step are analytic in the configuration near the trivial one
  (Core `lem:unit-average-bond`(i)): `DomainSeq.analyticAt_unitQcLie_config_stepData`
  (`Core/UnitConfigAnalytic.lean`), for every sequence of domains.

With them, the closed form of [WL] `lem:zero-coupling-family`,
`Z^{(n)}(U) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` (`gaussianNormalisation_eq`), which holds at
`U = U_{n+1}(e^{iB})` for `B` near `0` (`eventually_isRealUnitAverage_posDef_chainMinimiser`), is
a product of analytic functions of `B`: the determinants are analytic
(`AnalyticAt.linearMap_det`) and do not vanish, and the Gaussian integral of a positive definite
form is analytic in the form (`AnalyticAt.integral_exp_neg_div_two`); `Z^{(n)} > 0` there, so its
logarithm is analytic.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_chainMinimiser` (sorried): Core
  `thm:background-field`(iii) at the trivial base on the tori of the chain.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitRealForm_chainUnitData` (sorried),
  `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitQcLie_chainUnitData`: Core
  `thm:unit-lattice`(iii) and `lem:unit-average-bond`(i) along the analytic families of gauge
  fields through `1` on the tori of the chain.
* `CoreLean.WilsonLoop.analyticAt_chainNormalisation_chainMinimiser`: `B ↦ Z^{(n)}(U_{n+1}(e^{iB}))`
  is analytic at `0`.
* `CoreLean.WilsonLoop.analyticAt_zeroCouplingFunction`: **`F_m` is analytic at `0`**, and
  `contDiffAt_zeroCouplingFunction`: it is of class `C²` there, as the polarisation needs.

## Implementation notes

* **Real analyticity.**  The Core calls the functions of `B` holomorphic, on complex `B` with
  values in `𝔤^c`.  The function `F_m` is a real function of the unit fields `B` with values in
  `𝔤`, and the statements here are real analyticity at `0`, which the complex statements imply
  (restriction to the real points).  The configurations are read through their values on the
  positive bonds, as matrices with the operator norm (`Matrix.Norms.L2Operator`), as in the
  analyticity statements of the averages (`Config.analyticAt_blockAverage_apply`).
* **The families.**  The analyticity of the form and of the maps `L q_c` in the configuration is
  stated along analytic families of gauge fields (values in `G`), through `1` at the base point,
  as the Core states holomorphy on sets of pairs (`Core/PairFamilies.lean`): this is the notion
  which composes with `analyticAt_chainMinimiser`.  Core `thm:unit-lattice`(iii) states it at
  every background `U_{n+1}` of a step, for the configurations `e^{ia₀A'}U_{n+1}`, `A'` with
  values in `𝔤^c`; only the trivial background `U_{n+1} = 1` and real gauge fields are used here
  and stated.  The general statement, at every background of a step, is the one later work (the
  fluctuation integral at a non-trivial background) needs.

## References

* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
* Core, `thm:background-field`, `eq:moved-minimiser`, `def:polarisation`, `def:unit-form`,
  `thm:unit-lattice`(iii), `lem:unit-average-bond`(i), `thm:landau-operators`(i),
  `lem:unit-form-trivial`.
-/

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
include hconn

namespace ZeroCouplingSetting

/-! ### The analytic inputs of the Core -/

/-- **The moved minimiser `U_{n+1}(e^{iB})` is analytic in `B` at `0`** (Core,
`thm:background-field`(iii) at the trivial base `V_0 = 1`, `U_0 = 1`, `def:polarisation`:
`U(B) = (e^{ia₀ℋ(𝔟_B)} U_0)^{w_B}` with `ℋ(𝔟_B)` and `w_B` holomorphic in `B` on a polydisc, and
`U(B)` the configuration of `thm:minimiser` for `V_B = e^{iB}` which is in the axial gauge for
real `B`), in the regime, on every torus of the chain which admits the step `n + 1`: the values of
`U_{n+1}(e^{iB})` on the positive bonds are real analytic functions of the unit field `B` of
`T^{(n+1)}` at `0`.  Upstream's `CoreLean.RetainedVariational.retained_background_field` proves
`thm:background-field` on its reblocked sequence; the bridge to `DomainSeq.stepBackground` is owed.
-/
theorem analyticAt_chainMinimiser :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ σ w, AnalyticAt ℝ (fun B ↦ ((P.chainMinimiser n m B σ w : Mat))) 0 := by
  sorry

/-- **The form `Γ = C^* Δ^{(n)} C` of the step is analytic in the configuration near `1`** (Core,
`thm:unit-lattice`(iii) at the trivial background `U_{n+1} = 1`: the form `Δ^{(n)}` at the pair
`(e^{ia₀A'}U_{n+1}, 𝐉)` is holomorphic in `(A', 𝐉)`; with `𝐉 = J(U)`, and the projection `C` at
`V^{(n)} = M^n(U)`, holomorphic in `U` by `lem:unit-average-bond`(i)), in the regime, on every
torus of the chain which admits the step `n + 1`: along a family `U(p)` of gauge fields of the
torus whose values on the positive bonds are analytic at `p₀`, with `U(p₀) = 1`, the values
`Γ_{U(p)}(x)` of the form of the data of the step at `U(p)` (`chainUnitData`) on the functions
`x` on `𝖻^*(𝕋)` with values in `𝔤` are analytic at `p₀`.

The statement rests on two ingredients which the Core uses without stating them at this point:
the operators `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` of the old sequence exist at the trivial pair
(`thm:landau-operators`(i), through the proof of `lem:unit-form-trivial`), and the conditions of
the mean transports (`UnitFormData.HasMeanTransports`) hold at the pairs near the trivial one
(they are open conditions).  Upstream proves `thm:unit-lattice`(iii) as
`CoreLean.RetainedUnit.unit_lattice_iii` (`CoreLean/UnitLatticeIIIFinal.lean`), for the entries of
its operator `Γ` at the complex pairs of its `PairDomain`; the bridge from those entries to
`unitRealForm` of `chainUnitData` is owed. -/
theorem analyticAt_unitRealForm_chainUnitData :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E), (∀ p σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ x : (P.chainSets n m).starBonds → LieSpace G.lieInput_of_compactSpace,
          AnalyticAt ℝ (fun p ↦ unitRealForm G.lieInput_of_compactSpace (P.chainUnitData n m (U p))
            (P.chainSets n m).starBonds x) p₀ := by
  sorry

omit hconn in
/-- **The maps `L q_c` of `𝔤` of the step are analytic in the configuration near `1`** (Core,
`lem:unit-average-bond`(i): `F(B)(c)`, hence its linear part `L Q̃`, is holomorphic in the
configuration; `L q_c = L Q̃ ∘ δ_{b_0(c)}` at `V^{(n)} = M^n(U)`), in the regime, on every torus of
the chain which admits the step `n + 1`: along a family `U(p)` of gauge fields of the torus
whose values on the positive bonds are analytic at `p₀`, with `U(p₀) = 1`, the real linear maps
`L q_c` of `𝔤` (`unitQcLie`) at the average `V^{(n)}` of the data of the step at `U(p)` are analytic
at `p₀`, at every bond `c` of `𝖼(𝕋)`.

This is the case of the data of the step on the torus of the chain of
`DomainSeq.analyticAt_unitQcLie_config_stepData`, which holds for every sequence of domains: the
regime, the step, the values in `G` and `c ∈ 𝖼(𝕋)` are not needed; they are kept so that the
statement has the form of the other inputs of `analyticAt_chainNormalisation_chainMinimiser`. -/
theorem analyticAt_unitQcLie_chainUnitData :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E), (∀ p σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ c ∈ (P.chainSets n m).coarse, ∀ X : LieSpace G.lieInput_of_compactSpace,
          AnalyticAt ℝ (fun p ↦ unitQcLie G.lieInput_of_compactSpace P.r (P.chainScales n m).L
            (P.chainUnitData n m (U p)).config c X) p₀ :=
  Eventually.of_forall fun P n m _ _ _ _ _ _ _ h1 hU c _ X ↦
    (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
      le_rfl).analyticAt_unitQcLie_config_stepData le_rfl _ P.isLogRadius.pos
        P.isLogRadius.lt_one.le hU h1 c X

end ZeroCouplingSetting

/-! ### `Z^{(n)}(U_{n+1}(e^{iB}))` and its logarithm -/

/-- **`B ↦ Z^{(n)}(U_{n+1}(e^{iB}))` is analytic at `0`** ([WL] `lem:zero-coupling-family`), in
the regime, on every torus of the chain which admits the step `n + 1`: for `B` near `0`,
`Z^{(n)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` at `U_{n+1}(e^{iB})` (`gaussianNormalisation_eq`
in the real setting of `eventually_isRealUnitAverage_posDef_chainMinimiser`).  The determinants
are analytic in `B` (`AnalyticAt.linearMap_det` along the moved minimiser,
`ZeroCouplingSetting.analyticAt_unitQcLie_chainUnitData`,
`ZeroCouplingSetting.analyticAt_chainMinimiser`) and do not vanish at `0`, and the Gaussian
integral is analytic in the form, positive definite at `0`
(`AnalyticAt.integral_exp_neg_div_two`,
`ZeroCouplingSetting.analyticAt_unitRealForm_chainUnitData`). -/
theorem analyticAt_chainNormalisation_chainMinimiser :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        AnalyticAt ℝ (fun B ↦ P.chainNormalisation n m (P.chainMinimiser n m B)) 0 := by
  filter_upwards [ZeroCouplingSetting.analyticAt_chainMinimiser hconn,
    ZeroCouplingSetting.analyticAt_unitRealForm_chainUnitData hconn,
    ZeroCouplingSetting.analyticAt_unitQcLie_chainUnitData,
    eventually_isRealUnitAverage_posDef_chainMinimiser hconn] with P hU hΓ hq hR n m hm
  have h1 := P.chainMinimiser_zero hconn hm
  have hG : ∀ B σ w, P.chainMinimiser n m B σ w ∈ G.carrier := fun _ _ _ ↦
    DomainSeq.stepBackground_apply_mem ..
  have hR₀ := (hR n m hm).self_of_nhds
  -- the factor of the central bonds
  have hc : AnalyticAt ℝ (fun B ↦ centralFactor G.lieInput_of_compactSpace P.r
      (P.chainScales n m).L (P.chainUnitData n m (P.chainMinimiser n m B)).config
      (P.chainSets n m).coarse) 0 := by
    refine Finset.analyticAt_fun_prod _ fun c hc ↦ ?_
    have hne := hR₀.1.det_unitQcLie_ne_zero G.lieInput_of_compactSpace hc
    exact ((AnalyticAt.linearMap_det (hq n m hm _ 0 hG h1 (hU n m hm) c hc)).abs hne).inv
      (abs_ne_zero.2 hne)
  -- the Gaussian integral
  have hI := AnalyticAt.integral_exp_neg_div_two (hΓ n m hm _ 0 hG h1 (hU n m hm)) hR₀.2 volume
  refine (hc.mul hI).congr ?_
  filter_upwards [hR n m hm] with B hB
  rw [P.chainNormalisation_eq hB.1]
  rfl

/-- **`F_m` is analytic at `0`** ([WL] `lem:zero-coupling-family`, whose polarisation reads the
second derivatives of `F_m` at `0`), in the regime, on every torus of the chain which admits the
step `n + 1`: `B ↦ Z^{(n)}(U_{n+1}(e^{iB}))` is analytic at `0`
(`analyticAt_chainNormalisation_chainMinimiser`: the closed form
`Z^{(n)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` of `lem:zero-coupling-family` near `0`, with the
moved minimiser analytic in `B` (Core `thm:background-field`(iii)) and `Γ`, `L q_c` analytic along
the analytic families of gauge fields through `1` (Core `thm:unit-lattice`(iii),
`lem:unit-average-bond`(i))) and positive there
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`).  The source calls the functions of
`B` holomorphic; `ContDiffAt ℝ 2`, which the polarisation uses, follows
(`contDiffAt_zeroCouplingFunction`). -/
theorem analyticAt_zeroCouplingFunction :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → AnalyticAt ℝ (P.chainFunction n m) 0 := by
  filter_upwards [analyticAt_chainNormalisation_chainMinimiser hconn,
    eventually_pos_gaussianNormalisation_torusMovedMinimiser hconn] with P hZ hpos n m hm
  exact (analyticAt_log (hpos n m hm).self_of_nhds).comp
    (f := fun B ↦ P.chainNormalisation n m (P.chainMinimiser n m B)) (hZ n m hm)

/-- `F_m` is of class `C²` at `0`, in the regime, on every torus of the chain which admits the
step (`analyticAt_zeroCouplingFunction`): the hypothesis of the API of the polarisation
(`polarisation_eq_deriv_deriv`, `polarisationBeta_add`). -/
theorem contDiffAt_zeroCouplingFunction :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ContDiffAt ℝ 2 (P.chainFunction n m) 0 :=
  (analyticAt_zeroCouplingFunction hconn).mono fun _ h n m hm ↦ (h n m hm).contDiffAt

end CoreLean.WilsonLoop

import CoreLean.WilsonLoop.Core.CarriedFactor
import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# The integrand of a term is dominated by its tests — `Φ` along the construction

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "It is bounded")
needs the reduced integrand `Φ = F / χ_n(Ω_n)` of the given term (`CoreTerm.reducedIntegrand`) to
be bounded.  It is as soon as the integrand is dominated by the test function,
`|F| ≤ M χ_n(Ω_n)` (`CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`).  Domination,
`F =O[⊤] χ_n(Ω_n)` in the sense of `Asymptotics.IsBigO`, is the form of "`Φ` is bounded" which the
operations of the construction carry from one order to the next:

* the factor `F_{n+1} = exp(c A(φ_n, U_n))` of Core `thm:step-density` is bounded, the action of a
  gauge field on the finite torus being bounded (`CoreTerm.norm_historyFactor_le`), and so keeps
  the domination (`CoreTerm.isBigO_integrand_mulFactor`);
* the step `T`: a new term is dominated by the tests which a term of a fresh density carries
  (`CoreTerm.freshTest`), those of `χ_{n+1}(Ω_{n+1})` and, from the weight `ζ(Ω^c_{n+1})`
  (Core `def:step-weights`(i)), those of the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside
  `Ω_{n+1}` for the small and old components `X` (Core `lem:box-tests`;
  `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`).  It splits into a combinatorial part,
  that `ζ(Ω^c_{n+1})` is at most a constant times these tests
  (`HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`), and an analytic part, that
  the integrand is dominated by `χ_{n+1}(Ω_{n+1})` times any bound of `ζ(Ω^c_{n+1})`
  (`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le`, `sorry`);
* the operation `𝐑` (Core `def:r-operation`, `lem:box-tests`): a part of `𝐑` on a term dominated
  by these tests is dominated by its test function `χ_n(Ω'_n)`
  (`CoreTerm.isBigO_integrand_rOperationCoreTerm`, `sorry`).

## Main definitions

* `Label.freshTestCubes`, `Label.freshTestRegion`: the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}`, over
  the small and old components `X` of a label, which are not cubes of `χ_n(Ω_n)`, and their union
  (Core `lem:box-tests`).
* `CoreTerm.freshTest`: the tests `χ_n(Ω_n) χ_n(freshTestRegion)` which the integrand of a term of
  a fresh density carries (Core `lem:box-tests`).

## Main statements

* `CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`: `Φ` is bounded if `F =O[⊤] χ_n(Ω_n)`.
* `CoreTerm.norm_historyFactor_le`, `CoreTerm.isBigO_integrand_mulFactor`: the factor of a history
  is bounded and keeps the domination.
* `Label.densityTestRegion_step`: the region tested by `χ_{n+1}` after a step is `Ω_{n+1}`.
* `HistoryTests.exists_stepZeta_le_mul_regionTest`,
  `HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`: `ζ(Ω^c_{n+1})` carries the
  tests of the cubes which no admissible `𝖯` contains and which lie in `D₁` off `Ω_{n+1}`
  (Core `def:step-weights`(i), `lem:box-tests`); the geometric input,
  `Label.mem_refine_D₁_of_mem_freshTestCubes_step`, is `sorry`.
* `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le` (`sorry`, tentative),
  `CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`,
  `CoreTerm.isBigO_integrand_rOperationCoreTerm` (`sorry`, tentative).
* `Density.isBigO_integrand_term_rOperationMean_mulFactor_stepOpt`: the terms of `𝐑 F T ϱ` are
  dominated by their test functions, for step data with which the step carries a bounded factor.

## Implementation notes

The qualitative form of the tests of `lem:box-tests`, that the integrand vanishes where they do, is
`CoreTerm.HasBoxTests`, which the support of the new terms of `𝐑` needs
(`CoreTerm.HasHistorySupport.rOperationCoreTerm`); `Φ` bounded needs the quantitative form.  The
cubes of `X \ W_{n-1}^{∼4}` in `Ω_n` are tested by `χ_n(Ω_n)` and are left out of the second
factor, so that no cube is tested twice.

## References

* Core `lem:step-term`, `thm:step-density`, `def:step-weights`(i), `def:r-operation`,
  `lem:box-tests`, `prop:boundary-change`(i), `lem:change-terms`(i).
-/

open Asymptotics Filter Finset MeasureTheory

open scoped ENNReal

noncomputable section

/-- **A function dominated by `g`, times a bounded function, is dominated by `g`.** -/
theorem Asymptotics.IsBigO.mul_of_norm_le {α E : Type*} [SeminormedRing E] {l : Filter α}
    {f h : α → E} {g : α → ℝ} (hf : f =O[l] g) {B : ℝ} (hh : ∀ x, ‖h x‖ ≤ B) :
    (fun x ↦ f x * h x) =O[l] g :=
  (hf.mul (isBigO_of_le' (g := fun _ ↦ (1 : ℝ)) l fun x ↦ by simpa using hh x)).congr_right
    fun _ ↦ mul_one _

namespace CoreLean

namespace WilsonLoop

open CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-! ### The soft products over fewer cubes -/

section SoftProduct

variable {ι : Type*} [DecidableEq ι] {κ : ℝ} {t : ℝ≥0∞} {f : ι → ℝ≥0∞}

omit [DecidableEq ι] in
/-- **The product of the soft tests is antitone in the set of cubes**: its factors lie in
`[0, 1]`. -/
theorem softProduct_anti {s s' : Finset ι} (h : s ⊆ s') :
    softProduct κ t f s' ≤ softProduct κ t f s :=
  prod_le_prod_of_subset_of_le_one₀ h (fun _ _ ↦ softChi_nonneg κ _) fun _ _ _ ↦ softChi_le_one κ _

/-- **A term of `χ(s \ 𝖯) χ^c(𝖯)` is at most the product of the soft tests of the cubes of `s`
outside `𝖯`**, and so of any set `B` of them. -/
theorem softTerm_le_softProduct {s P B : Finset ι} (hB : B ⊆ s \ P) :
    softTerm κ t f s P ≤ softProduct κ t f B :=
  (mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ softChi_nonneg κ _)
    (prod_le_one₀ (fun _ _ ↦ sub_nonneg.2 (softChi_le_one κ _)) fun _ _ ↦
      sub_le_self _ (softChi_nonneg κ _))).trans (softProduct_anti hB)

end SoftProduct

/-! ### The region of the tests which a term of a fresh density carries -/

namespace Label

variable [NeZero N] (ℓ : Label C n)

/-- **The cubes of the tests of `lem:box-tests` outside `χ_n(Ω_n)`** (Core, `lem:box-tests`), for
the parameters `P` of the operation: the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` for the small and
old components `X` of the label, but for the cubes of the test function `χ_n(Ω_n)`
(`densityTestRegion`), so that no cube is tested twice.  For a label formed by a step these are the
cubes outside `Ω_n` (`densityTestRegion_step`), which carry the factors `χ̄(f_□/ε_n)` in
`ζ(Ω^c_n)`.  The difference is taken on the cubes: a cube of `X \ W_{n-1}^{∼4}` which meets the
region of `χ_n(Ω_n)` without lying in it is tested here. -/
def freshTestCubes (P : OperationParams) : Finset (C.s n ℓ.ord_le).Idx :=
  ((ℓ.smallOldComponents P).biUnion fun X ↦
    (C.s n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4)) \
      (C.s n ℓ.ord_le).inner ℓ.densityTestRegion

/-- **The region of the tests of `lem:box-tests` outside `χ_n(Ω_n)`** (Core, `lem:box-tests`): the
union of the cubes `freshTestCubes`. -/
def freshTestRegion (P : OperationParams) : Finset (Site C.size) :=
  (C.s n ℓ.ord_le).unionSites (ℓ.freshTestCubes P)

/-- The cubes of the region of the tests of `lem:box-tests` are the cubes `freshTestCubes`. -/
@[simp]
theorem inner_freshTestRegion (P : OperationParams) :
    (C.s n ℓ.ord_le).inner (ℓ.freshTestRegion P) = ℓ.freshTestCubes P :=
  inner_unionSites _

variable {ℓ} in
/-- A cube of the tests of `lem:box-tests` lies in `X \ W_{n-1}^{∼4}` for a small and old component
`X` and is not a cube of the test function `χ_n(Ω_n)`. -/
theorem mem_freshTestCubes {P : OperationParams} {c : (C.s n ℓ.ord_le).Idx} :
    c ∈ ℓ.freshTestCubes P ↔ (∃ X ∈ ℓ.smallOldComponents P,
      c ∈ (C.s n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4)) ∧
        c ∉ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion := by
  simp only [freshTestCubes, Finset.mem_sdiff, Finset.mem_biUnion]

omit [CompactSpace G.carrier] [NeZero N] in
variable {ℓ} in
/-- **The region of the test function of a label formed by a step is `Ω_{n+1}`** (Core,
`def:density`): its relic regions are those of the old label, of the scales at most `n`, so none is
of the order `n + 1`. -/
theorem densityTestRegion_step {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).densityTestRegion = (C.r (n + 1) hk).unionSites σ.region := by
  have h : (ℓ.step σ hLR).relicsAt (n + 1) = ∅ :=
    filter_eq_empty_iff.2 fun r hr hr' ↦ by have := (ℓ.relic_scale r hr).2; omega
  rw [densityTestRegion, relicCores, h, biUnion_empty, sdiff_empty, step_Ω_succ]

end Label

/-! ### The weight `ζ(Ω^c_{n+1})` carries the tests of `lem:box-tests` -/

namespace HistoryTests

variable (H : HistoryTests C G) (ℓ : Label C n) (hk : n < C.k) (g : ℝ)
  (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **`ζ(Ω^c_{n+1})` carries the tests of the cubes outside `Ω_{n+1}` and the sets `𝖯`** (Core,
`def:step-weights`(i), `eq:soft-term`): if every cube of `𝗌_{n+1}` in `A` lies in `D₁` outside
`Ω_{n+1}` and in none of the sets `𝖯` of the pairs `(𝖯, 𝖰)` of the region, then every term of
`ζ(Ω^c_{n+1})` has the factor `χ̄(f_□(V_{n+1})/ε_{n+1})` of each of these cubes, and its other
factors are at most `1` but for the constant `z_n^{-(L⁴-1)#(𝖯¹ \ Ω_{n+1})}`; so
`ζ(Ω^c_{n+1})(V_n, V_{n+1}) ≤ K χ_{n+1}(A)(V_{n+1})`. -/
theorem exists_stepZeta_le_mul_regionTest {A : Finset (Site C.size)}
    (hA : ∀ c ∈ (C.s (n + 1) hk).inner A,
      ∀ P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk),
      ∀ Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P), ℓ.newΩ hk P Q = Ω →
        c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
          refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω ∧ c ∉ P) :
    ∃ K, ∀ V W, H.stepZeta ℓ hk g Ω V W ≤ K * H.regionTest (n + 1) hk A W := by
  refine ⟨∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
    ∑ Q ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset.filter
      (fun Q ↦ ℓ.newΩ hk P Q = Ω),
    (gaugeNormalisation G g (H.ε n).toReal ^
      ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹, fun V W ↦ ?_⟩
  rw [regionTest_of_ne_zero _ n.succ_ne_zero, CubeTestParams.testProduct_eq_softProduct, sum_mul]
  refine sum_le_sum fun P hP ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun Q hQ ↦ ?_
  obtain ⟨hQ, hPQ⟩ := mem_filter.1 hQ
  have h₁ := softTerm_le_softProduct (κ := H.κs) (t := H.ε (n + 1))
    (f := fun c ↦ H.cubeTest.test (n + 1) hk c W) (P := P \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (B := (C.s (n + 1) hk).inner A) fun c hc ↦ by
    obtain ⟨hcD, hcP⟩ := hA c hc P (mem_powerset.1 hP) Q (mem_powerset.1 hQ) hPQ
    exact mem_sdiff.2 ⟨hcD, fun h ↦ hcP (mem_sdiff.1 h).1⟩
  have h₂ := softTerm_le_one H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
  have hz := inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g (H.ε n).toReal)
    ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))
  have hax := H.𝔱.axialCutoff_le_one n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V
  have hax₀ := H.𝔱.axialCutoff_nonneg n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P Ω) V
  have hex : Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk (ℓ.gaugePointsOff hk P Ω) V)
      ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg (by positivity) (H.𝔱.gaugeFixingFunction_nonneg ..)))
  have hs₁ := softTerm_nonneg H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (P \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
  have hs₂ := softTerm_nonneg H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) \ refine (C.s (n + 1) hk)
      (C.r (n + 1) hk) Ω) (Q \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω)
  dsimp only [zetaTerm]
  calc _ ≤ softProduct H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
          ((C.s (n + 1) hk).inner A) * 1 *
          (gaugeNormalisation G g (H.ε n).toReal ^
            ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ * 1 * 1 := by
          have hsp := (softProduct_mem_Icc H.κs (H.ε (n + 1))
            (fun c ↦ H.cubeTest.test (n + 1) hk c W) ((C.s (n + 1) hk).inner A)).1
          gcongr
    _ = _ := by ring

end HistoryTests

namespace Label

variable [NeZero N] {ℓ : Label C n} {hk : n < C.k}

/-- **The cubes of the region of `lem:box-tests` of a new label lie in `D₁` outside `Ω_{n+1}` and
the sets `𝖯`** (Core, the proof of `lem:box-tests`): for a small and old component `X` of the new
label, the step `n → n + 1` has `D₁ ∩ X = X \ W_n^{∼4}` (`def:step-regions`(i),
`def:treated-components`(iii)), and `X \ Ω_{n+1} = W_n^{∼8}` (`eq:old-component`) holds exactly
when no cube of `𝖯` or `𝖰` contributes in `X` (`eq:new-omega`); so a cube of `𝗌_{n+1}` in
`X \ W_n^{∼4}` outside `Ω_{n+1}` is a cube of `D₁` outside `Ω_{n+1}` and in no set `𝖯` of a pair
`(𝖯, 𝖰)` with the region `Ω_{n+1}` (a cube of `freshTestCubes` of the new label: in
`X \ W_n^{∼4}`, and not a cube of `Ω_{n+1}`, `densityTestRegion_step`).  `sorry`: the geometry of
the proof of `lem:box-tests`.
Tentative. -/
theorem mem_refine_D₁_of_mem_freshTestCubes_step (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (P : OperationParams) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ (ℓ.step σ hLR).freshTestCubes P)
    {P' : Finset (C.s (n + 1) hk).Idx}
    (hP' : P' ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk))
    {Q' : Finset (C.s (n + 1) hk).Idx}
    (hQ' : Q' ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P'))
    (hPQ : ℓ.newΩ hk P' Q' = σ.region) :
    c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
      refine (C.s (n + 1) hk) (C.r (n + 1) hk) σ.region ∧ c ∉ P' := by
  sorry

end Label

namespace HistoryTests

variable [NeZero N] (H : HistoryTests C G) {ℓ : Label C n} {hk : n < C.k}

omit [NeZero N] in
/-- **`ζ(Ω^c_{n+1})` carries the tests of `lem:box-tests` of the new label** (Core, `lem:box-tests`,
`def:step-weights`(i)): `ζ(Ω^c_{n+1})(V_n, V_{n+1}) ≤ K χ_{n+1}(A)(V_{n+1})` for the region `A` of
these tests outside `Ω_{n+1}` (`Label.freshTestRegion`), by `exists_stepZeta_le_mul_regionTest`
and `Label.mem_refine_D₁_of_mem_freshTestCubes_step`. -/
theorem exists_stepZeta_le_mul_regionTest_freshTestRegion (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (P : OperationParams) (g : ℝ) :
    ∃ K, ∀ V W, H.stepZeta ℓ hk g σ.region V W ≤
      K * H.regionTest (n + 1) hk ((ℓ.step σ hLR).freshTestRegion P) W :=
  H.exists_stepZeta_le_mul_regionTest ℓ hk g σ.region fun _ hc _ hP _ hQ hPQ ↦
    Label.mem_refine_D₁_of_mem_freshTestCubes_step σ hLR P
      ((ℓ.step σ hLR).inner_freshTestRegion P ▸ hc) hP hQ hPQ

end HistoryTests

variable [NeZero N]

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G}

/-! ### `Φ` bounded from the domination by the test function -/

/-- **`Φ` is bounded if the integrand is dominated by the test function**: where `χ_n(Ω_n)`
vanishes, `Φ = F / χ_n(Ω_n)` is `0`, and elsewhere `|Φ| = |F| / χ_n(Ω_n) ≤ M`. -/
theorem exists_norm_reducedIntegrand_le_of_isBigO
    (h : t.integrand =O[⊤] t.testFunction c) : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBigO_top.1 h
  refine ⟨max M 0, fun x ↦ ?_⟩
  rw [reducedIntegrand, norm_div, Complex.norm_real]
  rcases eq_or_ne (t.testFunction c x) 0 with h0 | h0
  · simp [h0]
  · exact (div_le_iff₀ (norm_pos_iff.2 h0)).2 ((hM x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-! ### The factor of a history -/

omit [CompactSpace G.carrier] [NeZero N] in
variable (t) in
/-- **The factor of a history is bounded**: `|exp(c A(φ_n, U_n))| ≤ exp(12 |c| ∑_x |φ_n(x)|)`, the
background `U_n` being a gauge field (`norm_weightedAction_le`). -/
theorem norm_historyFactor_le (a : ℝ) (x : t.Field) :
    ‖t.historyFactor a x‖ ≤ Real.exp (|a| * (12 * ∑ y, |t.action.cutoff n y|)) := by
  rw [historyFactor, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_weightedAction_le _ (t.isGField_backgroundConfig x).gauge) (abs_nonneg a)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The factor of a history keeps the domination of the integrand** (Core `thm:step-density`;
`norm_historyFactor_le`). -/
theorem isBigO_integrand_mulFactor {f : t.Field → ℝ} (h : t.integrand =O[⊤] f) (a : ℝ) :
    (t.mulFactor a).integrand =O[⊤] f :=
  (h.mul_of_norm_le (t.norm_historyFactor_le a)).congr_left fun _ ↦ rfl

/-! ### The tests which a term of a fresh density carries -/

variable (t c) in
/-- **The tests which a term of a fresh density carries** (Core, `lem:box-tests`: "the function
under the operation of a term of a fresh density contains the factor `χ̄(f_□(V_n)/ε_n)` of every
cube `□` of `𝗌_n` in `X \ W_{n-1}^{∼4}`: for the cubes in `Ω_n` as factors of `χ_n(Ω_n)`, and for
the cubes in `X \ Ω_n = W_{n-1}^{∼8}` outside `W_{n-1}^{∼4}` as factors of `ζ(Ω^c_n)`"), for the
parameters `P` of the operation: the test function `χ_n(Ω_n)` of the term times the test function
of the region `Label.freshTestRegion` of the cubes of `X \ W_{n-1}^{∼4}` outside the region of
`χ_n(Ω_n)`, at the block field.  For a term formed by a step the region of `χ_n(Ω_n)` is `Ω_n`
(`Label.densityTestRegion_step`), as in the Core. -/
def freshTest (P : OperationParams) (x : t.Field) : ℝ :=
  t.testFunction c x * c.historyTests.regionTest n t.label.ord_le (t.label.freshTestRegion P)
    (t.toBlock x)

theorem freshTest_mem_Icc (P : OperationParams) (x : t.Field) :
    t.freshTest c P x ∈ Set.Icc (0 : ℝ) 1 :=
  have h₁ := c.historyTests.labelTest_mem_Icc t.label (t.toBlock x)
  have h₂ := c.historyTests.regionTest_mem_Icc n t.label.ord_le (t.label.freshTestRegion P)
    (t.toBlock x)
  ⟨mul_nonneg h₁.1 h₂.1, (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩

/-- The tests of a fresh density contain the test function of the term. -/
theorem freshTest_le_testFunction (P : OperationParams) (x : t.Field) :
    t.freshTest c P x ≤ t.testFunction c x :=
  mul_le_of_le_one_right (c.historyTests.labelTest_mem_Icc t.label (t.toBlock x)).1
    (c.historyTests.regionTest_mem_Icc ..).2

/-- At the order `0` the tests are `1`. -/
@[simp]
theorem freshTest_of_ord_zero (t : CoreTerm C G 0) (P : OperationParams) (x : t.Field) :
    t.freshTest c P x = 1 := by
  rw [freshTest, testFunction_of_ord_zero, HistoryTests.regionTest_zero, one_mul]

/-- The factor of a history keeps the tests: it changes neither the label nor the fields. -/
@[simp]
theorem freshTest_mulFactor (P : OperationParams) (a : ℝ) :
    (t.mulFactor a).freshTest c P = t.freshTest c P :=
  rfl

/-! ### The step -/

/-- **The new terms of a step are dominated by their test function and by the bounds of the weight
`ζ(Ω^c_{n+1})`** (Core, `lem:step-term`, the proof, "The Gaussian weight";
`prop:boundary-change`(i), `lem:change-terms`(i)): under the hypotheses with which the step
carries a bounded factor (`StepFactorHyp`, among them `Φ` bounded), if
`ζ(Ω^c_{n+1})(V_n, V_{n+1}) ≤ F(V_{n+1})` then the integrand of a new term is at most a constant
times `χ_{n+1}(Ω_{n+1}) F` at the block field.  The integrand is the outer factor (with
`χ_{n+1}(Ω_{n+1})` at the block field, `e^{E₀}`, `z^{(n)}`, `|det DΨ_{n+1}|` and the weight
`regionChangeWeight`) times the integral over the inner variable of
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆} (𝒥 / 𝒥|_{A=0}) Φ`, and `ζ` reads the inner
variable only through `V_n`.  The other factors are bounded: `Φ` by the hypothesis, the tests by
`1`, `|det DΨ_{n+1}|`, `𝒥 / 𝒥|_{A=0}` and `z^{(n)}` on the compact closures of the domains of the
inner and outer variables (`prop:boundary-change`(i): `Ψ_{n+1}` is a diffeomorphism near them;
`lem:change-terms`(i)), the fields ranging over the compact set `𝒲`.

The uniform bound of these factors of the measure is ours: the Core keeps them in the operation
`𝐓_{n+1}` of the new term and bounds only `Φ`.  `sorry`.  Tentative. -/
theorem StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le {r : ℝ} {L : ℕ}
    {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (h : t.StepFactorHyp c T) (f : t.ComponentForm) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) {F : GField G (C.cellNum (n + 1)) → ℝ}
    (hF : ∀ V W, c.historyTests.stepZeta t.label hk T.g Ω V W ≤ F W) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand =O[⊤] fun y ↦
      (t.newStepTerm c f T hT Ω R t' Λ).testFunction c y *
        F ((t.newStepTerm c f T hT Ω R t' Λ).toBlock y) := by
  sorry

/-- **The new terms of a step are dominated by the tests of a fresh density** (Core,
`lem:box-tests`, `def:step-weights`(i)): under the hypotheses with which the step carries a bounded
factor, the integrand of a new term is at most a constant times `χ_{n+1}(Ω_{n+1})` and the tests of
the cubes of `𝗌_{n+1}` in `X \ W_n^{∼4}` outside `Ω_{n+1}` for the small and old components `X` of
the new label (`freshTest`): `ζ(Ω^c_{n+1})` carries these tests
(`HistoryTests.exists_stepZeta_le_mul_regionTest_freshTestRegion`), and the integrand is dominated
by `χ_{n+1}(Ω_{n+1})` times any bound of `ζ` (`isBigO_integrand_newStepTerm_of_stepZeta_le`). -/
theorem StepFactorHyp.isBigO_integrand_newStepTerm {r : ℝ} {L : ℕ} {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    (h : t.StepFactorHyp c T) (f : t.ComponentForm) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (P : OperationParams) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand =O[⊤]
      (t.newStepTerm c f T hT Ω R t' Λ).freshTest c P := by
  obtain ⟨M, hM⟩ := c.historyTests.exists_stepZeta_le_mul_regionTest_freshTestRegion
    (Label.StepChoice.ofCascade Ω R Λ) T.hLR P T.g
  refine (h.isBigO_integrand_newStepTerm_of_stepZeta_le f hT Ω R t' Λ hM).trans
    (isBigO_of_le' (c := |M|) _ fun y ↦ ?_)
  rw [freshTest, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs M, mul_left_comm]
  rfl

/-! ### The operation -/

/-- **A part of `𝐑` on a term dominated by the tests of a fresh density is dominated by its test
function** (Core, `def:r-operation`, `lem:box-tests`, `def:density`(iv)), for a choice which
treats small and old components, the stages reading the tests of the constants: the integrand of
the part is that of the term at the base point times the bounded factors of the decomposition and
the weights `χ_n(X^{∼-6})` or `1 - χ_n(X^{∼-6})` of the components; the cubes of the new test
function `χ_n(Ω'_n)` are those of `χ_n(Ω_n)`, those of `X \ W_{n-1}^{∼4}` for the treated
components, whose tests read the field off the boxes, and those of `X^{∼-6}` for the components of
the first class (`Label.inner_densityTestRegion_rLabel_subset`), and the tests take their values in
`[0, 1]`.  This is the quantitative form of `HasHistorySupport.rOperationCoreTerm`.  `sorry`.
Tentative. -/
theorem isBigO_integrand_rOperationCoreTerm {P : ROperationParams} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice}
    (h : t.integrand =O[⊤] t.freshTest c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand =O[⊤]
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).testFunction c := by
  sorry

end CoreTerm

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of `T ϱ` are dominated by the tests of a fresh density** when the step carries a
bounded factor (`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm`); the density without terms
has none. -/
theorem isBigO_integrand_term_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp) (P : OperationParams) (p : (ϱ.stepOpt σ).Index) :
    ((ϱ.stepOpt σ).term p).integrand =O[⊤] ((ϱ.stepOpt σ).term p).freshTest c P := by
  cases σ with
  | none => exact p.elim
  | some σ => exact (hσ σ rfl p.1).isBigO_integrand_newStepTerm _ _ _ _ _ _ P

/-- **The terms of `𝐑 F T ϱ` are dominated by their test functions** (Core, `lem:box-tests`,
`def:density`(iv), at the next order) when the step carries a bounded factor: the
terms of `T ϱ` are dominated by the tests of a fresh density (`isBigO_integrand_term_stepOpt`),
the factor `F` keeps this (`CoreTerm.isBigO_integrand_mulFactor`), and the operation, with the
stages of the constants, turns it into the domination by the new test functions
(`CoreTerm.isBigO_integrand_rOperationCoreTerm`); the weight of the orientations is a constant. -/
theorem isBigO_integrand_term_rOperationMean_mulFactor_stepOpt {σ : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ' ∈ σ, σ'.FactorHyp) (a : ℝ) (P : ROperationParams) (hL : 28 ≤ C.L) (g : ℕ → ℝ)
    (s : ℝ) (𝔱 : TransportRule G C.toScales)
    (p : (((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).Index) :
    ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
      p).integrand =O[⊤]
      ((((ϱ.stepOpt σ).mulFactor a).rOperationMean P hL (c.stageNumbers g) s c 𝔱).term
        p).testFunction c := by
  have h := CoreTerm.isBigO_integrand_rOperationCoreTerm (𝔱 := 𝔱) (r := p.2.1.extend) (s := s)
    (hL := hL) (𝔫 := c.stageNumbers g) (CoreTerm.isBigO_integrand_mulFactor
      (isBigO_integrand_term_stepOpt hσ P.toOperationParams p.1) a) rfl p.2.2.treatsSmallOld
  exact (h.mul_of_norm_le fun _ ↦ le_rfl).congr_left fun _ ↦ rfl

end Density

end WilsonLoop

end CoreLean

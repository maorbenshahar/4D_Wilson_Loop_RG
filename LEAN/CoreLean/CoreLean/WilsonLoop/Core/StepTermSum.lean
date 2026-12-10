import CoreLean.WilsonLoop.Core.StepBoundaryChange

/-!
# The terms of the step summed over the regions `Λ_{n+1}` — `lem:step-term`, `def:step-operation`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`, the remark after it, and
the proof of `lem:step-term`, "The change of variables") forms the terms of the new density from a
term `(Ω_{n+1}, 𝖱)` of `eq:step-identity`, at each field `V^{out}_n` and each field `W ∈ 𝒲`, by
inserting `1 = Σ_Λ 𝟏_Λ` into the integral over the fluctuation `A` and changing the variables of
the summand of `Λ` by the map `Ψ_{n+1}` of `Λ`.  The layer of one region `Λ` is
`Core/BoundaryChangeRegion.lean`; this file sums it.

* **The term of `(Ω_{n+1}, 𝖱, Λ)`.**  `StepIdentitySetting.regionChangeTerm σ R t' Λ` is the
  integral of the region `Λ` (`BoundaryChangeStep.regionChangeIntegral`) at the step of the choice
  `σ.toRegion R Λ`, with the other factors of the integrand over `A` in the place of `F`.  It does
  not depend on the failing bonds or the set `𝖱` of the choice: every choice with the sets `𝖯`,
  `𝖰` of `σ` (hence its region), the set `𝖱` and `Λ_{n+1} = Λ` gives it
  (`regionChangeTerm_eq_regionChangeIntegral`), and it reads `σ` through `𝖯`, `𝖰` only
  (`regionChangeTerm_setFail`, `regionChangeTerm_setR`).
* **One fibre.**  For `W ∈ 𝒲`, under the hypotheses of `prop:boundary-change` at the steps of the
  regions, the integral over `A` is `Σ_Λ regionChangeTerm`
  (`integral_fluctIntegrand_eq_sum_regionChangeTerm`): `1 = Σ_Λ 𝟏_Λ` (`sum_regionIndicator`), the
  exchange of the sum with the integral, and the identity of one region.  The exchange uses the
  integrability of the integrand over `A` on its compact domain (`integrableOn_fluctIntegrand`):
  it is measurable, and bounded (`exists_norm_fluctIntegrand_le`), since `ζ(Ω^c_{n+1})` is a finite
  sum of bounded terms (`stepZeta_le`) and the Jacobian ratio is continuous in `A`
  (`continuousOn_stepJacobianRatio`).
* **The term.**  Where the plaquette tests of `Ω^{∼2}_{n+1}` fail at the reference field of the
  fibre, `χ_{n+1}(Ω_{n+1}) ζ(Ω^c_{n+1})` vanishes (`regionTest_mul_stepZeta_eq_zero`), and so do
  both sides; elsewhere the hypotheses of `prop:boundary-change` hold at every region
  (`hyp_toBoundaryChangeStep`).  So the term of `(Ω_{n+1}, 𝖱)` is the integral over `V^{out}_n` and
  `W ∈ 𝒲` of the outer factors times `Σ_Λ regionChangeTerm`
  (`term_eq_integral_sum_regionChangeTerm`), under the hypotheses of the proposition on the
  numbers, taken once, and `eq:step-identity` followed by the change of variables of every region
  is `integral_labelTest_eq_sum_regionChangeTerm`, with `Σ_Λ` still inside the integrals over `W`
  and `V^{out}_n`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.regionChangeTerm`: the term of
  `(Ω_{n+1}, 𝖱, Λ)` after the change of variables of `Λ`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.regionTest_mul_stepZeta_eq_zero`: the plaquette tests of
  `Ω^{∼2}` are factors of `χ_{n+1}(Ω) ζ(Ω^c)`, for every set `Ω` of cubes of `𝗋_{n+1}` (the
  geometry of the grouping by the new region in `thm:step-identity`).
* `HistoryTests.zetaTerm_le`, `HistoryTests.stepZeta_le`,
  `HistoryTests.stepFieldWeight_le_stepZeta`: `ζ(Ω^c_{n+1})` is bounded by the inverse
  normalisations of its gauge fixings, and bounds the factors `ζ χ_n e^{-g⁻² 𝐆}`;
  `TransportRule.exp_neg_gaugeFixingFunction_le_one`: `e^{-g⁻² 𝐆} ≤ 1`.
* `HistoryTests.continuousOn_stepJacobianRatio`: the Jacobian ratio is continuous in `A`.
* `HistoryTests.StepIdentitySetting.regionChangeTerm_eq_regionChangeIntegral`: the term of
  `(Ω_{n+1}, 𝖱, Λ)` does not depend on the failing bonds or the set `𝖱` of the choice;
  `StepIdentitySetting.regionChangeTerm_eq_zero_of_not_exists`: it vanishes for a `Λ` which no
  failing bonds give.
* `StepIdentitySetting.integral_regionIndicator_smul_fluctIntegrand_eq`,
  `StepIdentitySetting.integral_fluctIntegrand_eq_sum_regionChangeTerm`: the integral over `A` of
  one region, and of the sum over the regions, after the change of variables.
* `StepIdentitySetting.exists_abs_stepJacobianRatio_le`,
  `StepIdentitySetting.exists_norm_fluctIntegrand_le`,
  `StepIdentitySetting.integrableOn_fluctIntegrand`: the Jacobian ratio and the integrand over `A`
  are bounded on the domain, and the integrand is integrable there.
* `StepIdentitySetting.term_eq_integral_sum_regionChangeTerm`,
  `HistoryTests.integral_labelTest_eq_sum_regionChangeTerm`: the terms of `eq:step-identity` after
  the change of variables of every region.

## Implementation notes

* **The order of the moves.**  The Lean inserts `Σ_Λ 𝟏_Λ` at `A` and changes the variables of
  each summand by the `Ψ_{n+1}` of its `Λ`, as the remark after `def:step-operation` does; the
  proof of `lem:step-term` inserts `Σ_Λ 𝟏_Λ(A')` after the change, which read per `Λ` is the same.
* **The factors `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})`** stay in the function `F` of
  `eq:boundary-change-identity`, at the field `eq:step-field` of `Ψ_{n+1}(A')`: the proof of
  `lem:step-term` applies the identity "with the remaining factors of the integrand over `A` in the
  place of `F`".
* **The thresholds.**  The tests of the fluctuation keep `ϑ_n`; the region `Λ_{n+1}` takes any
  threshold `t' ≤ ϑ_n` (the Core: `ϑ_n/K_m`, `K_m ≥ 1`).
* **The form.**  `regionChangeTerm` is the term before the split into inner and outer variables:
  it keeps `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱)` whole, `e^{-g⁻² 𝐆}` and the Jacobian ratio in `F`, the
  whole `z^{(n)}` in the outer factors, and has no `𝟏_reg`.

## References

* Core, `def:step-operation` and the remark after it, `lem:step-term` and its proof ("The change of
  variables"), `thm:step-identity` and its proof ("the grouping by the new region"),
  `prop:boundary-change`, `eq:boundary-change-identity`, `def:step-regions`(i), (vi).
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The weight `e^{-g^{-2} 𝐆(𝖯, V_n)}` of the gauge fixing is at most `1`**, at every coupling:
`𝐆 ≥ 0` (`gaugeFixingFunction_nonneg`). -/
theorem exp_neg_gaugeFixingFunction_le_one (g : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    Real.exp (-(1 / g ^ 2) * 𝔱.gaugeFixingFunction n hn P V) ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
    (𝔱.gaugeFixingFunction_nonneg n hn P V))

end TransportRule

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-! ### Where the plaquette tests of `Ω^{∼2}_{n+1}` fail -/

/-- **The plaquette tests of `def:step-regions`(i) for the cubes of `Ω^{∼2}` are factors of
`χ_{n+1}(Ω) ζ(Ω^c)`**, for every set `Ω` of cubes of `𝗋_{n+1}` (Core, the proof of `lem:step-term`,
"The change of variables": "The factors of the test functions of Definition `def:step-regions`(i)
for the cubes of `Ω^{∼2}_{n+1}` are among these factors"; the proof of `thm:step-identity`, "the
grouping by the new region"), at a field `V_n` and its average `V_{n+1} = M(V_n)`: if the plaquette
tests of `Ω^{∼2}` vanish, so does `χ_{n+1}(Ω) ζ(Ω^c)`.  A cube of `𝗌_{n+1}` in `Ω` carries a factor
of `χ_{n+1}(Ω)`.  A cube of `Ω^{∼2}` off `Ω` lies, for every pair `(𝖯, 𝖰)` with `Ω(𝖯, 𝖰) = Ω`, in
`D₂ ⊂ D₁` (by `eq:new-omega`, `Ω` keeps a distance of three cubes of `𝗋_{n+1}` from the complement
of `D₂`) and off `𝖯` (which `D₂` does not meet), so that its factor `χ̄(f/ε_{n+1})` is one of the
term of `(𝖯, 𝖰)` in `ζ(Ω^c)`.  The Core states it at the regions of the step; at any other set
`ζ(Ω^c)` is an empty sum. -/
theorem regionTest_mul_stepZeta_eq_zero {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
    (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) {Vn : GField G (C.cellNum n)}
    (h : H.plaquetteTestProduct n hk ((C.r (n + 1) hk).unionSites (enlargeIter 2 Ω)) Vn = 0) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) = 0 := by
  rw [plaquetteTestProduct, CubeTestParams.testProduct_eq_softProduct, softProduct,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk), Finset.prod_eq_zero_iff] at h
  obtain ⟨c, hc, hc0⟩ := h
  rw [mem_refine] at hc
  by_cases hcΩ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ Ω
  · -- the cube lies in `Ω`: a factor of `χ_{n+1}(Ω)` vanishes
    refine mul_eq_zero_of_left ?_ _
    rw [H.regionTest_of_ne_zero (Nat.succ_ne_zero n), CubeTestParams.testProduct_eq_softProduct,
      softProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk)]
    exact Finset.prod_eq_zero (mem_refine.2 hcΩ) hc0
  · -- the cube lies off `Ω`: a factor of every term of `ζ(Ω^c)` vanishes
    refine mul_eq_zero_of_right _ ?_
    rw [stepZeta]
    refine Finset.sum_eq_zero fun P _ ↦ Finset.sum_eq_zero fun Q hQ ↦ ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hQ
    obtain ⟨R, hR, hRc⟩ := mem_enlargeIter.1 hc
    have hD₂ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ ℓ.D₂ hk P := by
      by_contra hn
      exact (mem_compl.1 hR) (mem_union_right _
        (mem_enlargeIter.2 ⟨_, mem_compl.2 hn, (hRc.mono (by omega)).symm⟩))
    have hcP : c ∉ P := fun hcP ↦ by
      have hm : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈
          meet (C.s (n + 1) hk) (C.r (n + 1) hk) P := mem_refine.1 (subset_refine_meet P hcP)
      rw [Label.D₂, mem_compl] at hD₂
      exact hD₂ (mem_union_left _ (subset_enlarge _ hm))
    have h0 : softTerm H.κs (H.ε (n + 1))
        (fun c ↦ H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) \
          refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q))
        (P \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.newΩ hk P Q)) = 0 := by
      rw [softTerm]
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := c) ?_ hc0) _
      simp only [mem_sdiff, mem_refine]
      exact ⟨⟨ℓ.D₂_subset_D₁ hk hD₂, hcΩ⟩, fun h ↦ hcP h.1⟩
    simp only [zetaTerm, h0, zero_mul]

variable {H} in
/-- **`ζ(Ω^c_{n+1})` is a factor of `stepFieldWeight`**: where it vanishes, so do the factors
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}` of the integrand over `A`. -/
theorem stepFieldWeight_eq_zero_of_stepZeta_eq_zero {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {Ω : Finset (C.r (n + 1) hk).Idx} {g : ℝ} {Vn : GField G (C.cellNum n)}
    {Vn' : GField G (C.cellNum (n + 1))} (h : H.stepZeta ℓ hk g Ω Vn Vn' = 0) :
    H.stepFieldWeight ℓ Ω g Vn Vn' = 0 := by
  rw [stepFieldWeight, h, zero_mul, zero_mul]

/-! ### Bounds of the integrand over `A` -/

section Bounds

variable {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **A term of `ζ(Ω^c_{n+1})` is at most the inverse of the normalisation of its gauge fixing**,
`z(g_n, ε_n)^{-(L⁴ - 1) |Γ|}` with `Γ` the points of the gauge fixing of `𝖯` off `Ω_{n+1}`: its
two soft tests, its cutoff `χ_Ax` and its exponential `e^{-g_n^{-2} 𝐆}` lie in `[0, 1]`. -/
theorem zetaTerm_le (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V W ≤
      (gaugeNormalisation G g (H.ε n).toReal ^
        ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ := by
  have hz := inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g (H.ε n).toReal)
    ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))
  rw [zetaTerm]
  refine (mul_le_of_le_one_right ?_ (H.𝔱.exp_neg_gaugeFixingFunction_le_one ..)).trans
    ((mul_le_of_le_one_right ?_ (H.𝔱.axialCutoff_le_one ..)).trans (mul_le_of_le_one_left hz ?_))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..)) hz)
      (H.𝔱.axialCutoff_nonneg ..)
  · exact mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..)) hz
  · exact (mul_le_of_le_one_right (softTerm_nonneg ..) (softTerm_le_one ..)).trans
      (softTerm_le_one ..)

/-- **`ζ(Ω^c_{n+1})` is bounded**, by the sum over its pairs `(𝖯, 𝖰)` of the inverse
normalisations of their gauge fixings (`zetaTerm_le`): unlike the tests it need not be at most
`1`. -/
theorem stepZeta_le (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g Ω V W ≤
      ∑ P ∈ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk)).powerset,
        #((refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)).powerset.filter
            fun Q ↦ ℓ.newΩ hk P Q = Ω) *
          (gaugeNormalisation G g (H.ε n).toReal ^
            ((C.L ^ 4 - 1) * #(ℓ.gaugePointsOff hk P Ω)))⁻¹ := by
  refine sum_le_sum fun P _ ↦ (sum_le_sum fun Q _ ↦ H.zetaTerm_le ℓ hk g Ω P Q V W).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

/-- **`ζ(Ω^c_{n+1})` bounds the factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}`**:
the test and the exponential lie in `[0, 1]`. -/
theorem stepFieldWeight_le_stepZeta (Vn : GField G (C.cellNum n))
    (Vn' : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ Ω g Vn Vn' ≤ H.stepZeta ℓ hk g Ω Vn Vn' := by
  have hζ := H.stepZeta_nonneg ℓ hk g Ω Vn Vn'
  have hχ := H.regionTest_mem_Icc n hk.le
    (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge Ω)) Vn
  rw [stepFieldWeight]
  exact (mul_le_of_le_one_right (mul_nonneg hζ hχ.1)
    (H.𝔱.exp_neg_gaugeFixingFunction_le_one ..)).trans (mul_le_of_le_one_right hζ hχ.2)

end Bounds

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales} in
/-- **The factor `𝒥 / 𝒥|_{A=0}` of `eq:step-identity` is continuous in `A`** on the fluctuations
with `g ‖A‖_∞ ≤ a`, at a field `W ∈ 𝒲` of a reference family (`IsStepReferenceFamily`), for
`0 ≤ a ≤ a_8` with `(2 + 4 L³ C_ul) a_8 ≤ a_7` (the first condition of
`eq:coordinates-constant`): the Jacobian is continuous on the domain of the coordinates
(`continuousOn_fluctJacobian`), into which `A ↦ (V^{ref}_W, g A)` maps the fluctuations, and the
denominator does not depend on `A`. -/
theorem continuousOn_stepJacobianRatio {ε : ℝ} {Vo : GField G (C.cellNum n)}
    (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo) {a₈ : ℝ}
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
      unitFixedRadius H.cubeTest.r C.L) {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈)
    {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo) :
    ContinuousOn (fun A ↦ H.stepJacobianRatio ℓ hLR Ω W V g A w Vo)
      (fluctDomain H.cubeTest.hG g a) := by
  refine ContinuousOn.div_const ?_ _
  have hm : Set.MapsTo (fun A ↦ (H.stepReference ℓ hLR Ω W V w Vo, H.stepScaledFluct ℓ hLR Ω g A))
      (fluctDomain H.cubeTest.hG g a)
      (fluctChartDomain H.cubeTest.hG H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω) a₈) :=
    fun A hA ↦ (hfam.isCoordinateSetting w hw).mk_mem_fluctChartDomain
      ((H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg ha hA).trans haa₈)
  exact ((continuousOn_fluctJacobian H.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hk) ha₈).comp
    (continuous_const.prodMk (H.continuous_stepScaledFluct ℓ hLR Ω g)).continuousOn hm :)

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Where the plaquette tests of `Ω^{∼2}_{n+1}` fail and `χ_{n+1}(Ω_{n+1})` does not vanish, the
other factors of the integrand over `A` vanish** on the domain of the integral: at every
fluctuation `A` of the domain the average of the field `eq:step-field` is `(W, M(V^{out}_n))`, that
of the reference field of the fibre (`stepAverage_stepField`), so that the plaquette tests fail
there as well, and `ζ(Ω^c_{n+1})` vanishes (`regionTest_mul_stepZeta_eq_zero`). -/
theorem fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero (σ : ℓ.StepChoice hk)
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ)
      (T.fibreField σ.region w (T.outField σ.region Vout)) = 0)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (Φ : GField G (C.cellNum n) → E) {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    T.fluctFactor σ.region Φ A w (T.outField σ.region Vout) = 0 := by
  have hfam := T.isStepReferenceFamily σ.region Vout
  have e := H.stepAverage_stepField hfam T.hyp.mul_stepRadius_le hw
    (T.norm_lieForm_stepScaledFluct_le σ.region hA)
  have e₀ := H.stepAverage_stepField hfam T.hyp.mul_stepRadius_le hw
    (T.norm_lieForm_stepScaledFluct_zero_le σ.region)
  have hP' : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ)
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout)) = 0 := by
    rw [plaquetteTestProduct, e, ← e₀]
    exact hP
  have h := H.regionTest_mul_stepZeta_eq_zero ℓ σ.region T.g hP'
  rw [e] at h
  rw [fluctFactor, stepFluctFactor,
    stepFieldWeight_eq_zero_of_stepZeta_eq_zero ((mul_eq_zero.1 h).resolve_left hχ), zero_mul,
    zero_smul]

/-! ### The term of a region `Λ` -/

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` after the change of variables of `Λ`** (Core,
`def:step-operation` and the remark after it; the proof of `lem:step-term`, "The change of
variables"): at a choice `σ` with the region `Ω_{n+1}`, a set `R = 𝖱`, a threshold `t'` of the
region, a union `Λ` of cubes of `𝗋_{n+1}`, a function `Φ`, a field `W` and a field `V^{out}_n`, the
integral of the region `Λ` (`BoundaryChangeStep.regionChangeIntegral`) at the step of the choice
`σ.toRegion R Λ` (with the region of `σ`, the set `𝖱` and `Λ_{n+1} = Λ` wherever `𝟏_Λ ≢ 0`) and
the reference field of the fibre (`fibreField`), with the threshold `ϑ_n` of the tests, the sets
`Ω^{∼-1}_{n+1} \ 𝖱` and `𝖱`, and the other factors of the integrand over `A` (`fluctFactor`) on
the fluctuations with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` in the place of `F`:

`∫_{𝒜'} 𝟏_Λ(A') χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1}) F(Ψ_{n+1}(A'))
  |det DΨ_{n+1}(A')| dA'`.

It does not depend on the failing bonds or the set `𝖱` of the choice
(`regionChangeTerm_eq_regionChangeIntegral`, `regionChangeTerm_setFail`, `regionChangeTerm_setR`);
the independence across choices with other sets `𝖯`, `𝖰` and the same region is not stated here.
It is the form before the split into inner and outer variables: it claims nothing about the split
of `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱)` by `Λ`, the Gaussian weight, `𝟏_reg` or `z^{(n)}_out`
(`BoundaryChangeStep.regionChangeIntegral`). -/
def regionChangeTerm (σ : ℓ.StepChoice hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier) : E :=
  (T.toBoundaryChangeStep (σ.toRegion R Λ)
      (T.fibreField σ.region w (T.outField σ.region Vout))).regionChangeIntegral (H.ϑ n) t'
    (ℓ.stepInnerCubes σ \ R) R Λ
    ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
      T.fluctFactor σ.region Φ A w (T.outField σ.region Vout))

section regionChangeTerm

variable (σ : ℓ.StepChoice hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
  (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
  (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
  (Vout : ℓ.stepOutBonds σ.region → G.carrier)

/-- The term of `(Ω_{n+1}, 𝖱, Λ)` does not read the failing bonds of `σ`. -/
@[simp]
theorem regionChangeTerm_setFail (F : Finset (Fin 4 × Site (C.cellNum n))) :
    T.regionChangeTerm (σ.setFail F) R t' Λ Φ w Vout = T.regionChangeTerm σ R t' Λ Φ w Vout :=
  rfl

/-- The term of `(Ω_{n+1}, 𝖱, Λ)` does not read the set `𝖱` of `σ`. -/
@[simp]
theorem regionChangeTerm_setR (R' : Finset (C.s (n + 1) hk).Idx) :
    T.regionChangeTerm (σ.setR R') R t' Λ Φ w Vout = T.regionChangeTerm σ R t' Λ Φ w Vout :=
  rfl

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` does not depend on the failing bonds or the set `𝖱` of the
choice** (Core, `def:step-operation`: the term is indexed by `Ω_{n+1}`, `𝖱` and `Λ_{n+1}`): it is
the integral of the region `Λ` at the step of every choice `(σ.setR R).setFail F` with the region
of `σ`, the set `𝖱` of `σ.setR R` and `Λ_{n+1} = Λ` (every choice with the sets `𝖯`, `𝖰` of `σ`
and the set `𝖱` is of this form, `Label.StepChoice.eq_setFail`).  The label of the step, hence
`Ψ_{n+1}`, `𝒜'` and `V^{(n)}_𝖸`, is that of `σ.toRegion R Λ` (`Label.step_setFail`,
`regionChangeIntegral_setFail`). -/
theorem regionChangeTerm_eq_regionChangeIntegral {F : Finset (Fin 4 × Site (C.cellNum n))}
    (hF : ((σ.setR R).setFail F).newΛ = Λ) :
    T.regionChangeTerm σ R t' Λ Φ w Vout =
      (T.toBoundaryChangeStep ((σ.setR R).setFail F)
          (T.fibreField σ.region w (T.outField σ.region Vout))).regionChangeIntegral (H.ϑ n) t'
        (ℓ.stepInnerCubes σ \ R) R Λ
        ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
          T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) := by
  have h : (((σ.setR R).setFail F).setFail (σ.toRegion R Λ).fail).newΛ =
      ((σ.setR R).setFail F).newΛ :=
    (σ.newΛ_toRegion ⟨F, hF⟩).trans hF.symm
  exact T.regionChangeIntegral_setFail h _ _ _ _ _ _ _

/-- **The term of a union `Λ` which no failing bonds give vanishes** (Core, the remark after
`def:step-operation`): its indicator `𝟏_Λ` is zero (`regionIndicator_eq_zero_of_not_exists`), so
that the sum over `Λ` runs in effect over the regions of the cascade. -/
theorem regionChangeTerm_eq_zero_of_not_exists
    (h : ¬∃ F, C.cascadeRegion hk (ℓ.newΩ hk σ.P σ.Q) R F = Λ) :
    T.regionChangeTerm σ R t' Λ Φ w Vout = 0 :=
  BoundaryChangeStep.regionChangeIntegral_eq_zero_of_not_exists _ h _ _ _ _

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` vanishes where the other factors of the integrand over `A`
vanish on the domain of the integral.** -/
theorem regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero
    (h : ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      T.fluctFactor σ.region Φ A w (T.outField σ.region Vout) = 0) :
    T.regionChangeTerm σ R t' Λ Φ w Vout = 0 := by
  rw [regionChangeTerm, Set.indicator_eq_zero'.2 ?_]
  · exact BoundaryChangeStep.regionChangeIntegral_zero ..
  exact Set.disjoint_left.2 fun A hA hA' ↦ hA (h A hA')

end regionChangeTerm

/-! ### The integral over `A` of one fibre -/

/-- **The integral over `A` of the summand of a region `Λ` after the change of variables of `Λ`**
(Core, the remark after `def:step-operation`; the proof of `lem:step-term`, "The change of
variables"): at a choice `σ` with the region `Ω_{n+1}`, a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a
field `V^{out}_n` and a field `W ∈ 𝒲`, under the hypotheses of `prop:boundary-change` at the step
of `σ.toRegion R Λ` and the reference field of the fibre, the integral over the fluctuations with
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of `𝟏_Λ(A)` times the integrand of `eq:step-identity` is the term of
`(Ω_{n+1}, 𝖱, Λ)` (`regionChangeTerm`), for every threshold `t' ≤ ϑ_n` of the region. -/
theorem integral_regionIndicator_smul_fluctIntegrand_eq {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (σ : ℓ.StepChoice hk)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.stepInnerCubes σ) {t' : ℝ≥0∞}
    (ht' : t' ≤ H.ϑ n) (Λ : Finset (C.r (n + 1) hk).Idx)
    (Φ : GField G (C.cellNum n) → E) (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (h : (T.toBoundaryChangeStep (σ.toRegion R Λ)
      (T.fibreField σ.region w (T.outField σ.region Vout))).Hyp B O) :
    ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        C.regionIndicator hk (ℓ.newΩ hk σ.P σ.Q) R t' Λ
            (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) •
          T.fluctIntegrand σ.region R Φ A w (T.outField σ.region Vout) =
      T.regionChangeTerm σ R t' Λ Φ w Vout := by
  rw [← integral_indicator (measurableSet_fluctDomain _ _), regionChangeTerm]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_))
    ((T.boundaryChangeHolds hB).integral_regionIndicator_smul_eq h le_rfl ht' sdiff_subset hR Λ _
      (fun A hA ↦ Set.mem_of_indicator_ne_zero (right_ne_zero_of_smul hA))
      (fun A ↦ H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout))
      fun A hA ↦ T.stepField_isStepField (σ.toRegion R Λ) hw
        (Set.mem_of_indicator_ne_zero (right_ne_zero_of_smul hA)))
  rw [Set.indicator_smul_apply, T.indicator_fluctIntegrand_eq σ hR]
  exact smul_comm _ _ _

/-- **The factor `𝒥 / 𝒥|_{A=0}` is bounded on the domain of the integral over `A`**, at a field
`W ∈ 𝒲` and a field `V^{out}_n`: it is continuous there (`continuousOn_stepJacobianRatio`), and the
domain is compact (`isCompact_fluctDomain`). -/
theorem exists_abs_stepJacobianRatio_le (Ω : ℓ.newRegions hk)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    ∃ c, ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ c :=
  (isCompact_fluctDomain T.hyp.g_pos _).exists_bound_of_continuousOn
    (H.continuousOn_stepJacobianRatio (T.isStepReferenceFamily Ω Vout) T.hyp.mul_stepRadius_le
      T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl hw)

/-- **The integrand over `A` is bounded on its domain**, at a field `W ∈ 𝒲` and a field
`V^{out}_n`, for a bounded function `Φ`: the tests lie in `[0, 1]` (`stepFluctWeight_mem_Icc`),
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆}` is bounded by the bound of `ζ(Ω^c_{n+1})`, a
finite sum of bounded terms (`stepFieldWeight_le_stepZeta`, `stepZeta_le`), and the Jacobian ratio
is bounded on the domain (`exists_abs_stepJacobianRatio_le`). -/
theorem exists_norm_fluctIntegrand_le {Φ : GField G (C.cellNum n) → E}
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    ∃ M, ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      ‖T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout)‖ ≤ M := by
  obtain ⟨cΦ, hcΦ⟩ := hΦb
  obtain ⟨cJ, hcJ⟩ := T.exists_abs_stepJacobianRatio_le Ω Vout hw
  obtain ⟨cζ, hcζ⟩ : ∃ c, ∀ Vn Vn', H.stepZeta ℓ hk T.g Ω Vn Vn' ≤ c :=
    ⟨_, H.stepZeta_le ℓ hk T.g Ω⟩
  refine ⟨cζ * cJ * cΦ, fun A hA ↦ ?_⟩
  set Vn := H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)
  have h₁ := H.stepFluctWeight_mem_Icc Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A)) Vn
  have h₂ := H.stepFieldWeight_nonneg ℓ Ω T.g Vn (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))
  have h₃ := (H.stepFieldWeight_le_stepZeta ℓ hk T.g Ω Vn
    (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))).trans (hcζ _ _)
  rw [fluctIntegrand, stepFluctIntegrand, stepFluctFactor, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg h₁.1, abs_of_nonneg h₂]
  refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg h₂ (abs_nonneg _)) (norm_nonneg _))
    h₁.2).trans ?_
  have hJ := hcJ A hA
  exact mul_le_mul (mul_le_mul h₃ hJ (abs_nonneg _) (h₂.trans h₃)) (hcΦ _) (norm_nonneg _)
    (mul_nonneg (h₂.trans h₃) ((abs_nonneg _).trans hJ))

/-- **The integrand over `A` is integrable on its domain** (Core, implicit in `thm:step-identity`
and in the proof of `lem:step-term`, which exchanges the sum `1 = Σ_Λ 𝟏_Λ` with the integral over
`A`), at a field `W ∈ 𝒲` and a field `V^{out}_n`, for a bounded Borel function `Φ`: the integrand
is measurable (`aestronglyMeasurable_stepFluctIntegrand`) and bounded on the domain
(`exists_norm_fluctIntegrand_le`: `ζ(Ω^c_{n+1})` is bounded, a finite sum of bounded terms, the
other weights lie in `[0, 1]`, the Jacobian ratio is continuous in `A`, and `Φ` is bounded), and
the domain is compact (`isCompact_fluctDomain`). -/
theorem integrableOn_fluctIntegrand {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    IntegrableOn (fun A ↦ T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) := by
  obtain ⟨M, hM⟩ := T.exists_norm_fluctIntegrand_le hΦb Ω R Vout hw
  exact IntegrableOn.of_bound (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top
    (T.aestronglyMeasurable_stepFluctIntegrand hΦ Ω R Vout hw) M
    ((ae_restrict_iff' (measurableSet_fluctDomain _ _)).2 (Filter.Eventually.of_forall hM))

/-- **The integral over `A` of a term of `eq:step-identity` is the sum over the regions `Λ` of the
terms after the change of variables** (Core, the remark after `def:step-operation`: "the terms of
the new density are formed by inserting `1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}` into a term of
`eq:step-identity`"; the proof of `lem:step-term`, "The change of variables"): at a choice `σ`
with the region `Ω_{n+1}`, a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a field `V^{out}_n` and a field
`W ∈ 𝒲` at which the integrand over `A` is integrable on its domain, under the hypotheses of
`prop:boundary-change` at the step of every `σ.toRegion R Λ` and the reference field of the fibre,

`∫ χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) F(A) dA = Σ_Λ regionChangeTerm`,

the sum over the unions `Λ` of cubes of `𝗋_{n+1}`, for every threshold `t' ≤ ϑ_n` of the regions. -/
theorem integral_fluctIntegrand_eq_sum_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (σ : ℓ.StepChoice hk)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.stepInnerCubes σ) {t' : ℝ≥0∞}
    (ht' : t' ≤ H.ϑ n) (Φ : GField G (C.cellNum n) → E)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout)
    (hI : IntegrableOn (fun A ↦ T.fluctIntegrand σ.region R Φ A w (T.outField σ.region Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)))
    (h : ∀ Λ, (T.toBoundaryChangeStep (σ.toRegion R Λ)
      (T.fibreField σ.region w (T.outField σ.region Vout))).Hyp B O) :
    ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        T.fluctIntegrand σ.region R Φ A w (T.outField σ.region Vout) =
      ∑ Λ, T.regionChangeTerm σ R t' Λ Φ w Vout := by
  have hsum : ∀ A, T.fluctIntegrand σ.region R Φ A w (T.outField σ.region Vout) =
      ∑ Λ, C.regionIndicator hk (ℓ.newΩ hk σ.P σ.Q) R t' Λ
          (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) •
        T.fluctIntegrand σ.region R Φ A w (T.outField σ.region Vout) := fun A ↦ by
    rw [← Finset.sum_smul, C.sum_regionIndicator, one_smul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsum), integral_finsetSum _ fun Λ _ ↦ ?_]
  · exact Finset.sum_congr rfl fun Λ _ ↦
      T.integral_regionIndicator_smul_fluctIntegrand_eq hB σ hR ht' Λ Φ Vout hw (h Λ)
  · exact hI.bdd_smul 1
      (CubeSystem.measurable_regionIndicator_fluctOnBonds _ R T.g t' Λ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ CubeSystem.norm_regionIndicator_le_one)

/-! ### The terms of the step -/

/-- **The integrand of a term of `eq:step-identity` after the change of variables of every region
`Λ`, at every `W ∈ 𝒲`** (Core, `lem:step-term`, "The change of variables"): under the hypotheses
of `prop:boundary-change` on the numbers (`BoundaryChangeNumbers`, which read no choice) and
`Λ_n ⊆ W(Ω_{n+1})`, for a bounded Borel function `Φ`.  Where the plaquette tests of
`Ω^{∼2}_{n+1}` do not vanish at the reference field of the fibre, the hypotheses of the
proposition hold at the step of every region (`hyp_toBoundaryChangeStep`), and the integral over
`A` is the sum of the terms (`integral_fluctIntegrand_eq_sum_regionChangeTerm`); where they
vanish, `χ_{n+1}(Ω_{n+1})` or the other factors of the integrand over `A` vanish
(`fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero`), and both sides are `0`. -/
theorem integrand_eq_sum_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (σ : ℓ.StepChoice hk) (hΛ : ℓ.Λ n ⊆ (T.W σ.region).sites) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.stepInnerCubes σ)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout) :
    T.integrand σ.region R f Φ w (T.outField σ.region Vout) =
      (f (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
          H.stepOuterWeight ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g w
            (T.outField σ.region Vout)) •
        ∑ Λ, T.regionChangeTerm σ R t' Λ Φ w Vout := by
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ)
      (T.fibreField σ.region w (T.outField σ.region Vout)) = 0
  swap
  · rw [integrand, stepIntegrand, T.integral_fluctIntegrand_eq_sum_regionChangeTerm hB σ hR ht' Φ
      Vout hw (T.integrableOn_fluctIntegrand hΦ hΦb σ.region R Vout hw) fun Λ ↦
        T.hyp_toBoundaryChangeStep (σ.toRegion R Λ) (T.boundaryChangeParams hN _ hΛ) hw hP]
  by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) = 0
  · simp only [integrand, stepIntegrand, stepOuterWeight, hχ, zero_mul, mul_zero, zero_smul]
  have h₀ := fun A (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) ↦
    T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero σ hw hP hχ Φ hA
  rw [integrand, stepIntegrand, Finset.sum_eq_zero fun Λ _ ↦
    T.regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero σ R t' Λ Φ w Vout h₀,
    setIntegral_eq_zero_of_forall_eq_zero fun A hA ↦ ?_]
  rw [stepFluctIntegrand]
  exact smul_eq_zero_of_right _ (h₀ A hA)

/-- **A term of `eq:step-identity` after the change of variables of every region `Λ`** (Core,
`lem:step-term`, "The change of variables", and the remark after `def:step-operation`): at a
choice `σ` with the region `Ω_{n+1}` and a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, under the
hypotheses of `prop:boundary-change` on the numbers (`BoundaryChangeNumbers`) and
`Λ_n ⊆ W(Ω_{n+1})`, taken once for all the fields and all the regions `Λ`, for a threshold
`t' ≤ ϑ_n` of the regions and a bounded Borel function `Φ`, the term of `(Ω_{n+1}, 𝖱)` is the
integral over `V^{out}_n` and `W ∈ 𝒲` of the outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`
times the sum over the unions `Λ` of cubes of `𝗋_{n+1}` of the terms of `(Ω_{n+1}, 𝖱, Λ)`
(`regionChangeTerm`). -/
theorem term_eq_integral_sum_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (σ : ℓ.StepChoice hk) (hΛ : ℓ.Λ n ⊆ (T.W σ.region).sites) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.stepInnerCubes σ)
    (f : GField G (C.cellNum (n + 1)) → ℝ) :
    T.term σ.region R f Φ =
      ∫ Vout : ℓ.stepOutBonds σ.region → G.carrier, ∫ w in T.regularSet σ.region Vout,
        (f (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
            H.stepOuterWeight ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g w
              (T.outField σ.region Vout)) •
          ∑ Λ, T.regionChangeTerm σ R t' Λ Φ w Vout
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) :=
  integral_congr_ae (Filter.Eventually.of_forall fun Vout ↦
    setIntegral_congr_fun (measurable_prodMk_right (H.measurableSet_stepRegularSet ℓ T.hLR
      σ.region (T.W σ.region).sites T.V T.ε)) fun _ hw ↦
      T.integrand_eq_sum_regionChangeTerm hB hN σ hΛ ht' hΦ hΦb hR f Vout hw)

end StepIdentitySetting

/-! ### The step identity followed by the change of variables of every region -/

variable {H} in
/-- **`eq:step-identity` followed by the change of variables of every region `Λ`** (Core,
`lem:step-term`, "The change of variables", and the remark after `def:step-operation`; the sums of
`eq:step-term` over `Ω_{n+1}`, `𝖱` and `Λ_{n+1}`): under the hypotheses of `thm:step-identity`
(`integral_labelTest_eq_sum_step`) and those of `prop:boundary-change` on the numbers
(`BoundaryChangeNumbers`) with `Λ_n ⊆ W(Ω_{n+1})` at every region, taken once, for a threshold
`t' ≤ ϑ_n` of the regions,

`∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n = Σ_{Ω_{n+1}} Σ_𝖱 ∫∫ f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} ·
  Σ_{Λ_{n+1}} regionChangeTerm dW dV^{out}_n`,

with `Σ_Λ` still inside the integrals over `W` and `V^{out}_n` (their exchange is a later step),
the term of `(Ω_{n+1}, 𝖱, Λ)` (`StepIdentitySetting.regionChangeTerm`) being taken at a choice
`σ(Ω_{n+1})` of each region; it does not depend on the failing bonds or the set `𝖱` of the choice
(`regionChangeTerm_eq_regionChangeIntegral`). -/
theorem integral_labelTest_eq_sum_regionChangeTerm [NeZero N] {r : ℝ} {L : ℕ}
    {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : ℓ.newRegions hk, ℓ.Λ n ⊆ (T.W Ω).sites) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε))
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c)
    (σ : ℓ.newRegions hk → ℓ.StepChoice hk) (hσ : ∀ Ω, (σ Ω).region = Ω) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
          H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ Ω : ℓ.newRegions hk, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
        ∫ Vout : ℓ.stepOutBonds (σ Ω).region → G.carrier,
          ∫ w in T.regularSet (σ Ω).region Vout,
            (f (H.stepNewField ℓ T.hLR (σ Ω).region w (T.outField (σ Ω).region Vout)) *
                H.stepOuterWeight ℓ T.hLR (σ Ω).region (T.W (σ Ω).region).sites T.V T.g w
                  (T.outField (σ Ω).region Vout)) •
              ∑ Λ, T.regionChangeTerm (σ Ω) R t' Λ Φ w Vout
            ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
  rw [integral_labelTest_eq_sum_step T hΦ hΦb hΦu hreg hf hfb]
  refine Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦ ?_
  have hR' : R ⊆ ℓ.stepInnerCubes (σ Ω) := by
    rw [Label.stepInnerCubes, hσ Ω]
    exact mem_powerset.1 hR
  refine (congrArg (fun Ω' ↦ T.term Ω' R f Φ) (hσ Ω)).symm.trans ?_
  exact T.term_eq_integral_sum_regionChangeTerm hB hN (σ Ω) (hΛ _) ht' hΦ hΦb hR' f

end HistoryTests

end WilsonLoop

end CoreLean

import CoreLean.WilsonLoop.Core.StepOuterFactors

/-!
# The term of a region as an integral over the outer variable — `lem:step-term`

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") writes the variable of the term of a union `Λ = Λ_{n+1}` as `A' = A^in + A'^out`, the
inner variable on `𝖡^in = 𝖻^*(Λ)` and the outer variable on `𝖡^out`, and integrates first over
`A^in`, then over `A'^out` (`def:step-operation`).  This file makes the split measure theory, and
writes the term of a region (`BoundaryChangeStep.regionChangeIntegral`) as an iterated integral,
with a factor which reads only the outer variable and an integral over the inner variable:

`∫_{𝒜'} … dA' = ∫_{𝒜'_out} (outer factor)(A'^out) ∫ χ^{(n)}(Λ)(A') f(A^in + A^out) dA^in dA'^out`.

Two conditions on the inner variable are dropped on the way (ledger #804):

* the condition `g_n ‖A^in(b)‖ < 1/160` of `𝒜'` at the inner bonds: `𝒜'` is the rectangle
  `𝒜'_out × 𝒜` (`innerOuterEquiv_preimage_preDomain`), and the inner factor `𝒜` is dropped where
  `χ^{(n)}(Λ) ≠ 0`, since there `g_n ‖A^in(b)‖ < ϑ_n ≤ (π/2) C₁₂ ε_n < 1/160`;
* the inner half of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the function: where
  `χ^{(n)}(Λ) ≠ 0`, every inner bond is a bond of the test of a cube of `Λ`
  (`exists_mem_refine_mem_deviationBonds`), so that `g_n ‖A^in(b)‖ < ϑ_n ≤ (π/2) C₁₂ ε_n`
  (`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`).  This is the only use of the upper
  bound `ϑ_n ≤ (π/2) C₁₂ ε_n` of `lem:step-term`, as in the Core's last sentence of "The change of
  variables".

## Main definitions

* `HistoryTests.BoundaryChangeStep.outerField`: the outer field `A^out = Ψ_{n+1}(A'^out)` on
  `𝖡^out` (`def:step-operation`).
* `HistoryTests.BoundaryChangeStep.outerPreDomain`: the set `𝒜'_out` of the outer variables
  `A'^out ∈ 𝒜'`.
* `HistoryTests.BoundaryChangeStep.regionChangeIntegrand`: the integrand of the term of a region.
* `HistoryTests.BoundaryChangeStep.regionOuterFactor`: the factors which read only the outer
  variable: `|det DΨ_{n+1}|`, `𝟏_Λ`, `χ^{(n)}(X \ Λ)`, `χ^{(n)c}(𝖱)`, `χ'^{loc}_n(S_{n+1})` and the
  indicator of the outer half of the domain of the function.
* `HistoryTests.BoundaryChangeStep.regionInnerIntegral`: the integral over the inner variable of
  `χ^{(n)}(Λ) f`, over all `A^in`.

## Main statements

* `HistoryTests.BoundaryChangeStep.change_innerOuterFluct`:
  `Ψ_{n+1}(A^in + A'^out) = A^in + A^out`.
* `HistoryTests.BoundaryChangeStep.innerOuterEquiv_preimage_preDomain`: `𝒜' = 𝒜'_out × 𝒜`.
* `CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`: the inner variable lies in the domain
  of the function where `χ_t(Λ) ≠ 0`, for `t ≤ (π/2) C₁₂ ε_n`.
* `HistoryTests.BoundaryChangeStep.regionChangeIntegrand_innerOuterFluct`: the integrand at
  `A^in + A'^out` is the outer factor times `χ^{(n)}(Λ) f`.
* `BoundaryChangeConstants.Holds.integrableOn_regionChangeIntegrand`: the integrand is integrable on
  `𝒜'` (from `prop:boundary-change`(ii) and the change of variables).
* `HistoryTests.BoundaryChangeStep.setIntegral_preDomain_eq`: Fubini's theorem on `𝒜'_out × 𝒜`.
* `BoundaryChangeConstants.Holds.regionChangeIntegral_eq_setIntegral`: **the term of a region as
  an integral over the outer variable of an integral over the inner variable**.

## Implementation notes

* `χ^{(n)}(Λ)` is read at `A' = A^in + A'^out`, as in `eq:step-operation` (the characteristic
  functions at `A'`, `prop:boundary-change`(iii)).  The integral `𝖨` of `def:inner-integral` and
  `lem:inner-mean` read it at `A^in + a` with `a = A^out` (#805); that passage is left to the
  integral over the inner variable.
* The function is `F = 𝟏_{g‖A‖_∞ ≤ r} f`, the form of the term of `(Ω_{n+1}, 𝖱, Λ)`
  (`StepIdentitySetting.regionChangeTerm`), with `f` integrable on the domain.

## References

* Core, `def:step-operation`, the proof of `lem:step-term` ("The change of variables"),
  `prop:boundary-change`, `def:inner-integral`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The inner variable in the domain of the function -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}
  {G : GaugeGroup N} {hG : G.LieInput}
  {Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) →
    LieSpace hG}
  {Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω)
    ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG} {g r : ℝ} {t : ℝ≥0∞}

/-- **Where `χ_t(Λ)` does not vanish the inner variable lies in the domain of the function**
(Core, the proof of `lem:step-term`, "The change of variables": "the bound
`g_n ‖A^in(b)‖ < ϑ_n ≤ (π/2) C₁₂ ε_n` where `χ^{(n)}(Λ_{n+1})` does not vanish puts the inner
variable in the domain of the integral"): every inner bond is a bond of the test of a cube of `Λ`
(`exists_mem_refine_mem_deviationBonds`), so that `g ‖A^in(b)‖ < t ≤ r` there.  The Core's
threshold is `t = ϑ_n` and its radius `r = (π/2) C₁₂ ε_n`. -/
theorem mem_fluctDomain_of_fluctPassProduct_ne_zero (htr : t ≤ ENNReal.ofReal r)
    (h : fluctPassProduct hk t
      (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) ≠ 0) :
    Ain ∈ fluctDomain hG g r := by
  intro u
  obtain ⟨b, hb⟩ := (C.unitBond n hk).surjective u.1
  have hu : C.unitBond n hk b ∈ C.unitStarBondsIn n hk _ _ := hb ▸ u.2
  obtain ⟨h₁, h₂⟩ := Scales.mem_unitStarBondsIn.1 hu
  obtain ⟨c, hc, hbc⟩ := exists_mem_refine_mem_deviationBonds h₁ h₂
  have hlt := ((le_sup hbc).trans_lt (sharpProduct_ne_zero_iff.1 h c hc)).trans_le htr
  rw [fluctMagnitude, Scales.fluctOnBonds_of_mem _ (C.unitStarBondsIn_subset n hk _ _ hu),
    Scales.innerOuterFluct_apply_of_mem_in _ _ hu] at hlt
  obtain rfl : (⟨_, hu⟩ : C.unitStarBondsIn n hk _ _) = u := Subtype.ext hb
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le

end CubeSystem

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂) (Λ : Finset (C.r (S.n + 1) S.hk).Idx)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The outer field -/

/-- **The outer field `A^out = Ψ_{n+1}(A'^out)`** of a step (Core, `def:step-operation`), on the
outer bonds `𝖡^out`: `Ψ_{n+1}` at the outer variable extended by zero, read at the outer bonds.
It vanishes nowhere else (`change_extendFluct_outer`). -/
def outerField (Aout : S.σ.outerBonds Λ → LieSpace S.P.hG) : S.σ.outerBonds Λ → LieSpace S.P.hG :=
  fun u ↦ S.change (extendFluct S.P.hG (S.σ.outerBonds_subset_stepUnitBonds Λ) Aout)
    (bondInclusion (S.σ.outerBonds_subset_stepUnitBonds Λ) u)

variable {Λ} (hΛ : Λ ⊆ C.cascadeStart S.hk S.σ.region S.σ.R)
include hΛ

/-- **`Ψ_{n+1}` maps the outer variables to the outer fields**: `Ψ_{n+1}(A'^out) = A^out`, both
extended by zero, for a union `Λ` in the start of the cascade (`Ψ_{n+1}` is the identity at the
inner bonds). -/
theorem change_extendFluct_outer (Aout : S.σ.outerBonds Λ → LieSpace S.P.hG) :
    S.change (extendFluct S.P.hG (S.σ.outerBonds_subset_stepUnitBonds Λ) Aout) =
      extendFluct S.P.hG (S.σ.outerBonds_subset_stepUnitBonds Λ) (S.outerField Λ Aout) := by
  funext u
  by_cases hu : u.1 ∈ S.σ.innerBonds Λ
  · have hout : u.1 ∉ S.σ.outerBonds Λ :=
      disjoint_left.1 (C.disjoint_unitStarBondsIn_unitStarBondsOut S.n S.hk _ _) hu
    rw [change, stepChange_apply_of_mem_innerBonds H S.P S.σ S.hLR _ _ _ _ hΛ _ hu,
      extendFluct_apply_of_notMem _ _ hout, extendFluct_apply_of_notMem _ _ hout]
  · rw [extendFluct_apply_of_mem _ _ (show u.1 ∈ S.σ.outerBonds Λ from mem_sdiff.2 ⟨u.2, hu⟩)]
    rfl

variable (Ain : S.σ.innerBonds Λ → LieSpace S.P.hG) (Aout : S.σ.outerBonds Λ → LieSpace S.P.hG)

/-- **`Ψ_{n+1}(A^in + A'^out) = A^in + A^out`** (Core, the proof of `lem:step-term`, "The change of
variables": "`A = A^in + A^out` with `A^out = Ψ_{n+1}(A')` on the other bonds"), for a union `Λ`
in the start of the cascade. -/
theorem change_innerOuterFluct :
    S.change (S.σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      S.σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout) := by
  rw [change, stepChange_innerOuterFluct H S.P S.σ S.hLR _ _ _ _ _ _ hΛ, ← change,
    S.change_extendFluct_outer hΛ,
    Label.StepChoice.innerOuterFluct, add_comm (extendFluct S.P.hG _ Ain)]

omit hΛ

/-! ### The set `𝒜'` as a rectangle -/

variable (Λ) in
/-- **The set `𝒜'_out` of the outer variables of `𝒜'`**: the `A'^out` on `𝖡^out` whose extension
by zero lies in `𝒜'`.  With `A^in` in `𝒜`, these are the points of `𝒜'`
(`innerOuterEquiv_preimage_preDomain`). -/
def outerPreDomain : Set (S.σ.outerBonds Λ → LieSpace S.P.hG) :=
  extendFluct S.P.hG (S.σ.outerBonds_subset_stepUnitBonds Λ) ⁻¹' S.preDomain

include hΛ in
/-- **`𝒜'` is the rectangle `𝒜'_out × 𝒜`** in the variables `(A'^out, A^in)` (Core,
`prop:boundary-change`, the proof of `lem:step-term`), for a union `Λ` in the start of the
cascade: at an inner bond `Ψ_{n+1}(A')` is `A^in`, and the condition `g_n ‖A^in(b)‖ < 1/160` of
`𝒜` implies the condition `g_n ‖A'(b)‖ < 1/64`. -/
theorem innerOuterEquiv_preimage_preDomain :
    S.σ.innerOuterEquiv S.P.hG Λ ⁻¹' S.preDomain = S.outerPreDomain Λ ×ˢ boundaryDomain S.g := by
  have h64 : ∀ {Ain : S.σ.innerBonds Λ → LieSpace S.P.hG} {Aout : S.σ.outerBonds Λ → _},
      (∀ u, S.g * ‖val (S.σ.innerOuterFluct S.P.hG Λ Ain Aout u)‖ < 1 / 64) ↔
        (∀ u, S.g * ‖val (Ain u)‖ < 1 / 64) ∧ ∀ u, S.g * ‖val (Aout u)‖ < 1 / 64 :=
    S.σ.forall_innerOuterFluct_mem_iff (s := {x | S.g * ‖val x‖ < 1 / 64})
  ext ⟨Aout, Ain⟩
  rw [Set.mem_preimage, Label.StepChoice.innerOuterEquiv_apply, Set.mem_prod, outerPreDomain,
    Set.mem_preimage, ← Label.StepChoice.innerOuterFluct_zero_left]
  dsimp only
  rw [preDomain, stepPreDomain_eq, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_preimage, ← change, S.change_innerOuterFluct hΛ, S.change_innerOuterFluct hΛ,
    Label.StepChoice.innerOuterFluct_mem_boundaryDomain_iff,
    Label.StepChoice.innerOuterFluct_mem_boundaryDomain_iff]
  simp only [Set.mem_ofPred_eq, h64]
  have h0 : (0 : S.σ.innerBonds Λ → LieSpace S.P.hG) ∈ boundaryDomain S.g := fun _ ↦ by simp
  have h0' : ∀ u, S.g * ‖val ((0 : S.σ.innerBonds Λ → LieSpace S.P.hG) u)‖ < 1 / 64 := by simp
  exact ⟨fun ⟨⟨_, ho⟩, hi, hf⟩ ↦ ⟨⟨⟨h0', ho⟩, h0, hf⟩, hi⟩,
    fun ⟨⟨⟨_, ho⟩, _, hf⟩, hi⟩ ↦ ⟨⟨fun u ↦ (hi u).trans (by norm_num), ho⟩, hi, hf⟩⟩

/-! ### The integrand -/

variable (Λ) in
/-- **The integrand of the term of a region** (`regionChangeIntegral`):
`|det DΨ_{n+1}(A')| 𝟏_Λ(A') χ^{(n)}(X)(A') χ^{(n)c}(R)(A') χ'^{loc}_n(S_{n+1})(A')
F(Ψ_{n+1}(A'))`. -/
def regionChangeIntegrand (t t' : ℝ≥0∞) (X R : Finset (C.s (S.n + 1) S.hk).Idx)
    (F : (S.unitBonds → LieSpace S.P.hG) → E) (A' : S.unitBonds → LieSpace S.P.hG) : E :=
  |(fderiv ℝ S.change A').det| •
    (C.regionIndicator S.hk S.σ.region R t' Λ (fluctMagnitude S.g (S.fluct A')) *
      (fluctPassProduct S.hk t (fluctMagnitude S.g (S.fluct A')) X *
        fluctFailProduct S.hk t (fluctMagnitude S.g (S.fluct A')) R *
        localDeviationProduct S.hk H.κs (H.ϑ S.n) S.g (S.fluct A') S.localisedField
          S.referenceField S.testCubes)) •
    F (S.change A')

theorem regionChangeIntegral_eq_setIntegral_integrand (t t' : ℝ≥0∞)
    (X R : Finset (C.s (S.n + 1) S.hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegral t t' X R Λ F =
      ∫ A' in S.preDomain, S.regionChangeIntegrand Λ t t' X R F A' :=
  rfl

variable (Λ) in
/-- **The factor of the term of a region which reads only the outer variable** (Core,
`def:step-operation`, `eq:step-operation`; the proof of `lem:step-term`): at the outer variable
`A'^out`, the Jacobian `|det DΨ_{n+1}(A'^out)|`, `𝟏_Λ`, `χ^{(n)}(X \ Λ)`, `χ^{(n)c}(𝖱)` and
`χ'^{loc}_n(S_{n+1})`, each read at the outer bonds, and the indicator of the outer half of the
domain `g_n ‖A‖_∞ ≤ r` of the function, at the outer field `A^out`.  The Core's set is
`X = Ω^{∼-1}_{n+1} \ 𝖱`, its thresholds `t = ϑ_n`, `t' = ϑ_n/K_m`, and its radius
`r = (π/2) C₁₂ ε_n`. -/
def regionOuterFactor (t t' : ℝ≥0∞) (X R : Finset (C.s (S.n + 1) S.hk).Idx) (r : ℝ)
    (Aout : S.σ.outerBonds Λ → LieSpace S.P.hG) : ℝ :=
  |(fderiv ℝ S.change (extendFluct S.P.hG (S.σ.outerBonds_subset_stepUnitBonds Λ) Aout)).det| *
    (C.regionIndicator S.hk S.σ.region R t' Λ
        (fluctMagnitude S.g (C.fluctOnBonds S.n S.hk _ Aout)) *
      (fluctPassProduct S.hk t (fluctMagnitude S.g (C.fluctOnBonds S.n S.hk _ Aout))
          (X \ refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ) *
        fluctFailProduct S.hk t (fluctMagnitude S.g (C.fluctOnBonds S.n S.hk _ Aout)) R *
        localDeviationProduct S.hk H.κs (H.ϑ S.n) S.g (C.fluctOnBonds S.n S.hk _ Aout)
          S.localisedField S.referenceField S.testCubes)) *
    (fluctDomain S.P.hG S.g r).indicator 1 (S.outerField Λ Aout)

variable (Λ) in
/-- **The integral over the inner variable** of the term of a region (Core, `def:step-operation`,
the proof of `lem:step-term`): at the outer variable `A'^out`,
`∫ χ^{(n)}_t(Λ)(A^in + A'^out) f(A^in + A^out) dA^in`, over all `A^in` on `𝖡^in`, the function
read at the field `A^in + A^out` with the outer field `A^out = Ψ_{n+1}(A'^out)`.  It is the form
of `def:inner-integral` before `χ^{(n)}(Λ)` is read at `A^in + a` (#805). -/
def regionInnerIntegral (t : ℝ≥0∞) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : S.σ.outerBonds Λ → LieSpace S.P.hG) : E :=
  ∫ Ain, fluctPassProduct S.hk t
      (fluctMagnitude S.g (S.fluct (S.σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ) •
    f (S.σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))

include hΛ in
/-- **The integrand at `A' = A^in + A'^out` is the outer factor times `χ^{(n)}(Λ) f`** (Core,
`def:step-operation` and the remark after it, the proof of `lem:step-term`), for a union `Λ` in
the start of the cascade, a set `X ⊇ Λ` of cubes, a function `F = 𝟏_{g ‖A‖_∞ ≤ r} f` and a
threshold `t ≤ r`: the factors but `χ^{(n)}(Λ)` read the outer variable
(`Core/StepOuterFactors.lean`), and where `χ^{(n)}(Λ) ≠ 0` the inner half of the indicator is one
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`). -/
theorem regionChangeIntegrand_innerOuterFluct {t : ℝ≥0∞} {r : ℝ} (htr : t ≤ ENNReal.ofReal r)
    (t' : ℝ≥0∞) {X : Finset (C.s (S.n + 1) S.hk).Idx}
    (hX : refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ ⊆ X)
    (R : Finset (C.s (S.n + 1) S.hk).Idx) (f : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegrand Λ t t' X R ((fluctDomain S.P.hG S.g r).indicator f)
        (S.σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      S.regionOuterFactor Λ t t' X R r Aout •
        (fluctPassProduct S.hk t
            (fluctMagnitude S.g (S.fluct (S.σ.innerOuterFluct S.P.hG Λ Ain Aout)))
            (refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ) •
          f (S.σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))) := by
  classical
  have hfl : S.fluct (S.σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      C.fluctOnBonds S.n S.hk _ (C.innerOuterFluct S.n S.hk S.P.hG _ _ Ain Aout) := rfl
  rw [regionChangeIntegrand, S.change_innerOuterFluct hΛ, change,
    fderiv_stepChange_innerOuterFluct H S.P S.σ S.hLR _ _ _ _ _ _ hΛ, hfl,
    CubeSystem.regionIndicator_innerOuterFluct,
    CubeSystem.fluctPassProduct_innerOuterFluct_eq_mul _ _ _ _ hX,
    S.σ.localDeviationProduct_innerOuterFluct hΛ]
  rcases eq_or_ne (C.regionIndicator S.hk S.σ.region R t' Λ
    (fluctMagnitude S.g (C.fluctOnBonds S.n S.hk _ Aout))) 0 with hi | hi
  · simp [regionOuterFactor, hi]
  rw [CubeSystem.fluctFailProduct_innerOuterFluct _ _ _ _
    (CubeSystem.subset_cascadeStart_of_regionIndicator_ne_zero hi)]
  rcases eq_or_ne (fluctPassProduct S.hk t
    (fluctMagnitude S.g
      (C.fluctOnBonds S.n S.hk _ (C.innerOuterFluct S.n S.hk S.P.hG _ _ Ain Aout)))
    (refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ)) 0 with hχ | hχ
  · simp [hχ]
  have hin := CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr hχ
  rw [Set.indicator_apply, Label.StepChoice.innerOuterFluct_mem_fluctDomain_iff, regionOuterFactor,
    Set.indicator_apply]
  simp only [hin, true_and]
  split_ifs
  · simp only [smul_smul, Pi.one_apply, mul_one]
    congr 1
    ring
  · simp

/-! ### Fubini's theorem on `𝒜'` -/

include hΛ in
/-- **The integral over `𝒜'` as an integral over the outer variable of an integral over the inner
variable** (Core, the proof of `lem:step-term`, "The change of variables"): for a union `Λ` in the
start of the cascade and a function `φ` integrable on `𝒜'`,
`∫_{𝒜'} φ = ∫_{𝒜'_out} ∫_𝒜 φ(A^in + A'^out) dA^in dA'^out`, by the split
`𝖻^*(Ω_{n+1}) = 𝖡^out ⊔ 𝖡^in`, which preserves the volume, the rectangle `𝒜' = 𝒜'_out × 𝒜`, and
Fubini's theorem. -/
theorem setIntegral_preDomain_eq {φ : (S.unitBonds → LieSpace S.P.hG) → E}
    (hφ : IntegrableOn φ S.preDomain) :
    ∫ A' in S.preDomain, φ A' =
      ∫ Aout in S.outerPreDomain Λ, ∫ Ain in boundaryDomain S.g,
        φ (S.σ.innerOuterFluct S.P.hG Λ Ain Aout) := by
  have he := S.σ.measurePreserving_innerOuterEquiv (hG := S.P.hG) (Λ := Λ)
  have hemb := (S.σ.innerOuterEquiv S.P.hG Λ).toHomeomorph.measurableEmbedding
  rw [← he.setIntegral_preimage_emb hemb, S.innerOuterEquiv_preimage_preDomain hΛ,
    Measure.volume_eq_prod, setIntegral_prod]
  · simp only [Label.StepChoice.innerOuterEquiv_apply]
  · rw [← Measure.volume_eq_prod, ← S.innerOuterEquiv_preimage_preDomain hΛ]
    exact (he.integrableOn_comp_preimage hemb).2 hφ

end HistoryTests.BoundaryChangeStep

namespace BoundaryChangeConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  (h : B.Holds O H eM₁ R₂) {S : H.BoundaryChangeStep eM₁ R₂} (hS : S.Hyp B O)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
include h hS

/-- **The integrand of the term of a region is integrable on `𝒜'`** (Core, implicit in the proof
of `lem:step-term`, which integrates over the inner variable first), for a function `F`
integrable on `𝒜`: `|det DΨ_{n+1}| F ∘ Ψ_{n+1}` is integrable on `𝒜'` by the change of variables
under the diffeomorphism `Ψ_{n+1}` of `𝒜'` onto `𝒜` (`prop:boundary-change`(ii)), and the other
factors are Borel functions with values in `[0, 1]`. -/
theorem integrableOn_regionChangeIntegrand (t t' : ℝ≥0∞) (X R : Finset (C.s (S.n + 1) S.hk).Idx)
    (Λ : Finset (C.r (S.n + 1) S.hk).Idx) {F : (S.unitBonds → LieSpace S.P.hG) → E}
    (hF : IntegrableOn F (boundaryDomain S.g)) :
    IntegrableOn (S.regionChangeIntegrand Λ t t' X R F) S.preDomain := by
  have hd := ((h.isDiffeomorphOn S hS).integrableOn_iff (by simp) volume F).1 hF
  have ha := fun b ↦ measurable_fluctMagnitude_fluctOnBonds (hG := S.P.hG)
    (T := S.unitBonds) (hn := S.hk) S.g b
  have hm : Measurable fun A' : S.unitBonds → LieSpace S.P.hG ↦
      C.regionIndicator S.hk S.σ.region R t' Λ (fluctMagnitude S.g (S.fluct A')) *
        (fluctPassProduct S.hk t (fluctMagnitude S.g (S.fluct A')) X *
          fluctFailProduct S.hk t (fluctMagnitude S.g (S.fluct A')) R *
          localDeviationProduct S.hk H.κs (H.ϑ S.n) S.g (S.fluct A') S.localisedField
            S.referenceField S.testCubes) :=
    (CubeSystem.measurable_regionIndicator_fluctOnBonds _ R S.g t' Λ).mul
      (((measurable_fluctPassProduct ha t X).mul (measurable_fluctFailProduct ha t R)).mul
        (measurable_localDeviationProduct (H.ϑ S.n) S.g
          (fun b ↦ (Scales.continuous_fluctOnBonds_apply b).measurable) measurable_const
          measurable_const _))
  refine (Integrable.bdd_smul hd 1 hm.aestronglyMeasurable (ae_of_all _ fun A' ↦ ?_)).congr
    (ae_of_all _ fun A' ↦ smul_comm _ _ _)
  obtain ⟨h₁, h₁'⟩ := fluctPassProduct_mem_Icc (hk := S.hk) t (fluctMagnitude S.g (S.fluct A')) X
  obtain ⟨h₂, h₂'⟩ := fluctFailProduct_mem_Icc (hk := S.hk) t (fluctMagnitude S.g (S.fluct A')) R
  obtain ⟨h₃, h₃'⟩ : localDeviationProduct S.hk H.κs (H.ϑ S.n) S.g (S.fluct A') S.localisedField
      S.referenceField S.testCubes ∈ Set.Icc (0 : ℝ) 1 :=
    softProduct_mem_Icc ..
  have h₀ := CubeSystem.regionIndicator_nonneg (C := C) (hk := S.hk) (Ω := S.σ.region) (R := R)
    (t := t') (Λ := Λ) (a := fluctMagnitude S.g (S.fluct A'))
  have h₀' := CubeSystem.regionIndicator_le_one (C := C) (hk := S.hk) (Ω := S.σ.region) (R := R)
    (t := t') (Λ := Λ) (a := fluctMagnitude S.g (S.fluct A'))
  have hp := mul_nonneg (mul_nonneg h₁ h₂) h₃
  have hp' := (mul_le_of_le_one_left h₃ ((mul_le_of_le_one_left h₂ h₁').trans h₂')).trans h₃'
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ hp)]
  exact (mul_le_of_le_one_left hp h₀').trans hp'

/-- **The term of a region as an integral over the outer variable of an integral over the inner
variable** (Core, `def:step-operation`, `eq:step-operation`; the proof of `lem:step-term`, "The
change of variables"): for a union `Λ` in the start of the cascade, a threshold `t ≤ ϑ_n` of the
tests, under the hypothesis `ϑ_n ≤ (π/2) C₁₂ ε_n` of `lem:step-term`, any threshold `t'` of the
region, a set `X ⊇ Λ` of cubes (the Core's `Ω^{∼-1}_{n+1} \ 𝖱`), a set `R` and a function `f`
integrable on the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, the term of `Λ` with the function
`F = 𝟏_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} f` is
`∫_{𝒜'_out} (outer factor)(A'^out) ∫ χ^{(n)}_t(Λ)(A^in + A'^out) f(A^in + A^out) dA^in dA'^out`.

Two conditions on the inner variable are dropped (#804): the condition `g_n ‖A^in‖_∞ < 1/160` of
`𝒜'`, and the inner half of the domain of `f`.  Where `χ^{(n)}_t(Λ) ≠ 0`,
`g_n ‖A^in(b)‖ < t ≤ ϑ_n ≤ (π/2) C₁₂ ε_n < 1/160` at every inner bond
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`); this is the only use of
`ϑ_n ≤ (π/2) C₁₂ ε_n`.  `χ^{(n)}(Λ)` is read at `A' = A^in + A'^out`, as in `eq:step-operation`;
its reading at `A^in + a` in `def:inner-integral` is left to the integral over the inner variable
(#805). -/
theorem regionChangeIntegral_eq_setIntegral_outerPreDomain {Λ : Finset (C.r (S.n + 1) S.hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart S.hk S.σ.region S.σ.R) {t : ℝ≥0∞} (ht : t ≤ H.ϑ S.n)
    (hϑ : H.ϑ S.n ≤ ENNReal.ofReal (H.stepRadius O S.n)) (t' : ℝ≥0∞)
    {X : Finset (C.s (S.n + 1) S.hk).Idx}
    (hX : refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ ⊆ X)
    (R : Finset (C.s (S.n + 1) S.hk).Idx) {f : (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : IntegrableOn f (fluctDomain S.P.hG S.g (H.stepRadius O S.n))) :
    S.regionChangeIntegral t t' X R Λ ((fluctDomain S.P.hG S.g (H.stepRadius O S.n)).indicator f) =
      ∫ Aout in S.outerPreDomain Λ, S.regionOuterFactor Λ t t' X R (H.stepRadius O S.n) Aout •
        S.regionInnerIntegral Λ t f Aout := by
  have htr := ht.trans hϑ
  have hF : IntegrableOn ((fluctDomain S.P.hG S.g (H.stepRadius O S.n)).indicator f)
      (boundaryDomain S.g) :=
    ((integrable_indicator_iff (measurableSet_fluctDomain _ _)).2 hf).integrableOn
  rw [S.regionChangeIntegral_eq_setIntegral_integrand,
    S.setIntegral_preDomain_eq hΛ (h.integrableOn_regionChangeIntegrand hS t t' X R Λ hF)]
  refine congrArg (fun φ : (S.σ.outerBonds Λ → LieSpace S.P.hG) → E ↦
    ∫ Aout in S.outerPreDomain Λ, φ Aout) (funext fun Aout ↦ ?_)
  simp only [S.regionChangeIntegrand_innerOuterFluct hΛ _ Aout htr t' hX R f]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun Ain hAin ↦ ?_, integral_smul,
    HistoryTests.BoundaryChangeStep.regionInnerIntegral]
  have hχ : fluctPassProduct S.hk t
      (fluctMagnitude S.g (S.fluct (S.σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (S.n + 1) S.hk) (C.r (S.n + 1) S.hk) Λ) = 0 := by
    by_contra hχ
    exact hAin (hS.fluctDomain_subset_boundaryDomain
      (CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr hχ))
  rw [hχ, zero_smul, smul_zero]

end BoundaryChangeConstants.Holds

end WilsonLoop

end CoreLean

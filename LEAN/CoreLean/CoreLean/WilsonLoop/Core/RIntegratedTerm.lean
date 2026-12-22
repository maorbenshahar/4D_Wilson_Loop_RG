import CoreLean.WilsonLoop.Core.RIntegratedFields
import CoreLean.WilsonLoop.Core.RTerm
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConst

/-!
# The part of `𝐑` on a term, the first class integrated out

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) on a
term `τ_t`, for treated components `𝒳` and a first class `𝒳₁ ⊂ 𝒳`, is by `lem:r-term` and
`lem:box-slice` a term of the new label, whose fields and measure are those of
`Core/RIntegratedFields.lean`, with the integrand
`∏_{X ∈ 𝒳₁} χ_n(X^{∼-6}) ∏_{Y ∈ 𝒳 ∖ 𝒳₁} (1 - χ_n(Y^{∼-6})) ∏_{X ∈ 𝒳} w^r_X(V_n^{u_V})/𝒩^r_X`
at the new field `V_n`, times the integral over the old fields of the first class (`𝐓'_n(X)` of
`thm:r-operation`(v), the data `DensityTerm.ComponentForm.ROperationData`) of the old integrand with
the factors `Π^Θ_X` and `1 - P_X` of the operation.  This file forms the term.

`CoreTerm.rOperationTerm` forms the same part with the old fields of the first class among its
fields, although the new label has no such fields: it has no component form.  The term here has one
(`rComponentForm`).

## Main definitions

Let `D` be the integrals over the old fields of the components, for a component form `f` of `τ_t`.

* `DensityTerm.ComponentForm.ROperationData.rWeight`: the density which multiplies the old
  integrand.
* `DensityTerm.ComponentForm.ROperationData.rIntegrand F`: the integrand formed from a function `F`
  of the old fields.
* `DensityTerm.ComponentForm.ROperationData.rIntegratedTerm`: the term.
* `DensityTerm.ComponentForm.ROperationData.rComponentForm`: its component form.
* `DensityTerm.ComponentForm.ROperationData.rCarried W`: the carried factor `W` after the operation.

## Main statements

* `isPositive_rIntegratedTerm`: the new term is positive if the old one is.
* `norm_rIntegrand_le`: a bound of `F` times the factors of the operation at the old fields over a
  new field bounds the new integrand there, up to the masses of the integrals.
* `integrand_mul_rCarried`: the new integrand times the carried factor is the new integrand of `F
  W`.
* `norm_rCarried_le`: the carried factor keeps its bound.

## Implementation notes

* **Measurability.**  `w^r_X(V^{u_V})/𝒩^r_X` (`Label.boxDensity`) is a Borel function under
  hypotheses (`Label.measurable_boxDensity`), which hold for the terms of the construction.  The
  term is defined for all numbers, so it takes `measurableOrConst` of this density (`rBoxDensity`),
  equal to it under these hypotheses (`rBoxDensity_eq`).
* The factor of the box of a component of the second class has the same formula: on the slice of
  `G_r`, which carries the measure of the new fields, `u_V = 1`.

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `thm:r-operation`(i), (v),
  `def:density`(iv).
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The densities of the boxes -/

namespace Label

variable (ℓ : Label C n) (P : ROperationParams) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The product of the densities of the boxes** `∏_{X ∈ 𝒳} w^r_X(V^{u_V})/𝒩^r_X` (Core,
`lem:box-slice`, `lem:r-term`), each replaced by `0` if it is not a Borel function. -/
def rBoxDensity (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (V : GField G (C.cellNum n)) : ℝ :=
  ∏ X ∈ 𝒳, measurableOrConst (ℓ.boxDensity P X 𝔫 (r X) s) 0 V

variable (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

@[fun_prop]
theorem measurable_rBoxDensity : Measurable (ℓ.rBoxDensity P 𝔫 r s 𝒳) :=
  Finset.measurable_fun_prod _ fun _ _ ↦ measurable_measurableOrConst _ _

theorem rBoxDensity_nonneg [NeZero N] (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.rBoxDensity P 𝔫 r s 𝒳 V :=
  prod_nonneg fun X _ ↦ measurableOrConst_mem (f := ℓ.boxDensity P X 𝔫 (r X) s) (s := Set.Ici 0)
    (fun V ↦ boxDensity_nonneg V) Set.self_mem_Ici V

variable {ℓ P 𝔫 r s 𝒳}

theorem rBoxDensity_eq [NeZero N] (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (V : GField G (C.cellNum n)) :
    ℓ.rBoxDensity P 𝔫 r s 𝒳 V = ∏ X ∈ 𝒳, ℓ.boxDensity P X 𝔫 (r X) s V :=
  prod_congr rfl fun X hX ↦ congrFun
    (measurableOrConst_of_measurable (measurable_boxDensity (H X hX)) 0) V

/-- A bound of the density of every box bounds their product. -/
theorem rBoxDensity_le [NeZero N] {k : ℝ} (hk : 0 ≤ k) {V : GField G (C.cellNum n)}
    (h : ∀ X ∈ 𝒳, ℓ.boxDensity P X 𝔫 (r X) s V ≤ k) : ℓ.rBoxDensity P 𝔫 r s 𝒳 V ≤ k ^ #𝒳 := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun X _ ↦ ?_) fun X hX ↦ ?_
  · exact measurableOrConst_mem (f := ℓ.boxDensity P X 𝔫 (r X) s) (s := Set.Ici 0)
      (fun V ↦ boxDensity_nonneg V) Set.self_mem_Ici V
  · by_cases hm : Measurable (ℓ.boxDensity P X 𝔫 (r X) s)
    · rw [measurableOrConst_of_measurable hm]
      exact h X hX
    · rwa [measurableOrConst_of_not_measurable hm]

end Label

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ρ : t.label.RChoice)

/-! ### The integrand -/

variable {ρ} in
/-- **The factors of the operation** at a field of the new term and the coordinates of the integrals
over the first class (Core, `lem:r-term`): the tests of the two classes and the densities of the
boxes at the new field `V_n`, and the factors `Π^Θ_X`, `1 - P_X` of `τ_{t,𝒳}` at the old fields. -/
def rFactor (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ) (β : D.RCoord ρ) : ℝ :=
  t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
    t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
      t.rDecompositionWeight P hL 𝔫 r s ρ.treated (D.oldPoint y β)

theorem measurable_rFactor : Measurable fun p : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ ×
    D.RCoord ρ ↦ D.rFactor hL 𝔫 r s p.1 p.2 := by
  have hV : Measurable fun p : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ × D.RCoord ρ ↦
    D.rBlock p.1 := (D.measurable_rBlock _ ρ).comp measurable_fst
  have h₁ := (t.label.measurable_componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests).comp hV
  have h₂ := (t.label.measurable_rBoxDensity P 𝔫 r s ρ.treated).comp hV
  have h₃ := (t.measurable_rDecompositionWeight P hL 𝔫 r s ρ.treated).comp
    (D.measurable_oldPoint (C.lt_L_mul_R_of_le_L hL n) ρ)
  exact (h₁.mul h₂).mul h₃

variable {ρ} in
theorem rFactor_nonneg [NeZero N] (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ)
    (β : D.RCoord ρ) : 0 ≤ D.rFactor hL 𝔫 r s y β :=
  mul_nonneg (mul_nonneg (t.label.componentsWeight_nonneg ..) (t.label.rBoxDensity_nonneg ..))
    (t.rDecompositionWeight_nonneg P hL 𝔫 r s ρ.treated _)

variable {ρ} in
/-- **The density of the operation**: its factors times the Jacobians of the integrals. -/
def rWeight (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ) (β : D.RCoord ρ) : ℝ :=
  D.rFactor hL 𝔫 r s y β * D.rDens (D.rBlock y) β

theorem measurable_rWeight : Measurable fun p : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ ×
    D.RCoord ρ ↦ D.rWeight hL 𝔫 r s p.1 p.2 := by
  have hV : Measurable fun p : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ × D.RCoord ρ ↦
    D.rBlock p.1 := (D.measurable_rBlock _ ρ).comp measurable_fst
  have h := measurable_coe_nnreal_real.comp
    ((D.measurable_rDens ρ).comp (hV.prodMk measurable_snd))
  exact (D.measurable_rFactor hL 𝔫 r s ρ).mul h

variable {ρ} in
theorem rWeight_nonneg [NeZero N] (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ)
    (β : D.RCoord ρ) : 0 ≤ D.rWeight hL 𝔫 r s y β :=
  mul_nonneg (D.rFactor_nonneg hL 𝔫 r s y β) (NNReal.coe_nonneg _)

variable {ρ} in
/-- **The new integrand** formed from a function `F` of the old fields (Core, `lem:r-term`,
`thm:r-operation`(v)): the integral over the old fields of the first class of `F` times the density
of the operation. -/
def rIntegrand (F : t.Field → ℂ) (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ) : ℂ :=
  ∫ β, F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) ∂D.rν ρ

theorem measurable_rIntegrand {F : t.Field → ℂ} (hF : Measurable F) :
    Measurable (D.rIntegrand hL 𝔫 r s (ρ := ρ) F) :=
  ((hF.comp (D.measurable_oldPoint _ ρ)).mul (Complex.measurable_ofReal.comp
    (D.measurable_rWeight hL 𝔫 r s ρ))).stronglyMeasurable.integral_prod_right'.measurable

/-! ### The term and its component form -/

/-- **The part `(𝒳, 𝒳₁)` of `𝐑` on a term, the first class integrated out** (Core,
`def:r-operation`, `lem:r-term`, `thm:r-operation`(i), (v)). -/
def rIntegratedTerm : DensityTerm C G n where
  Field := f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ
  measure := f.rMeasure P (C.lt_L_mul_R_of_le_L hL n) ρ r
  toBlock := D.rBlock
  measurable_toBlock := D.measurable_rBlock _ ρ
  integrand := D.rIntegrand hL 𝔫 r s t.integrand
  measurable_integrand := D.measurable_rIntegrand hL 𝔫 r s ρ t.measurable_integrand
  label := t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

theorem integrand_rIntegratedTerm :
    (D.rIntegratedTerm hL 𝔫 r s ρ).integrand = D.rIntegrand hL 𝔫 r s t.integrand :=
  rfl

/-- **The new term has a component form** (Core, `def:density`(iv), `thm:r-operation`(v)), by
construction: its fields are the Haar distributed field `V_n` and the fields of the components of
the new label. -/
def rComponentForm : (D.rIntegratedTerm hL 𝔫 r s ρ).ComponentForm where
  Φ Y := f.RField P ρ Y
  τ Y := f.rτ P ρ r Y
  split := MeasurableEquiv.refl _
  measurePreserving_split := MeasurePreserving.id _
  rest := D.rRest _
  measurable_rest := D.measurable_rRest _ ρ
  toBlock_eq _ := rfl
  rest_congr Y _ _ h _ hb := D.rRest_congr _ ρ Y h (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2

open scoped ComplexOrder in
/-- **The new term is positive if the old one is** (Core, `lem:r-integrals`). -/
theorem isPositive_rIntegratedTerm [NeZero N] (ht : t.IsPositive) :
    (D.rIntegratedTerm hL 𝔫 r s ρ).IsPositive := fun y ↦
  integral_nonneg fun β ↦ mul_nonneg (ht _) (Complex.zero_le_real.2 (D.rWeight_nonneg hL 𝔫 r s y β))

/-! ### Bounds -/

variable {hL 𝔫 r s ρ}

variable (P) in
/-- The integral of the density of the integrals over the first class is finite if their masses are
bounded. -/
theorem lintegral_rDens_le {m : ℝ≥0} (hm : ∀ X : ρ.first, ∀ W, (D.first X.2).mass W ≤ m)
    (V : GField G (C.cellNum n)) : ∫⁻ β, D.rDens V β ∂D.rν ρ ≤ (m ^ #ρ.first : ℝ≥0) := by
  rw [lintegral_rDens, ENNReal.coe_pow]
  refine (prod_le_prod fun X _ ↦ hm X _).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_coe]

theorem integrable_rDens {m : ℝ≥0} (hm : ∀ X : ρ.first, ∀ W, (D.first X.2).mass W ≤ m)
    (V : GField G (C.cellNum n)) : Integrable (fun β ↦ (D.rDens V β : ℝ)) (D.rν ρ) := by
  refine ⟨(measurable_coe_nnreal_real.comp
    ((D.measurable_rDens ρ).comp measurable_prodMk_left)).aestronglyMeasurable, ?_⟩
  simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal NNReal.zero_le_coe,
    ENNReal.ofReal_coe_nnreal]
  exact (D.lintegral_rDens_le P hm V).trans_lt ENNReal.coe_lt_top

theorem integral_rDens_le {m : ℝ≥0} (hm : ∀ X : ρ.first, ∀ W, (D.first X.2).mass W ≤ m)
    (V : GField G (C.cellNum n)) : ∫ β, (D.rDens V β : ℝ) ∂D.rν ρ ≤ m ^ #ρ.first := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ NNReal.zero_le_coe)
    (D.integrable_rDens hm V).1]
  simp only [ENNReal.ofReal_coe_nnreal]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((D.lintegral_rDens_le P hm V).trans_eq
    (by rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]))

variable {F : t.Field → ℂ} {B : ℝ} {m : ℝ≥0} {y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ}

variable (hm : ∀ X : ρ.first, ∀ W, (D.first X.2).mass W ≤ m)
  (hF : ∀ β, D.rDens (D.rBlock y) β ≠ 0 → ‖F (D.oldPoint y β)‖ * D.rFactor hL 𝔫 r s y β ≤ B)

include hF in
/-- The function under the integral over the first class is at most `B` times the density of the
integrals, if `F` times the factors of the operation is at most `B` where the density does not
vanish. -/
theorem norm_mul_rWeight_le [NeZero N] (β : D.RCoord ρ) :
    ‖F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)‖ ≤ B * D.rDens (D.rBlock y) β := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.rWeight_nonneg hL 𝔫 r s y β), rWeight,
    ← mul_assoc]
  by_cases h : D.rDens (D.rBlock y) β = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (hF β h) (NNReal.coe_nonneg _)

include hm hF

/-- The integral over the first class converges at a field `y` over which `F` times the factors of
the operation is bounded. -/
theorem integrable_mul_rWeight [NeZero N] (hFm : Measurable F) :
    Integrable (fun β ↦ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)) (D.rν ρ) :=
  ((D.integrable_rDens hm (D.rBlock y)).const_mul B).mono'
    ((hFm.comp ((D.measurable_oldPoint _ ρ).comp measurable_prodMk_left)).mul
      (Complex.measurable_ofReal.comp ((D.measurable_rWeight hL 𝔫 r s ρ).comp
        measurable_prodMk_left))).aestronglyMeasurable
    (.of_forall fun β ↦ D.norm_mul_rWeight_le hF β)

/-- **The pointwise bound of the new integrand** (Core, `thm:r-operation`(v)): a bound `B` of `F`
times the factors of the operation at the old fields over the new field `y` gives the bound
`B m^{#𝒳₁}` of the new integrand at `y`, `m` a bound of the masses of the integrals over the
components of the first class. -/
theorem norm_rIntegrand_le [NeZero N] (hB : 0 ≤ B) :
    ‖D.rIntegrand hL 𝔫 r s F y‖ ≤ B * m ^ #ρ.first :=
  (norm_integral_le_of_norm_le ((D.integrable_rDens hm (D.rBlock y)).const_mul B)
    (.of_forall fun β ↦ D.norm_mul_rWeight_le hF β)).trans ((integral_const_mul B _).trans_le
      (mul_le_mul_of_nonneg_left (D.integral_rDens_le hm _) hB))

omit hm hF

/-! ### The carried factor -/

variable (hL 𝔫 r s) in
/-- **The carried factor `W` after the operation** ([WL], `eq:carried-step` for the operation `𝐑`):
the quotient of the integral over the old fields of the first class with the factor `W` by the one
without it. -/
def rCarried (W : t.Field → ℂ) : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ → ℂ :=
  fun y ↦ D.rIntegrand hL 𝔫 r s (fun x ↦ t.integrand x * W x) y /
    D.rIntegrand hL 𝔫 r s t.integrand y

theorem measurable_rCarried {W : t.Field → ℂ} (hW : Measurable W) :
    Measurable (D.rCarried hL 𝔫 r s (ρ := ρ) W) :=
  (D.measurable_rIntegrand hL 𝔫 r s ρ (t.measurable_integrand.mul hW)).div
    (D.measurable_rIntegrand hL 𝔫 r s ρ t.measurable_integrand)

/-- Where the integral of a nonnegative function over the first class converges and vanishes, so
does the integral of its product with any factor. -/
theorem rIntegrand_mul_eq_zero [NeZero N] (h0 : ∀ x, 0 ≤ (F x).re ∧ (F x).im = 0)
    (hint : Integrable (fun β ↦ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)) (D.rν ρ))
    (h : D.rIntegrand hL 𝔫 r s F y = 0) (W : t.Field → ℂ) :
    D.rIntegrand hL 𝔫 r s (fun x ↦ F x * W x) y = 0 := by
  have hre (β : D.RCoord ρ) : (F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)).re =
      (F (D.oldPoint y β)).re * D.rWeight hL 𝔫 r s y β := Complex.re_mul_ofReal ..
  have hae := (integral_eq_zero_iff_of_nonneg (fun β ↦ (mul_nonneg (h0 _).1
    (D.rWeight_nonneg hL 𝔫 r s y β)).trans_eq (hre β).symm) hint.re).1
      ((integral_re hint).trans ((congrArg Complex.re h).trans Complex.zero_re))
  refine integral_eq_zero_of_ae (hae.mono fun β hβ ↦ ?_)
  have h1 : F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) = 0 :=
    Complex.ext hβ (by simp [(h0 _).2])
  change F (D.oldPoint y β) * W _ * (D.rWeight hL 𝔫 r s y β : ℂ) = 0
  rw [mul_right_comm, h1, zero_mul]

open scoped ComplexOrder in
/-- **The new integrand times the carried factor is the new integrand of `F W`** ([WL],
`eq:carried-step`), for a positive term, where the integral over the first class converges. -/
theorem integrand_mul_rCarried [NeZero N] (ht : t.IsPositive) (W : t.Field → ℂ)
    (hint : Integrable (fun β ↦ t.integrand (D.oldPoint y β) *
      (D.rWeight hL 𝔫 r s y β : ℂ)) (D.rν ρ)) :
    D.rIntegrand hL 𝔫 r s t.integrand y * D.rCarried hL 𝔫 r s W y =
      D.rIntegrand hL 𝔫 r s (fun x ↦ t.integrand x * W x) y := by
  by_cases h : D.rIntegrand hL 𝔫 r s t.integrand y = 0
  · rw [h, zero_mul, D.rIntegrand_mul_eq_zero (fun x ↦ ?_) hint h W]
    exact (Complex.nonneg_iff.1 (ht x)).imp id Eq.symm
  · exact mul_div_cancel₀ _ h

open scoped ComplexOrder in
/-- **The carried factor keeps its bound** ([WL], `eq:carried-step`), for a positive term: it is a
mean of the values of `W` at the old fields over the new one. -/
theorem norm_rCarried_le [NeZero N] (ht : t.IsPositive) {W : t.Field → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hWM : ∀ x, ‖W x‖ ≤ M) (y : f.RSpace P (C.lt_L_mul_R_of_le_L hL n) ρ) :
    ‖D.rCarried hL 𝔫 r s W y‖ ≤ M := by
  by_cases h : D.rIntegrand hL 𝔫 r s t.integrand y = 0
  · rwa [rCarried, h, div_zero, norm_zero]
  have hint : Integrable (fun β ↦ t.integrand (D.oldPoint y β) *
      (D.rWeight hL 𝔫 r s y β : ℂ)) (D.rν ρ) := by
    by_contra hn
    exact h (integral_undef hn)
  have hnn (β : D.RCoord ρ) : 0 ≤ t.integrand (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) :=
    mul_nonneg (ht _) (Complex.zero_le_real.2 (D.rWeight_nonneg hL 𝔫 r s y β))
  rw [rCarried, norm_div, div_le_iff₀ (norm_pos_iff.2 h)]
  have hnorm : ‖D.rIntegrand hL 𝔫 r s t.integrand y‖ =
      ∫ β, ‖t.integrand (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)‖ ∂D.rν ρ := by
    have h1 : D.rIntegrand hL 𝔫 r s t.integrand y =
        ((∫ β, ‖t.integrand (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)‖ ∂D.rν ρ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun β ↦ (RCLike.norm_of_nonneg' (hnn β)).symm)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [hnorm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.norm.const_mul M) (.of_forall fun β ↦ ?_)
  rw [mul_right_comm, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hWM _) (norm_nonneg _)

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean

import CoreLean.WilsonLoop.Core.RIntegratedIntegral
import CoreLean.WilsonLoop.Core.ROperationDensity

/-!
# The part of `𝐑` with the first class integrated out has the complex measure of the part

The part `(𝒳, 𝒳₁)` of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`(iv)) on a term `τ_t` is formed in two ways.  `CoreTerm.rOperationTerm` keeps the
fields of `τ_t` and resamples the field `V_n` in the boxes of the treated components with the laws
`ν̄^r_X` and `ν^r_X`.  The new term `rCoreTerm` of `thm:r-operation`(i), (v) has the fields of the
new label: the old fields of the first class are integrated out, and the laws of the boxes are
densities (`lem:box-slice`).  This file shows that the two have the same complex measure on the
field `V_n`, so that `lem:r-integrals` and `lem:r-decomposition`, which are proved for the first,
hold for the second.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.IsConstruction.integral_rIntegrand_smul_comp_rBlock`:
  the integrals of a function of the new field against the new term, for an integrand `F`.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.sameComplexIntegrals_rCoreTerm`: the two
  terms have the same integrals.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.integrable_rIntegrand`: the new integrand
  is integrable.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.ae_integrand_mul_rCarried`: at almost
  every new field the integrand times the carried factor is the integral with the factor.

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `lem:r-integrals`,
  `lem:stage-coordinates`(iii), `eq:stage-jacobian`, `thm:r-operation`(i), (v).
-/

open Asymptotics Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : t.Field → ℂ}
  {g : GField G (C.cellNum n) → E}

variable (hL 𝔫 r s ρ F g) in
/-- The integrand of `eq:r-term` as a function of the new values `v` on the boxes and of the old
field `x`: `F(x)` with the factors `Π^Θ_X`, `1 - P_X` at `x`, times the tests of the two classes,
the densities of the boxes and `g` at the field glued from `v` and the field `V_n` of `x`. -/
def boxIntegrand (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field) : E :=
  let W := GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2)
  (F q.2 * (t.rDecompositionWeight P hL 𝔫 r s ρ.treated q.2 : ℂ)) •
    ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W *
      t.label.rBoxDensity P 𝔫 r s ρ.treated W : ℝ) : ℂ) • g W

/-- The integrand of `eq:r-term` is integrable over the new values on the boxes and the old fields,
for an integrable `F` and a bounded strongly measurable `g`: the densities of the boxes have
integrals which are at most the masses of the laws of the boxes. -/
theorem integrable_boxIntegrand (hρ : ∀ X ∈ ρ.treated, t.label.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ ρ.treated, t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hF : Integrable F t.measure) (hg : StronglyMeasurable g) {k : ℝ} (hgk : ∀ W, ‖g W‖ ≤ k) :
    Integrable (boxIntegrand hL 𝔫 r s ρ F g)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) := by
  set K := t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ
  set Φ : t.Field → ℂ := fun x ↦ F x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treated x : ℂ)
  have hΦ : Integrable Φ t.measure :=
    (t.integrable_rDecompositionWeight_smul P hL 𝔫 r s ρ.treated hF).congr
      (.of_forall fun _ ↦ Complex.real_smul.trans (mul_comm ..))
  have hW : Measurable fun q : (ρ.treatedBoxBonds P → G.carrier) × t.Field ↦
      GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2) :=
    (GField.measurable_glue _).comp (measurable_id.prodMap t.measurable_toBlock)
  have hcw := t.label.measurable_componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests
  have hbd := t.label.measurable_rBoxDensity P 𝔫 r s ρ.treated
  have hm : AEStronglyMeasurable (boxIntegrand hL 𝔫 r s ρ F g)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) :=
    hΦ.aestronglyMeasurable.comp_snd.smul ((Complex.measurable_ofReal.comp
      ((hcw.mul hbd).comp hW)).stronglyMeasurable.smul
        (hg.comp_measurable hW)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hle (x : t.Field) (v : ρ.treatedBoxBonds P → G.carrier) :
      ‖boxIntegrand hL 𝔫 r s ρ F g (v, x)‖ₑ ≤ ENNReal.ofReal (t.label.rBoxDensity P 𝔫 r s ρ.treated
        (GField.glue (ρ.treatedBoxBonds P) v (t.toBlock x))) * (‖Φ x‖ₑ * ENNReal.ofReal k) := by
    set W := GField.glue (ρ.treatedBoxBonds P) v (t.toBlock x)
    have hd := t.label.rBoxDensity_nonneg P 𝔫 r s ρ.treated W
    have hk : ‖g W‖ₑ ≤ ENNReal.ofReal k := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hgk W)
    have hc : ‖((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W *
        t.label.rBoxDensity P 𝔫 r s ρ.treated W : ℝ) : ℂ)‖ₑ ≤
          ENNReal.ofReal (t.label.rBoxDensity P 𝔫 r s ρ.treated W) := by
      rw [← ofReal_norm, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hd]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left hd (t.label.abs_componentsWeight_le_one _ _ _ W))
    change ‖Φ x • _ • g W‖ₑ ≤ _
    rw [eNorm_smul, eNorm_smul, mul_left_comm]
    exact mul_le_mul' hc (mul_le_mul' le_rfl hk)
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
  calc ∫⁻ x, ∫⁻ v, ‖boxIntegrand hL 𝔫 r s ρ F g (v, x)‖ₑ
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b) ∂t.measure
      ≤ ∫⁻ x, K.bound * (‖Φ x‖ₑ * ENNReal.ofReal k) ∂t.measure := by
        refine lintegral_mono fun x ↦ (lintegral_mono (hle x)).trans ?_
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
        refine mul_le_mul' ?_ le_rfl
        exact (Label.lintegral_rBoxDensity_glue (𝒳₁ := ρ.first) hρ H (t.toBlock x)).trans_le
          (ProbabilityTheory.Kernel.measure_le_bound K _ _)
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ (ProbabilityTheory.Kernel.bound_ne_top K),
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top (ProbabilityTheory.Kernel.bound_lt_top K)
          (ENNReal.mul_lt_top hΦ.2 ENNReal.ofReal_lt_top)

/-- **The integral over the new values on the boxes is that against the laws of the boxes** (Core,
`lem:box-slice`, `eq:r-term`), at an old field. -/
theorem integral_boxIntegrand (hρ : ∀ X ∈ ρ.treated, t.label.IsSmallOld P.toOperationParams X)
    (H : ∀ X ∈ ρ.treated, t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (hg : StronglyMeasurable g) (x : t.Field) :
    ∫ v, boxIntegrand hL 𝔫 r s ρ F g (v, x)
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b) =
      (F x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • g W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x) := by
  have hcw := t.label.measurable_componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests
  have h := Label.integral_boxResampleKernelProd (𝒳₁ := ρ.first) hρ H (t.toBlock x)
    ((Complex.measurable_ofReal.comp hcw).stronglyMeasurable.smul hg)
  refine Eq.trans ?_ (congrArg _ h.symm)
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  refine congrArg (_ • ·) ?_
  rw [mul_comm, Complex.ofReal_mul, mul_smul, Complex.coe_smul]
  rfl

section Construction

variable (hc : D.IsConstruction hL 𝔫 s) (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
  (hρ : ρ.TreatsSmallOld P.toOperationParams) (ht : t.HasStageField P 𝔫)
  (H : ∀ X ∈ ρ.treated, t.label.IsBoxWeightMeasurable P X 𝔫 (r X) s)
  (hO : t.integrand =O[⊤] t.freshTest c P.toOperationParams)
  (hF₀ : ∀ x, F x ≠ 0 → t.integrand x ≠ 0) (hF : Integrable F t.measure)

include hc hρ hF₀ in
/-- **Sets of the changes of variables which carry the integrand** (Core, `lem:stage-coordinates`),
for every component of the first class: off them the integrand of `eq:r-term` vanishes. -/
theorem IsConstruction.exists_isChangeOfVariables_first :
    ∃ S : ∀ X : ρ.first, Set (f.NearFields P X),
      (∀ X : ρ.first, (D.firstIntegral X.2).IsChangeOfVariables (S X)) ∧
        ∀ x, (∃ X : ρ.first, f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∉ S X) →
          F x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treated x : ℂ) = 0 := by
  choose S hS hS' using fun X : ρ.first ↦ hc.exists_isChangeOfVariables
    ⟨X, ρ.first_subset_largeComponents X.2⟩ (hρ X (ρ.first_subset X.2))
  refine ⟨S, hS, fun x ⟨X, hX⟩ ↦ ?_⟩
  by_contra h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  exact hX (hS' X x (hF₀ x h₁) (r X)
    (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL 𝔫 (ρ.first_subset X.2)
      (Complex.ofReal_ne_zero.1 h₂)))

include hc hρ in
/-- Over a field of the new term and coordinates at which the density of the integrals does not
vanish, the new field `V_n` is glued from its values on the boxes and the old field `V_n`. -/
theorem IsConstruction.glue_restrict_toBlock_oldPoint {y : f.RSpace P hL ρ} {β : D.RCoord ρ}
    (hβ : D.density (D.rBlock y) β ≠ 0) :
    GField.glue (ρ.treatedBoxBonds P) (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y))
      (t.toBlock (D.oldPoint y β)) = D.rBlock y := by
  refine funext₂ fun μ x ↦ ?_
  by_cases hb : (μ, x) ∈ ρ.treatedBoxBonds P
  · exact GField.glue_of_mem hb
  · exact (GField.glue_of_notMem hb).trans (D.toBlock_oldPoint_eq (hc.isOverSlab_first hρ) y β hβ
      (b := (μ, x)) fun X hX hbX ↦ hb (Label.RChoice.mem_treatedBoxBonds.2 ⟨X, hX, hbX⟩))

include hc hρ H hF₀ hF in
/-- The integrand of `eq:r-term` over the fields of the new term and the coordinates, with the
density of the integrals, is integrable; and its integral is that over the old fields and the laws
of the boxes. -/
theorem IsConstruction.integrable_density_smul_boxIntegrand (hg : StronglyMeasurable g) {k : ℝ}
    (hgk : ∀ W, ‖g W‖ ≤ k) :
    Integrable (fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.density (D.rBlock p.1) p.2 •
        boxIntegrand hL 𝔫 r s ρ F g
          (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2))
      ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)) ∧
    ∫ p, D.density (D.rBlock p.1) p.2 • boxIntegrand hL 𝔫 r s ρ F g
        (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2)
          ∂(f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ) =
      ∫ x, (F x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • g W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  obtain ⟨S, hS, hS₀⟩ := hc.exists_isChangeOfVariables_first (r := r) hρ hF₀
  set A := {x | ∀ X : ρ.first, f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X}
  have hJ := D.map_restrict_oldPoint (hL := hL) (r := r) hρ hS
  have hJm := D.measurable_restrict_oldPoint hL ρ
  have hd := D.measurable_density_rBlock hL ρ
  have hi : Integrable (boxIntegrand hL 𝔫 r s ρ F g)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod (t.measure.restrict A)) := by
    have h := (integrable_boxIntegrand (hL := hL) (𝔫 := 𝔫) hρ H hF hg hgk).restrict
      (s := Set.univ ×ˢ A)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  have hi' := hJ ▸ hi
  refine ⟨(integrable_withDensity_iff_integrable_smul hd).1
    ((integrable_map_measure hi'.1 hJm.aemeasurable).1 hi'), ?_⟩
  rw [← integral_withDensity_eq_integral_smul hd, ← integral_map hJm.aemeasurable hi'.1, hJ,
    integral_prod_symm _ hi]
  simp only [integral_boxIntegrand hρ H hg]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [hS₀ x (not_forall.1 hx), zero_smul]

include hc hρ in
/-- The integrand of `eq:r-term` over a field of the new term and coordinates, in the new field. -/
theorem IsConstruction.density_smul_boxIntegrand (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    D.density (D.rBlock y) β • boxIntegrand hL 𝔫 r s ρ F g
        (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β) =
      (F (D.oldPoint y β) *
        ((t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests (D.rBlock y) *
          t.label.rBoxDensity P 𝔫 r s ρ.treated (D.rBlock y) *
            t.rDecompositionWeight P hL 𝔫 r s ρ.treated (D.oldPoint y β) *
              D.density (D.rBlock y) β : ℝ) : ℂ)) • g (D.rBlock y) := by
  by_cases hβ : D.density (D.rBlock y) β = 0
  · simp [hβ]
  simp only [boxIntegrand, hc.glue_restrict_toBlock_oldPoint hρ hβ]
  rw [NNReal.smul_def, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

include hc h𝔫 hρ ht H hO hF₀ hF

/-- **The new integrand is integrable** (Core, `def:density`(iv), `thm:r-operation`(v)) for the
integrals of the construction, if the old one is. -/
theorem IsConstruction.integrable_rIntegrand :
    Integrable (D.rIntegrand hL 𝔫 r s F) (D.rMeasure hL 𝔫 r s ρ) := by
  have h := (hc.integrable_density_smul_boxIntegrand (g := fun _ ↦ (1 : ℂ)) hρ H hF₀ hF
    stronglyMeasurable_const (k := 1) fun _ ↦ norm_one.le).1.integral_prod_left
  rw [rMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul
    measurable_prod_fieldDensity]
  refine h.congr ((ae_prod_fieldDensity_smul_rIntegrand h𝔫 hρ ht (hc.isOverSlab_first hρ)
    (fun Y hY ↦ H Y (mem_sdiff.1 hY).1) (fun x hx h ↦ hx (Filter.eventually_top.1 hO.eq_zero_imp
      x h)) hF₀).mono fun y hy ↦ ?_)
  refine Eq.trans (integral_congr_ae (.of_forall fun β ↦ ?_)) hy.symm
  exact (hc.density_smul_boxIntegrand hρ y β).trans (mul_one _)

/-- **The integrals of a function of the new field `V_n` against the new term** (Core,
`lem:r-term`, `eq:r-term`, `lem:box-slice`, `thm:r-operation`(i), (v)), for the integrals of the
construction and an integrand `F` of the old fields which vanishes where that of `τ_t` does: the
old fields of the first class being integrated out, and the laws of the boxes being densities, they
are those of the part of the operation, which resamples the field in the boxes. -/
theorem IsConstruction.integral_rIntegrand_smul_comp_rBlock (hg : StronglyMeasurable g) {k : ℝ}
    (hgk : ∀ W, ‖g W‖ ≤ k) :
    ∫ y, D.rIntegrand hL 𝔫 r s F y • g (D.rBlock y) ∂D.rMeasure hL 𝔫 r s ρ =
      ∫ x, (F x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • g W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  by_cases hE : CompleteSpace E
  · have h := hc.integrable_density_smul_boxIntegrand hρ H hF₀ hF hg hgk
    rw [← h.2, integral_prod _ h.1, integral_rIntegrand_smul_of_isBigO h𝔫 hρ ht
      (hc.isOverSlab_first hρ) (fun Y hY ↦ H Y (mem_sdiff.1 hY).1) hO hF₀]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_smul_const]
    exact integral_congr_ae (.of_forall fun β ↦ (hc.density_smul_boxIntegrand hρ y β).symm)
  · simp [integral_of_not_completeSpace hE]

omit hF₀ hF in
/-- **The part of `𝐑` with the first class integrated out has the complex measure of the part**
(Core, `def:r-operation`(iv), `lem:r-term`, `lem:box-slice`, `thm:r-operation`(i), (v)), for the
integrals of the construction and a term with an integrable integrand which is dominated by the
tests of a fresh density: it has the integrals of `CoreTerm.rOperationTerm`, for which
`lem:r-decomposition` and `lem:r-integrals` are proved. -/
theorem IsConstruction.sameComplexIntegrals_rCoreTerm (𝔱 : TransportRule G C.toScales)
    (hF : Integrable t.integrand t.measure) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).SameComplexIntegrals E
      (t.rOperationTerm P hL 𝔫 r s ρ).toExpansionTerm := by
  intro g hg ⟨k, hk⟩
  refine (hc.integral_rIntegrand_smul_comp_rBlock h𝔫 hρ ht H hO (fun _ h ↦ h) hF hg hk).trans ?_
  exact (Label.complexIntegral_rComponentsTerm_toList ρ.treated hρ _
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s ρ.treated hF) hg ⟨k, hk⟩).symm

/-! ### The carried factor -/

/-- **The integral over the old fields of the first class converges at almost every new field**
(Core, `lem:r-term`, `thm:r-operation`(v)), for the integrals of the construction, if the old
integrand is integrable: by Fubini, from the integral over the new fields and the old ones. -/
theorem IsConstruction.ae_integrable_mul_rWeight :
    ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, Integrable
      (fun β ↦ F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ)) (D.coordMeasure ρ) := by
  have h := (hc.integrable_density_smul_boxIntegrand (g := fun _ ↦ (1 : ℂ)) hρ H hF₀ hF
    stronglyMeasurable_const (k := 1) fun _ ↦ norm_one.le).1.prod_right_ae
  rw [rMeasure_eq_withDensity, ae_withDensity_iff measurable_prod_fieldDensity.coe_nnreal_ennreal]
  filter_upwards [h, ae_forall_prod_fieldDensity_mul h𝔫 hρ ht (hc.isOverSlab_first hρ)
    (fun Y hY ↦ H Y (mem_sdiff.1 hY).1) (fun x hx h ↦ hx (Filter.eventually_top.1 hO.eq_zero_imp
      x h)) hF₀] with y h₁ h₂ hκ
  refine (integrable_const_mul_iff (IsUnit.mk0 _ ?_) _).1 (h₁.congr (.of_forall fun β ↦
    ((hc.density_smul_boxIntegrand hρ y β).trans (mul_one _)).trans (h₂ β).symm))
  exact Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 (ENNReal.coe_ne_zero.1 hκ))

omit hF₀ hF in
/-- **At almost every new field the new integrand times the carried factor is the integral over the
old fields with the factor `W`** (Core, `lem:r-term`; Supplement `S-prop:ensemble-operation`(ii);
[WL] `eq:carried-step`), for the integrals of the construction and a positive term with an
integrable integrand: there the integral over the old fields converges
(`integrand_mul_rCarried`). -/
theorem IsConstruction.ae_integrand_mul_rCarried (hpos : t.IsPositive)
    (hF : Integrable t.integrand t.measure) (W : t.Field → ℂ) :
    ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, D.rIntegrand hL 𝔫 r s t.integrand y * D.rCarried hL 𝔫 r s W y =
      D.rIntegrand hL 𝔫 r s (fun x ↦ t.integrand x * W x) y :=
  (hc.ae_integrable_mul_rWeight h𝔫 hρ ht H hO (fun _ h ↦ h) hF).mono fun _ ↦
    D.integrand_mul_rCarried hpos W

end Construction

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean

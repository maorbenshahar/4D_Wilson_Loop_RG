import CoreLean.WilsonLoop.Core.AveragedData
import CoreLean.WilsonLoop.Core.CarriedFactor
import CoreLean.WilsonLoop.Core.DensityComplexIntegral
import CoreLean.WilsonLoop.Core.LabelValue
import CoreLean.WilsonLoop.Core.RIntegratedFactor
import CoreLean.WilsonLoop.Core.ROperationTestBound

/-!
# The operation `𝐑ϱ` with the first class integrated out, averaged over the orientations

The operation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) is
`𝐑ϱ = ∑_t 𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.  Its terms, after the old fields of the first class
have been integrated out (`lem:r-term`, `thm:r-operation`(i), (v)), are the terms
`DensityTerm.ComponentForm.ROperationData.rCoreTerm`.  This file forms the density of these terms,
`Density.rCoreMean`, and proves for it what `Core/ROperationMean.lean`, `Core/CarriedFactor.lean`
and `Core/ROperationTestBound.lean` prove for the terms which keep the old fields.

The integrals over the old fields are data of the operation (`ROperationData`).  They are given for
the terms in a set `J`; a term outside `J` gives no new terms.  So the statements on integrals ask
that every term is in `J`; `thm:r-operation`(i) is the existence of data of the construction for the
terms of a density of the Core.

## Main definitions

* `Density.rCoreMean`: `𝐑ϱ`, the first class integrated out, with the mean over the orientations.
* `Density.rCoreMeanFactor`: the factor which the operation carries to the new terms.

## Main statements

* `Density.complexIntegral_rCoreMean`: the operation keeps the integrals (`lem:r-integrals`);
  `Density.complexIntegral_rCoreMean_mulIntegrand`: on a density with a factor it is the operation
  with the carried factor (Supplement `S-prop:ensemble-operation`(ii), [WL] `eq:carried-step`).
* `Density.toMeasure_rCoreMean_apply_univ`: the total mass (`lem:r-integrals`).
* `Density.isPositive_rCoreMean`: the positivity.
* `Density.integrable_integrand_term_rCoreMean`: the new terms are finite measures.
* `Density.hasHistorySupport_term_rCoreMean`, `Density.isBigO_integrand_term_rCoreMean`: they are
  carried by their history sets, and dominated by their test functions (`def:density`(iv)).

## References

* Core, `def:r-operation`, `eq:joint-operation`, `lem:r-integrals`, `lem:r-term`,
  `thm:r-operation`(i), (v), `def:density`(iv), `lem:box-tests`; Supplement,
  `S-prop:ensemble-operation`; [WL] `eq:carried-step`.
-/

open Asymptotics Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

/-- A sum over pairs `(i, p)`, `i` in a set `J` which contains every index, from the sums over `p`,
for finitely many `i`. -/
theorem tsum_sigma_eq_of_forall_mem {ι E : Type*} [Finite ι] [AddCommMonoid E]
    [TopologicalSpace E] {β : ι → Type*} [∀ i, Fintype (β i)] {J : Set ι} (hJ : ∀ i, i ∈ J)
    {u : (Σ i : J, β i) → E} {v : ι → E} (h : ∀ i : J, ∑ p, u ⟨i, p⟩ = v i) :
    ∑' p, u p = ∑' i, v i := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite J
  rw [tsum_fintype, tsum_fintype, Fintype.sum_sigma, ← (Equiv.subtypeUnivEquiv hJ).sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- A constant factor comes out of the complex integrals of a term with a further factor. -/
theorem ExpansionTerm.complexIntegral_mulIntegrand_const_mulIntegrand {V : Type*}
    [MeasurableSpace V] (t : ExpansionTerm V) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) {g : t.Field → ℂ} (hg : Measurable g) (f : V → E) :
    ((t.mulIntegrand (fun _ ↦ a) measurable_const).mulIntegrand g hg).complexIntegral f =
      a • (t.mulIntegrand g hg).complexIntegral f := by
  rw [← complexIntegral_mulIntegrand_const]
  exact integral_congr_ae (.of_forall fun _ ↦ congrArg (· • _) (mul_right_comm _ _ _))

/-- **The mean over the orientations of the parts of the operation on one term integrates a test
function to its integral against the term** (Core, `lem:r-integrals`, for complex measures, averaged
over the orientations): `CoreTerm.sum_complexIntegral_rOperationTerm` at each choice of the
orientations, with the weights `384^{-#components}`. -/
theorem CoreTerm.sum_orientationWeight_smul_complexIntegral_rOperationTerm
    [ConnectedSpace G.carrier] {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L}
    {𝔫 : StageNumbers C G} {s B₃ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : GField G (C.cellNum n) → E}
    (h : ∀ r : t.label.Orientations P.toOperationParams,
      t.IsRIntegralsSetting P hL 𝔫 r.extend s B₃)
    (hf : t.label.IsRIntegralsTest P (t.smallOldComponents P) f) :
    ∑ p : t.label.Orientations P.toOperationParams × t.label.SmallOldChoice P.toOperationParams,
      (t.label.orientationWeight P.toOperationParams : ℂ) •
        (t.rOperationTerm P hL 𝔫 p.1.extend s p.2.choice).complexIntegral f =
      t.complexIntegral f := by
  simp only [Fintype.sum_prod_type, ← Finset.smul_sum,
    fun r ↦ t.sum_complexIntegral_rOperationTerm P hL 𝔫 _ s (h r) hf, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Label.card_mul_orientationWeight, Complex.ofReal_one, one_smul]

namespace Density

variable {ϱ : Density C G n} {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
  {J : Set ϱ.Index}

section Definition

variable (D : ∀ i : J, (F i).ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The operation `𝐑ϱ` with the first class integrated out, averaged over the orientations**
(Core, `def:r-operation`, `eq:joint-operation`, `lem:r-term`, `thm:r-operation`(i), (v)): its terms
are indexed by the terms `τ_t` of `ϱ` in the set `J` of the terms with data, the
choices `r` of the orientations of the small and old components of `τ_t` and the choices `ρ` of `𝒳`
and `𝒳₁`; the term `(t, r, ρ)` is
`ROperationData.rCoreTerm` with the weight `384^{-#components}` (`Label.orientationWeight`) in the
integrand.  The terms outside `J` are dropped: the statements on integrals ask that `J` contains
every term. -/
def rCoreMean : Density C G n where
  Index := Σ i : J,
    (ϱ.term i).label.Orientations P.toOperationParams ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams
  term p := ((D p.1).rCoreTerm hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).mulIntegrand
    (fun _ ↦ ((ϱ.term p.1).label.orientationWeight P.toOperationParams : ℂ)) measurable_const
  couplings := ϱ.couplings

theorem term_rCoreMean (i : J)
    (r : (ϱ.term i).label.Orientations P.toOperationParams)
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams) :
    (rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩ =
      ((D i).rCoreTerm hL 𝔫 r.extend s c 𝔱 ρ.choice).mulIntegrand
        (fun _ ↦ ((ϱ.term i).label.orientationWeight P.toOperationParams : ℂ)) measurable_const :=
  rfl

@[simp]
theorem couplings_rCoreMean : (rCoreMean D hL 𝔫 s c 𝔱).couplings = ϱ.couplings :=
  rfl

instance instFiniteIndexRCoreMean [Finite ϱ.Index] : Finite (rCoreMean D hL 𝔫 s c 𝔱).Index :=
  inferInstanceAs (Finite (Σ i : J,
    (ϱ.term i).label.Orientations P.toOperationParams ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams))

/-- **The operation keeps positivity** (Core, `lem:r-integrals`), with no further hypothesis. -/
theorem isPositive_rCoreMean (hϱ : ϱ.toDensityExpansion.IsPositive) :
    (rCoreMean D hL 𝔫 s c 𝔱).toDensityExpansion.IsPositive := fun p ↦
  ExpansionTerm.isPositive_mulIntegrand
    ((D p.1).isPositive_rIntegratedTerm hL 𝔫 _ s _ (hϱ p.1.1)) measurable_const
    fun _ ↦ Complex.zero_le_real.2 (Label.orientationWeight_nonneg _ _)

/-- **The new terms of a term with the label of `ℓ₀` have that label** (`Label.rLabel_eq_top`), at
every choice of the orientations. -/
theorem label_term_rCoreMean_of_eq_top {hn : n ≤ C.k} {i : J}
    (h : (ϱ.term i).label = Label.top C n hn)
    (r : (ϱ.term i).label.Orientations P.toOperationParams)
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams) :
    ((rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).label = Label.top C n hn :=
  Label.rLabel_eq_top h _ (C.lt_L_mul_R_of_le_L hL n)

/-- **The new terms have averaged data** if those of `ϱ` have (Core, `thm:r-operation`(i)). -/
theorem hasAveragedData_term_rCoreMean {κ : ℝ} {hr : G.IsLogRadius κ}
    (h : ∀ i, (ϱ.term i).HasAveragedData hr) (p : (rCoreMean D hL 𝔫 s c 𝔱).Index) :
    ((rCoreMean D hL 𝔫 s c 𝔱).term p).HasAveragedData hr :=
  ((h p.1).rCoreTerm _ hL 𝔫 _ s c 𝔱 p.2.2.treatsSmallOld).mulIntegrand _ measurable_const

/-- **The factor which the operation carries to the new terms** (Supplement
`S-prop:ensemble-operation`(ii); [WL] `eq:carried-step`): the quotient of the new integrand of the
term with the factor `W` by the new integrand of the term (`ROperationData.rCarried`), a mean of the
values of `W` at the old fields over the new one. -/
def rCoreMeanFactor (W : ∀ i, (ϱ.term i).Field → ℂ) (p : (rCoreMean D hL 𝔫 s c 𝔱).Index) :
    ((rCoreMean D hL 𝔫 s c 𝔱).term p).Field → ℂ :=
  (D p.1).rCarried hL 𝔫 p.2.1.extend s (ρ := p.2.2.choice) (W p.1)

variable {W : ∀ i, (ϱ.term i).Field → ℂ}

theorem measurable_rCoreMeanFactor (hW : ∀ i, Measurable (W i))
    (p : (rCoreMean D hL 𝔫 s c 𝔱).Index) : Measurable (rCoreMeanFactor D hL 𝔫 s c 𝔱 W p) :=
  (D p.1).measurable_rCarried (hW p.1)

/-- **The carried factor keeps its bound** ([WL], `eq:carried-step`), for a positive density. -/
theorem norm_rCoreMeanFactor_le (hϱ : ϱ.toDensityExpansion.IsPositive)
    {p : (rCoreMean D hL 𝔫 s c 𝔱).Index} {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ x, ‖W p.1 x‖ ≤ M)
    (y : ((rCoreMean D hL 𝔫 s c 𝔱).term p).Field) : ‖rCoreMeanFactor D hL 𝔫 s c 𝔱 W p y‖ ≤ M :=
  (D p.1).norm_rCarried_le (hϱ p.1.1) hM hWM y

end Definition

variable {D : ∀ i : J, (F i).ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

/-! ### The supports and the domination -/

/-- **The new terms are carried by their history sets and the supports of their test functions**
(Core, `def:density`(iv), `thm:r-operation`(i), `lem:box-tests`), for the integrals of the
construction, if the terms of `ϱ` are and carry the tests of `lem:box-tests`, the stages reading the
tests of the constants. -/
theorem hasHistorySupport_term_rCoreMean (hD : ∀ i, (D i).IsConstruction hL 𝔫 s)
    (h : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hb : ∀ i, (ϱ.term i).HasBoxTests c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (p : (rCoreMean D hL 𝔫 s c 𝔱).Index) :
    ((rCoreMean D hL 𝔫 s c 𝔱).term p).HasHistorySupport c :=
  ((hD p.1).hasHistorySupport_rCoreTerm (h p.1) (hb p.1) h𝔫
    p.2.2.treatsSmallOld).mulIntegrand _ measurable_const

/-- **The new terms are dominated by their test functions** (Core, `lem:box-tests`,
`thm:r-operation`(v), `def:density`(iv)), for the integrals of the construction, terms dominated by
the tests of a fresh density, stages reading the tests of the constants, and bounded densities of
the boxes (`prop:box-denominator`). -/
theorem isBigO_integrand_term_rCoreMean (hD : ∀ i, (D i).IsConstruction hL 𝔫 s)
    (h : ∀ i, (ϱ.term i).integrand =O[⊤] (ϱ.term i).freshTest c P.toOperationParams)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (ht : ∀ i, (ϱ.term i).HasStageField P 𝔫)
    (p : (rCoreMean D hL 𝔫 s c 𝔱).Index)
    (hk : ∃ k, (ϱ.term p.1).label.HasBoxDensityBound P 𝔫 p.2.1.extend s p.2.2.choice.first k) :
    ((rCoreMean D hL 𝔫 s c 𝔱).term p).integrand =O[⊤]
      ((rCoreMean D hL 𝔫 s c 𝔱).term p).testFunction c := by
  obtain ⟨k, hk⟩ := hk
  have h := (hD p.1).isBigO_integrand_rCoreTerm (𝔱 := 𝔱) (h p.1) h𝔫
    p.2.2.treatsSmallOld (ht p.1) hk
  exact h.mul_of_norm_le (h := fun _ ↦
    ((ϱ.term p.1).label.orientationWeight P.toOperationParams : ℂ)) fun _ ↦ le_rfl

/-! ### The integrals -/

section Integrals

variable (hD : ∀ i, (D i).IsConstruction hL 𝔫 s) (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
  (ht : ∀ i, (ϱ.term i).HasStageField P 𝔫)
  (hO : ∀ i, (ϱ.term i).integrand =O[⊤] (ϱ.term i).freshTest c P.toOperationParams)

include hD h𝔫 ht hO

/-- **The new terms are finite measures** (Core, `def:density`(iv), `thm:r-operation`(v)), for the
integrals of the construction, if the terms of `ϱ` are and the weights of the boxes are Borel. -/
theorem integrable_integrand_term_rCoreMean (p : (rCoreMean D hL 𝔫 s c 𝔱).Index)
    (H : ∀ X, (ϱ.term p.1).label.IsSmallOld P.toOperationParams X →
      (ϱ.term p.1).label.IsBoxWeightMeasurable P X 𝔫 (p.2.1.extend X) s)
    (hF : Integrable (ϱ.term p.1).integrand (ϱ.term p.1).measure) :
    Integrable ((rCoreMean D hL 𝔫 s c 𝔱).term p).integrand
      ((rCoreMean D hL 𝔫 s c 𝔱).term p).measure :=
  ((hD p.1).integrable_rIntegrand h𝔫 p.2.2.treatsSmallOld (ht p.1)
    (fun X hX ↦ H X (p.2.2.treatsSmallOld X hX)) (hO p.1) (fun _ h ↦ h) hF).mul_const _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`𝐑(W ϱ)` is `𝐑ϱ` with the carried factor, as complex measures** (Supplement
`S-prop:ensemble-operation`(ii); [WL] `eq:carried-step`; Core `def:r-operation`), the operation on
the density with the factor `W` made with the data of `ϱ` (`ROperationData.mulIntegrand`): for a
positive density with integrable terms and the integrals of the construction, at almost every new
field the integral over the old fields with the factor `W` is the new integrand times the carried
factor.  The factor need not be bounded. -/
theorem complexIntegral_rCoreMean_mulIntegrand (hpos : ϱ.toDensityExpansion.IsPositive)
    (hF : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (H : ∀ i, ∀ r : (ϱ.term i).label.Orientations P.toOperationParams, ∀ X,
      (ϱ.term i).label.IsSmallOld P.toOperationParams X →
        (ϱ.term i).label.IsBoxWeightMeasurable P X 𝔫 (r.extend X) s)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : ∀ i, Measurable (W i))
    (f : GField G (C.cellNum n) → E) :
    (rCoreMean (ϱ := ϱ.mulIntegrand W hW) (J := J)
      (F := fun i ↦ (F i).mulIntegrand (W i) (hW i))
      (fun i ↦ (D i).mulIntegrand (W i.1) (hW i.1)) hL 𝔫 s c 𝔱).complexIntegral f =
      ((rCoreMean D hL 𝔫 s c 𝔱).mulIntegrand (rCoreMeanFactor D hL 𝔫 s c 𝔱 W)
        (measurable_rCoreMeanFactor D hL 𝔫 s c 𝔱 hW)).complexIntegral f := by
  refine tsum_congr fun p ↦ ?_
  have h := (hD p.1).complexIntegral_rCoreTerm_mulIntegrand h𝔫 p.2.2.treatsSmallOld
    (ht p.1.1) (fun X hX ↦ H p.1.1 p.2.1 X (p.2.2.treatsSmallOld X hX)) (hO p.1.1) 𝔱 (hpos p.1.1)
      (hF p.1.1) (hW p.1.1) f
  exact ((ExpansionTerm.complexIntegral_mulIntegrand_const _ _ f).trans (congrArg _ h)).trans
    (ExpansionTerm.complexIntegral_mulIntegrand_const_mulIntegrand _ _
      ((D p.1).measurable_rCarried (hW p.1.1)) f).symm

variable [ConnectedSpace G.carrier] {f : GField G (C.cellNum n) → E}

omit [ConnectedSpace G.carrier] in
/-- The integral of one new term is that of the part of the operation, with the weight of the
orientations. -/
theorem complexIntegral_term_rCoreMean (p : (rCoreMean D hL 𝔫 s c 𝔱).Index)
    (hF : Integrable (ϱ.term p.1).integrand (ϱ.term p.1).measure)
    (H : ∀ X, (ϱ.term p.1).label.IsSmallOld P.toOperationParams X →
      (ϱ.term p.1).label.IsBoxWeightMeasurable P X 𝔫 (p.2.1.extend X) s)
    (hf : StronglyMeasurable f) (hfb : ∃ k, ∀ V, ‖f V‖ ≤ k) :
    ((rCoreMean D hL 𝔫 s c 𝔱).term p).complexIntegral f =
      ((ϱ.term p.1).label.orientationWeight P.toOperationParams : ℂ) •
        ((ϱ.term p.1).rOperationTerm P hL 𝔫 p.2.1.extend s p.2.2.choice).complexIntegral f := by
  rw [← (hD p.1).complexIntegral_rCoreTerm h𝔫 p.2.2.treatsSmallOld
    (ht p.1) (fun X hX ↦ H X (p.2.2.treatsSmallOld X hX)) (hO p.1) 𝔱 hF hf hfb]
  exact ExpansionTerm.complexIntegral_mulIntegrand_const _ _ f

/-- **At each term, the new terms integrate a test function to its integral against the term**
(Core, `lem:r-integrals`, for complex measures, averaged over the orientations), for the integrals
of the construction and the hypotheses of `lem:r-integrals`. -/
theorem sum_complexIntegral_term_rCoreMean (i : J) {B₃ : ℝ}
    (h : ∀ r : (ϱ.term i).label.Orientations P.toOperationParams,
      (ϱ.term i).IsRIntegralsSetting P hL 𝔫 r.extend s B₃)
    (hf : (ϱ.term i).label.IsRIntegralsTest P ((ϱ.term i).smallOldComponents P) f) :
    ∑ p : (ϱ.term i).label.Orientations P.toOperationParams ×
        (ϱ.term i).label.SmallOldChoice P.toOperationParams,
      ((rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, p⟩).complexIntegral f = (ϱ.term i).complexIntegral f := by
  rw [Finset.sum_congr rfl fun p _ ↦ complexIntegral_term_rCoreMean hD h𝔫 ht hO ⟨i, p⟩
    (h p.1).integrable (h p.1).isBoxWeightMeasurable hf.stronglyMeasurable hf.bounded]
  exact CoreTerm.sum_orientationWeight_smul_complexIntegral_rOperationTerm h hf

/-- **Core `lem:r-integrals` for a density, for complex measures: `∫ f d(𝐑ϱ) = ∫ f dϱ`**, for the
integrals of the construction at every term, a density with finitely many terms which satisfy the
hypotheses of `lem:r-integrals`, and a test function `f` for the small and old components of every
term. -/
theorem complexIntegral_rCoreMean [Finite ϱ.Index] (hJ : ∀ i, i ∈ J)
    (h : ϱ.IsRIntegralsSetting P hL 𝔫 s)
    (hf : ∀ i, (ϱ.term i).label.IsRIntegralsTest P ((ϱ.term i).smallOldComponents P) f) :
    (rCoreMean D hL 𝔫 s c 𝔱).complexIntegral f = ϱ.complexIntegral f :=
  tsum_sigma_eq_of_forall_mem (β := fun i ↦ (ϱ.term i).label.Orientations P.toOperationParams ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams) hJ
    (u := fun p ↦ ((rCoreMean D hL 𝔫 s c 𝔱).term p).complexIntegral f) fun i ↦
    sum_complexIntegral_term_rCoreMean hD h𝔫 ht hO i (h i).choose_spec (hf i)

/-- At each term, the masses of the new terms sum to the mass of the term (Core, `lem:r-integrals`,
with `f = 1`), for a positive density. -/
theorem sum_mass_term_rCoreMean (hpos : ϱ.toDensityExpansion.IsPositive) (i : J) {B₃ : ℝ}
    (h : ∀ r : (ϱ.term i).label.Orientations P.toOperationParams,
      (ϱ.term i).IsRIntegralsSetting P hL 𝔫 r.extend s B₃) :
    ∑ p : (ϱ.term i).label.Orientations P.toOperationParams ×
        (ϱ.term i).label.SmallOldChoice P.toOperationParams,
      ((rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, p⟩).mass = (ϱ.term i).mass := by
  have hp (p) : ((rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, p⟩).IsPositive :=
    isPositive_rCoreMean D hL 𝔫 s c 𝔱 hpos ⟨i, p⟩
  have hi (p) : ((rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, p⟩).mass ≠ ∞ :=
    (hp p).integrable_iff.1 (integrable_integrand_term_rCoreMean hD h𝔫 ht hO ⟨i, p⟩
      (h p.1).isBoxWeightMeasurable (h p.1).integrable)
  have hm (u : ExpansionTerm (GField G (C.cellNum n))) (hu : u.IsPositive) :
      u.complexIntegral (fun _ ↦ (1 : ℂ)) = (u.mass.toReal : ℂ) := by
    simp [hu.complexIntegral_eq_integral aestronglyMeasurable_const, Measure.real]
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.2 fun p _ ↦ hi p)
    ((hpos i.1).integrable_iff.1 (h 1).integrable)).1 (Complex.ofReal_injective ?_)
  refine Eq.trans ?_ (hm _ (hpos i.1))
  refine Eq.trans ?_ (sum_complexIntegral_term_rCoreMean (𝔱 := 𝔱) hD h𝔫 ht hO i h
    (Label.isRIntegralsTest_const _ G _ _ (1 : ℂ)))
  refine (congrArg _ (ENNReal.toReal_sum fun p _ ↦ hi p)).trans ((Complex.ofReal_sum _ _).trans ?_)
  exact Finset.sum_congr rfl fun p _ ↦ (hm _ (hp p)).symm

/-- **The operation keeps the total mass** (Core, `lem:r-integrals`: "with `f = 1`, summation over
`t` and `𝒳`, averaging over orientations, and `lem:r-decomposition` it gives the total mass"), for a
positive density, the integrals of the construction at every term and the hypotheses of
`lem:r-integrals`. -/
theorem toMeasure_rCoreMean_apply_univ (hJ : ∀ i, i ∈ J)
    (hpos : ϱ.toDensityExpansion.IsPositive) (h : ϱ.IsRIntegralsSetting P hL 𝔫 s) :
    (rCoreMean D hL 𝔫 s c 𝔱).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [DensityExpansion.toMeasure_apply_univ, DensityExpansion.toMeasure_apply_univ]
  refine Eq.trans ?_ ((Equiv.subtypeUnivEquiv hJ).tsum_eq fun i ↦ (ϱ.term i).mass)
  refine (tsum_sigma (β := fun i : J ↦ (ϱ.term i).label.Orientations P.toOperationParams ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams)
      fun i p ↦ ((rCoreMean D hL 𝔫 s c 𝔱).term ⟨i, p⟩).mass).trans (tsum_congr fun i ↦ ?_)
  exact (tsum_fintype _).trans (sum_mass_term_rCoreMean hD h𝔫 ht hO hpos i (h i.1).choose_spec)

end Integrals

end Density

end WilsonLoop

end CoreLean

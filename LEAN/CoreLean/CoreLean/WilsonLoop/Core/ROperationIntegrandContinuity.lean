module

public import CoreLean.WilsonLoop.Core.RIntegrandUnique
public import CoreLean.WilsonLoop.Core.TrivialTermRepresentative

/-!
# A new term is continuous where its integrand over the old fields moves continuously

The integrand of a new term of the operation is an integral over the old fields (Core, `eq:r-term`):
at the new field `V` and at coordinates `γ` of the old fields, the old integrand at the old field
`oldPoint V γ` times the factors of the operation and the density of the coordinates
(`ROperationData.rIntegrand`).  This file names the hypotheses of dominated convergence for this
integral, and deduces that a new term without large fields has a representative which is continuous
in the new field.

## Main definitions

* `DensityTerm.ComponentForm.ROperationData.rCoordWeight`: the density of the operation without the
  indicators which are `1` almost everywhere.
* `DensityTerm.ComponentForm.ROperationData.IntegrandMovesContinuouslyOn`: the integrand over the
  old fields is dominated near each new field `V₀` of a set, and continuous at `V₀` for almost every
  coordinate.

## Main statements

* `ROperationData.IsConstruction.hasContinuousRepresentativeOn_rIntegratedTerm`: then the new term,
  formed with any data of the construction with the same base values, has a representative which is
  continuous on the set.
* `ROperationData.integrandMovesContinuouslyOn_of_treatable_eq_empty`: an operation which treats
  nothing has the property.

## Implementation notes

* **Every new field.**  The exceptional set of the `γ` may depend on `V₀`, but the statement is made
  at every `V₀` of the set.  For almost every `V₀` it would say nothing at a given field, such as
  the trivial one.  The old integrand enters through a Borel function `F` equal to it almost
  everywhere, which changes the new integrand on a null set only
  (`IsConstruction.rIntegrand_congr_ae`).
* **The factors together.**  The old integrand alone does not have the property: its sharp tests,
  the frontier of the domain of the coordinates and the edge of the domain of the box are harmless
  next to the other factors only.
* **The integrals.**  The property is one of the integrals of the operation, and a change of the
  point of the integral on a null set destroys it.  Two integrals with the same base values give the
  same new integrand almost everywhere (`IsConstruction.rIntegrand_ae_eq`), so it is enough to have
  it for one.

## References

* Core, `eq:r-term`, `prop:preparatory`, `lem:stage-coordinates`, `thm:r-operation`; Supplement
  `S-prop:flat-values`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

attribute [local irreducible] Label.rLabel

variable {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}

/-- **The density of the operation without the indicators of the relic regions** (Core, `eq:r-term`,
`lem:r-term`): the tests and the densities of the boxes of the first class at the new field, the
factors `Π^Θ_X`, `1 - P_X` at the old field, and the density `lawDensity` of the law of the old
fields.  It is `rWeight`
where `relicIndicator` is `1` (`rWeight_eq_mul`), which is almost everywhere. -/
def rCoordWeight (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) {ρ : t.label.RChoice}
    (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : ℝ :=
  (∏ X ∈ ρ.first, t.label.componentTest X 𝔫.toHistoryTests (D.rBlock y)) *
    t.label.rBoxDensity P 𝔫 r s ρ.first (D.rBlock y) *
      t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated (D.oldPoint y β) *
        D.lawDensity y β

variable (D : f.ROperationData P) {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ρ : t.label.RChoice}

theorem rWeight_eq_mul (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    D.rWeight hL 𝔫 r s y β = D.relicIndicator hL 𝔫 r s ρ y * D.rCoordWeight hL 𝔫 r s y β := by
  rw [rWeight, rFactor, rCoordWeight]
  ring

variable (hL 𝔫 r s ρ) in
@[fun_prop]
theorem measurable_rCoordWeight :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.rCoordWeight hL 𝔫 r s p.1 p.2 := by
  have hV : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.rBlock p.1 := by fun_prop
  have h₁ := Finset.measurable_fun_prod ρ.first fun X _ ↦
    (t.label.measurable_componentTest X 𝔫.toHistoryTests).comp hV
  have h₂ := (t.label.measurable_rBoxDensity P 𝔫 r s ρ.first).comp hV
  have h₃ := (t.measurable_rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated).comp
    (D.measurable_oldPoint hL ρ)
  exact ((h₁.mul h₂).mul h₃).mul (D.measurable_lawDensity hL ρ).coe_nnreal_real

variable (hL 𝔫 r s ρ) in
/-- **The integrand over the old fields moves continuously with the new field on `U`** (Core,
`eq:r-term`, `prop:preparatory`).  There is a Borel function `F` of the old fields, almost
everywhere equal to the old integrand, such that for almost all fields `φ` of the components of the
new label, the function

`Θ(V, γ) = F(oldPoint V γ) · rCoordWeight V γ`

of the new field `V` on the Haar bonds and of the coordinates `γ` of the old fields has these two
properties at every `V₀ ∈ U`: near `V₀` it is dominated by one integrable function of `γ`, and for
almost every `γ` it is continuous in `V` at `V₀`. -/
def IntegrandMovesContinuouslyOn (U : Set (GField G (C.cellNum n))) : Prop :=
  ∃ F : t.Field → ℂ, Measurable F ∧ F =ᵐ[t.measure] t.integrand ∧
    ∀ᵐ φ ∂Measure.pi fun Y : (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents ↦
        D.fieldMeasure 𝔫 r s ρ Y,
      letI y := fun V : GField G (C.cellNum n) ↦
        ((GField.restrict (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds V, φ) :
          f.RSpace P hL ρ)
      letI Θ := fun V γ ↦ F (D.oldPoint (y V) γ) * (D.rCoordWeight hL 𝔫 r s (y V) γ : ℂ)
      ∀ V₀ ∈ U,
        (∃ m : D.RCoord ρ → ℝ, Integrable m (D.coordMeasure ρ) ∧
          ∀ᶠ V in 𝓝 V₀, ∀ᵐ γ ∂D.coordMeasure ρ, ‖Θ V γ‖ ≤ m γ) ∧
        ∀ᵐ γ ∂D.coordMeasure ρ, ContinuousAt (Θ · γ) V₀

/-- **An operation which treats nothing**, on a term whose integrand is almost everywhere a bounded
continuous function of the block field, as for the term of `ϱ₀` and for the terms with the label of
`ℓ₀` which have continuous representatives everywhere: the old fields are the values on the bonds of
the Haar measure, which move with the new field, and the others, which do not.  The measure of the
term is that of its component form without a density, `hw`, as for these two terms. -/
theorem integrandMovesContinuouslyOn_of_treatable_eq_empty (hρ : ρ.treatable = ∅)
    (hw : ∀ x, f.weightAt x = 1)
    {g : GField G (C.cellNum n) → ℂ} (hg : Continuous g) (hb : ∃ B, ∀ V, ‖g V‖ ≤ B)
    (hi : t.integrand =ᵐ[t.measure] g ∘ t.toBlock) :
    D.IntegrandMovesContinuouslyOn hL 𝔫 r s ρ Set.univ := by
  have h𝒳 : ρ.treated = ∅ := Finset.subset_empty.1 (hρ ▸ ρ.subset_treatable)
  have h₁ : ρ.first = ∅ := Finset.subset_empty.1 (h𝒳 ▸ ρ.first_subset)
  have : IsEmpty ρ.first := Finset.isEmpty_coe_sort.2 h₁
  obtain ⟨B, hB⟩ := hb
  refine ⟨g ∘ t.toBlock, hg.measurable.comp t.measurable_toBlock, hi.symm, .of_forall fun φ ↦ ?_⟩
  have hW (y : f.RSpace P hL ρ) (γ : D.RCoord ρ) : D.rCoordWeight hL 𝔫 r s y γ = 1 := by
    simp [rCoordWeight, Label.rBoxDensity, CoreTerm.rDecompositionWeight, lawDensity, density, hw,
      hρ, h𝒳, h₁]
  simp only [hW]
  refine fun V₀ _ ↦ ⟨⟨fun _ ↦ B, ?_, .of_forall fun V ↦ .of_forall fun γ ↦ ?_⟩,
    .of_forall fun γ ↦ ?_⟩
  · unfold coordMeasure
    rw [Measure.pi_of_empty]
    exact integrable_const _
  · simpa using hB _
  · -- the old field moves with `V` on the bonds of the Haar measure only
    have hψ (V : GField G (C.cellNum n)) :
        (fun (X) (hX : X ∈ ρ.first) ↦ (D.firstIntegral hX).point
          (D.rArg ⟨X, hX⟩ (D.rBlock (hL := hL) (GField.restrict _ V, φ)) γ)) =
        fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ 1 γ) := by
      funext X hX
      exact absurd hX (h₁ ▸ Finset.notMem_empty X)
    have hR : Continuous fun V : GField G (C.cellNum n) ↦
        D.rBlock (hL := hL) (ρ := ρ) (GField.restrict _ V, φ) := by
      have h := (GField.continuous_glue (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds).comp
        ((GField.continuous_restrict (G := G)
          (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds).prodMk
            (continuous_const (y := D.rRest hL φ)))
      exact h
    simp only [mul_one, Complex.ofReal_one, Function.comp_apply, oldPoint, hψ, toBlock_fibrePoint]
    exact (hg.comp ((GField.continuous_glue t.haarBonds).comp
      (((GField.continuous_restrict t.haarBonds).comp hR).prodMk (continuous_const
        (y := f.rest (φ.join fun X hX ↦
          (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ 1 γ))))))).continuousAt

/-! ### The continuous representative -/

variable {D}

/-- **The new integrand has a continuous representative** (Core, `eq:r-term`; Supplement
`S-prop:flat-values`) if the new label has no large fields and the integrand over the old fields
moves continuously with the new field, by dominated convergence. -/
theorem IntegrandMovesContinuouslyOn.hasContinuousRepresentativeOn [NeZero N]
    {U : Set (GField G (C.cellNum n))} (h : D.IntegrandMovesContinuouslyOn hL 𝔫 r s ρ U)
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    [IsEmpty (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents] :
    (D.rIntegratedTerm hL 𝔫 r s ρ).HasContinuousRepresentativeOn U := by
  obtain ⟨F, hF, hFt, hφ⟩ := h
  -- the new label has no components, so the fields of the components are one point
  rw [Measure.pi_of_empty _ isEmptyElim, ae_dirac_eq, Filter.eventually_pure] at hφ
  set y : GField G (C.cellNum n) → f.RSpace P hL ρ := fun V ↦
    (GField.restrict (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds V, isEmptyElim) with hy
  have hym : Measurable y := (GField.measurable_restrict _).prodMk measurable_const
  have hyb (z : f.RSpace P hL ρ) : y (D.rBlock z) = z := by
    have h₁ := GField.restrict_glue z.1 (D.rRest hL z.2)
    exact Prod.ext h₁ (funext fun Y ↦ isEmptyElim Y)
  have hm : Measurable fun p : GField G (C.cellNum n) × D.RCoord ρ ↦
      F (D.oldPoint (y p.1) p.2) * (D.rCoordWeight hL 𝔫 r s (y p.1) p.2 : ℂ) := by
    have h₁ : Measurable fun q : f.RSpace P hL ρ × D.RCoord ρ ↦
        F (D.oldPoint q.1 q.2) * (D.rCoordWeight hL 𝔫 r s q.1 q.2 : ℂ) :=
      (hF.comp (D.measurable_oldPoint hL ρ)).mul
        (Complex.measurable_ofReal.comp (D.measurable_rCoordWeight hL 𝔫 r s ρ))
    have h₂ : Measurable fun p : GField G (C.cellNum n) × D.RCoord ρ ↦ y p.1 :=
      hym.comp measurable_fst
    have h₃ := h₁.comp (h₂.prodMk measurable_snd)
    simp only [Function.comp_def] at h₃
    exact h₃
  set g : GField G (C.cellNum n) → ℂ := fun V ↦
    ∫ γ, F (D.oldPoint (y V) γ) * (D.rCoordWeight hL 𝔫 r s (y V) γ : ℂ) ∂D.coordMeasure ρ with hg
  have hgm : Measurable g := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hF' (z : f.RSpace P hL ρ) (h₁ : D.relicIndicator hL 𝔫 r s ρ z = 1) :
      D.rIntegrand hL 𝔫 r s F z = g (D.rBlock z) := by
    simp only [hg, hyb, rIntegrand, rWeight_eq_mul, h₁, one_mul]
  have hae : D.rIntegrand hL 𝔫 r s t.integrand =ᵐ[D.rMeasure hL 𝔫 r s ρ] g ∘ D.rBlock := by
    filter_upwards [hc.rIntegrand_congr_ae hρS hρ hFt, D.ae_relicIndicator_eq_one hL 𝔫 r s ρ]
      with z hz h₁ using hz.symm.trans (hF' z h₁)
  have hgc (V₀) (hV₀ : V₀ ∈ U) : ContinuousAt g V₀ := by
    obtain ⟨⟨m, hmi, hb⟩, hcont⟩ := hφ V₀ hV₀
    exact continuousAt_of_dominated
      (.of_forall fun V ↦ (hm.comp measurable_prodMk_left).aestronglyMeasurable) hb hmi hcont
  exact ⟨g, hgm, hae, hgc⟩

/-- The block field of the new term reads only the base values of the data of the operation. -/
theorem rBlock_congr {D' : f.ROperationData P} (h : D.base = D'.base) :
    D.rBlock (hL := hL) (ρ := ρ) = D'.rBlock := by
  cases D
  cases D'
  cases h
  rfl

/-- **The new term has a continuous representative for all data of the construction** (Core,
`lem:r-term`, `eq:r-term`; Supplement `S-prop:flat-values`), if the new label has no large fields
and the integrand over the old fields moves continuously with the new field for some data of the
construction with the same base values. -/
theorem IsConstruction.hasContinuousRepresentativeOn_rIntegratedTerm [NeZero N]
    {D' : f.ROperationData P} {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    {c : DensityConstants C G} (hc' : D'.IsConstruction S hL 𝔫 s) (hc : D.IsConstruction S hL 𝔫 s)
    (hb : D.base = D'.base) (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hT : t.IsIntegratedOutSetting P S 𝔫 r s c)
    [IsEmpty (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents]
    {U : Set (GField G (C.cellNum n))} (h : D.IntegrandMovesContinuouslyOn hL 𝔫 r s ρ U) :
    (D'.rIntegratedTerm hL 𝔫 r s ρ).HasContinuousRepresentativeOn U := by
  obtain ⟨g, hg, hae, hcont⟩ := h.hasContinuousRepresentativeOn hc hρS hρ
  have h₁ := (hc.rIntegrand_ae_eq hc' hb hρS hρ hT).symm.trans hae
  rw [rMeasure_congr hb] at h₁
  refine ⟨g, hg, h₁.trans (.of_forall fun y ↦ congrArg g ?_), hcont⟩
  exact congrFun (rBlock_congr hb) y

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean

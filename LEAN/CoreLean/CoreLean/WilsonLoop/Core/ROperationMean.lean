import CoreLean.WilsonLoop.Core.ROperationLift

/-!
# The operation `𝐑ϱ` averaged over the orientations — `def:r-operation`, `eq:joint-operation`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`, as restructured upstream on
17 Dec 2026) fixes the orientation of each small and old component before it operates: "In each
small and old component `X` choose independently and uniformly one of the `384` signed permutations
`r_X`.  Use it in all factors of `X`, including `χ'`, `G_{r_X}` and both measures of
`def:box-weight`.  Denote the resulting product average by `𝔼_r`."  Then

`𝐑ϱ = ∑_t 𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`   (`def:r-operation`(iv)),

so that the contribution of one component `X` on a term `τ` is
`(1/384) ∑_r [(1 - P^r_X) τ + 𝐑^r_X (Π^{Θ,r}_X τ)]` (`eq:joint-operation`).  The Supplement uses the
same mean for the numerator (`S-prop:ensemble-operation`).

The layer (i) of `thm:r-operation` (`Density.rOperationDensity`, `Core/ROperationLift.lean`) is the
operation at a fixed choice `r` of the orientations of the components of each term.  This file forms
its mean `𝔼_r`: a density whose terms are those of the layer (i) at every choice of the orientations
of a term, with the integrand multiplied by the uniform weight `384^{-#components}`.

## Main definitions

* `CoreLean.WilsonLoop.Label.Orientations`: the choices `r` of one signed permutation `r_X` of the
  axes for every small and old component `X` of a label, a finite type with `384^{#components}`
  elements (`Label.card_orientations`); `Label.Orientations.extend`: the choice as a function of
  all sets of cubes (`1` off the small and old components, where it is never read).
* `Label.orientationWeight`: the uniform weight `384^{-#components}` of a choice.
* `CoreTerm.rOperationMeanMeasure`: `𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, the mean operation on one
  term.
* `Density.rOperationMean`: `𝐑ϱ` with the mean over the orientations, as a density: the terms of
  `Density.rOperationDensity` at every choice of the orientations of each term, weighted.

## Main statements

* `Density.toMeasure_rOperationMean` (`def:r-operation`(iv)): the measure of the mean is
  `∑_t 𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`.
* `Density.isPositive_rOperationMean` (`lem:r-integrals`, the positivity).
* `CoreTerm.rOperationMeanMeasure_apply_univ`, `Density.toMeasure_rOperationMean_apply_univ`
  (`lem:r-integrals`, the total mass: "with `f = 1`, summation over `t` and `𝒳`, averaging over
  orientations, and `lem:r-decomposition`"): the mean has the total mass of `ϱ`.
* `Density.sum_complexIntegral_rOperationMean_term` (`lem:r-integrals`, for complex measures): at
  each term, the new terms of all orientations and choices integrate a test function of all the
  small and old components to its integral against the term.

## Implementation notes

* **The orientations are an index of the terms.**  The terms of the mean are indexed by the terms
  `τ_t`, the choices `r` of the orientations of all the small and old components of `τ_t`, and the
  choices `ρ` of `𝒳` and `𝒳₁`; each carries the weight `384^{-#components}` in its integrand.  The
  Core integrates `r` of the components of the first class and of the untreated components with the
  old fields, and keeps `r` of the components of the second class among the pending variables (and
  the indices, `thm:r-operation`(i)) with the mass `1/384` for each value.  The measures are the
  same (`toMeasure_rOperationMean`); the indexing here is finer.
* **The orientations of distinct terms are independent**: the mean is taken in each term, inside
  the sum over the terms (`∑_t 𝔼_r`), so the choice type of a term reads only its own label.
* **The measures of the box.**  The layer (i) forms the operations `𝐑_X` with the measures
  `Label.boxMean`, `Label.boxMeanGauge` of the earlier definition of the Core (`ν_X` the mean of
  the `ν^r_X`), and reads `r` only in the factors `Π^Θ_X`, `P_X`.  The restructured Core uses
  `ν^{r_X}_X` (`Label.rPrimeAt`, `Core/BoxWeightOrientation.lean`).  Until the layer (i) moves to
  it, the mean here is the mean over `r` of the factors, with the earlier `𝐑_X` (ledger #626).
  The statements of this file read the layer (i) only through `CoreTerm.rOperationMeasure` and
  the lemmas on it, so their text stands unchanged when it moves; their hypotheses change with
  it, since the fields of `CoreTerm.IsRIntegralsSetting` (`isBoxMeanMeasurable`, and
  `BoxNormaliserNeZero` over all isometries) are those of the earlier mean.
* The parameters `P`, `hL`, `𝔫`, `s`, `c`, `𝔱` are those of the layer (i).

## References

* Core, `def:box-weight`(iii), `def:r-operation`, `eq:joint-operation`, `lem:r-integrals` and its
  proof, `thm:r-operation`(i); Supplement, `S-prop:ensemble-operation`.
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The choices of the orientations -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)

/-- **A choice of the orientations of the small and old components** (Core, `def:r-operation`):
one signed permutation `r_X` of the axes, of the `384` isometries of `def:box-background`(ii), for
every small and old component `X` of the label. -/
abbrev Orientations : Type :=
  ℓ.smallOldComponents P → SignedPerm (Fin 4)

/-- **There are `384^{#components}` choices of the orientations.** -/
theorem card_orientations :
    Fintype.card (ℓ.Orientations P) = 384 ^ #(ℓ.smallOldComponents P) := by
  rw [Fintype.card_fun, card_signedPerm, Fintype.card_coe]

/-- **The uniform weight of a choice of the orientations**, `384^{-#components}`, of the product
average `𝔼_r` (Core, `def:r-operation`). -/
def orientationWeight : ℝ :=
  (Fintype.card (ℓ.Orientations P) : ℝ)⁻¹

theorem orientationWeight_eq :
    ℓ.orientationWeight P = ((384 : ℝ) ^ #(ℓ.smallOldComponents P))⁻¹ := by
  rw [orientationWeight, card_orientations, Nat.cast_pow, Nat.cast_ofNat]

theorem orientationWeight_nonneg : 0 ≤ ℓ.orientationWeight P :=
  inv_nonneg.2 (Nat.cast_nonneg _)

/-- The weights of all the choices sum to one. -/
theorem card_mul_orientationWeight :
    (Fintype.card (ℓ.Orientations P) : ℝ) * ℓ.orientationWeight P = 1 :=
  mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- The weight as an extended nonnegative real number: `(384^{#components})⁻¹`. -/
theorem ofReal_orientationWeight :
    ENNReal.ofReal (ℓ.orientationWeight P) = (Fintype.card (ℓ.Orientations P) : ℝ≥0∞)⁻¹ := by
  rw [orientationWeight, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos),
    ENNReal.ofReal_natCast]

namespace Orientations

variable {ℓ P}

/-- **A choice of the orientations as a function of all sets of cubes**: `r_X` at a small and old
component `X`, and `1` at the other sets, at which the operation reads no orientation. -/
def extend (r : ℓ.Orientations P) (X : Finset (C.pi n ℓ.ord_le).Idx) : SignedPerm (Fin 4) :=
  if h : X ∈ ℓ.smallOldComponents P then r ⟨X, h⟩ else 1

@[simp]
theorem extend_of_mem (r : ℓ.Orientations P) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h : X ∈ ℓ.smallOldComponents P) : r.extend X = r ⟨X, h⟩ := by
  simp [extend, h]

theorem extend_of_notMem (r : ℓ.Orientations P) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h : X ∉ ℓ.smallOldComponents P) : r.extend X = 1 := by
  simp [extend, h]

end Orientations

end Label

/-! ### The mean on one term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)
  (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)

/-- **The mean operation on one term** (Core, `def:r-operation`(iv), `eq:joint-operation`):
`𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, the uniform average over the choices `r` of the orientations
of the small and old components of `τ_t` of the operation at `r` (`rOperationMeasure`).  The
operation at `r` still has the earlier `𝐑_X` (`Label.boxMean`), so this is the Core's `𝔼_r` only in
its total mass and in the integrals of functions which do not read the boxes; the Core's
`ν^{r_X}_X` is the follow-up (S3b). -/
def rOperationMeanMeasure : Measure (GField G (C.cellNum n)) :=
  (Fintype.card (t.label.Orientations P.toOperationParams) : ℝ≥0∞)⁻¹ •
    ∑ r : t.label.Orientations P.toOperationParams, t.rOperationMeasure P hL 𝔫 r.extend s

/-- **The mean operation on a positive term has its total mass** (Core, `lem:r-integrals`, the
total mass, at one term), when the hypotheses of `lem:r-integrals` hold at every choice of the
orientations ("the following integral identities hold at each fixed choice of orientations"). -/
theorem rOperationMeanMeasure_apply_univ [NeZero N] [ConnectedSpace G.carrier] {B₃ : ℝ}
    (ht : t.IsPositive)
    (h : ∀ r : t.label.Orientations P.toOperationParams,
      t.IsRIntegralsSetting P hL 𝔫 r.extend s B₃) :
    t.rOperationMeanMeasure P hL 𝔫 s Set.univ = t.mass := by
  have hc : (Fintype.card (t.label.Orientations P.toOperationParams) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [rOperationMeanMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_congr rfl fun r _ ↦ t.rOperationMeasure_apply_univ P hL 𝔫 _ s ht (h r),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]

end CoreTerm

/-! ### The mean on a density -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  (ϱ : Density C G n) (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The operation `𝐑ϱ` averaged over the orientations, as a density** (Core, `def:r-operation`,
`eq:joint-operation`): its terms are indexed by the terms `τ_t` of `ϱ`, the choices `r` of the
orientations of the small and old components of `τ_t` (`Label.Orientations`) and the choices `ρ` of
`𝒳` and `𝒳₁` (`Label.SmallOldChoice`); the term `(t, r, ρ)` is the term of the layer (i) at the
orientations `r` (`CoreTerm.rOperationCoreTerm`) with the integrand multiplied by the weight
`384^{-#components}` (`Label.orientationWeight`).  The couplings are those of `ϱ`.  Its measure is
`∑_t 𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}` (`toMeasure_rOperationMean`), with the earlier `𝐑_X`
(`Label.boxMean`): it is the Core's `𝔼_r` only in its total mass and in the integrals of functions
which do not read the boxes; the Core's `ν^{r_X}_X` is the follow-up (S3b). -/
def rOperationMean : Density C G n where
  Index := Σ i : ϱ.Index, (ϱ.term i).label.Orientations P.toOperationParams ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams
  term p := ((ϱ.term p.1).rOperationCoreTerm P hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).mulIntegrand
    (fun _ ↦ ((ϱ.term p.1).label.orientationWeight P.toOperationParams : ℂ)) measurable_const
  couplings := ϱ.couplings

@[simp]
theorem rOperationMean_Index :
    (ϱ.rOperationMean P hL 𝔫 s c 𝔱).Index = Σ i : ϱ.Index,
      (ϱ.term i).label.Orientations P.toOperationParams ×
        (ϱ.term i).label.SmallOldChoice P.toOperationParams :=
  rfl

@[simp]
theorem rOperationMean_term (i : ϱ.Index) (r : (ϱ.term i).label.Orientations P.toOperationParams)
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams) :
    (ϱ.rOperationMean P hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩ =
      ((ϱ.term i).rOperationCoreTerm P hL 𝔫 r.extend s c 𝔱 ρ.choice).mulIntegrand
        (fun _ ↦ ((ϱ.term i).label.orientationWeight P.toOperationParams : ℂ)) measurable_const :=
  rfl

@[simp]
theorem rOperationMean_couplings : (ϱ.rOperationMean P hL 𝔫 s c 𝔱).couplings = ϱ.couplings :=
  rfl

/-- The measure of the term `(t, r, ρ)` of the mean is the weight `384^{-#components}` times the
measure of the part `ρ` of `𝐑` on `τ_t` at the orientations `r`. -/
theorem toMeasure_rOperationMean_term (i : ϱ.Index)
    (r : (ϱ.term i).label.Orientations P.toOperationParams)
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams) :
    ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term ⟨i, r, ρ⟩).toMeasure =
      (Fintype.card ((ϱ.term i).label.Orientations P.toOperationParams) : ℝ≥0∞)⁻¹ •
        ((ϱ.term i).rOperationTerm P hL 𝔫 r.extend s ρ.choice).toMeasure := by
  rw [← Label.ofReal_orientationWeight]
  exact ExpansionTerm.toMeasure_mulIntegrand_ofReal _ (Label.orientationWeight_nonneg _ _)

/-- **The measure of the mean is `∑_t 𝔼_r ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`** (Core,
`def:r-operation`(iv)), for every density: the sum over the terms of
`CoreTerm.rOperationMeanMeasure`.  For a positive density this is the Core's formula; in general it
is the identity of the measures `toMeasure` of the parts `(Re F)⁺` of the terms.  The operations
`𝐑_X` are the earlier ones (`Label.boxMean`), so this is the Core's measure only in its total mass
and in the integrals of functions which do not read the boxes; the Core's `ν^{r_X}_X` is the
follow-up (S3b). -/
theorem toMeasure_rOperationMean :
    (ϱ.rOperationMean P hL 𝔫 s c 𝔱).toMeasure =
      Measure.sum fun i ↦ (ϱ.term i).rOperationMeanMeasure P hL 𝔫 s := by
  refine (Measure.sum_sigma (κ := fun i ↦ (ϱ.term i).label.Orientations P.toOperationParams ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams)
    fun p ↦ ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term p).toMeasure).trans ?_
  congr 1 with i : 1
  simp only [Measure.sum_fintype, Fintype.sum_prod_type]
  simp only [toMeasure_rOperationMean_term, ← Finset.smul_sum,
    CoreTerm.sum_toMeasure_rOperationTerm, CoreTerm.rOperationMeanMeasure]

/-- **The mean is positive for a positive density** (Core, `lem:r-integrals`, the positivity), with
no further hypothesis. -/
theorem isPositive_rOperationMean (hϱ : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.rOperationMean P hL 𝔫 s c 𝔱).toDensityExpansion.IsPositive := fun p ↦
  ExpansionTerm.isPositive_mulIntegrand
    (Label.isPositive_rComponentsTerm ((ϱ.term p.1).isPositive_rDecompositionTerm P hL 𝔫
      p.2.1.extend s _ (hϱ p.1))) measurable_const
    fun _ ↦ Complex.zero_le_real.2 (Label.orientationWeight_nonneg _ _)

/-- **The mean has the total mass of `ϱ`** (Core, `lem:r-integrals`: "with `f = 1`, summation over
`t` and `𝒳`, averaging over orientations, and `lem:r-decomposition` it gives the total mass"), for
a positive density whose terms satisfy the hypotheses `CoreTerm.IsRIntegralsSetting` at every
choice of the orientations (with constants `B₃ i` of `thm:minimiser`): the total mass at each choice
(`CoreTerm.rOperationMeasure_apply_univ`, through `Density.toMeasure_rOperation_apply_univ`'s
argument at each term), averaged. -/
theorem toMeasure_rOperationMean_apply_univ [ConnectedSpace G.carrier] {B₃ : ϱ.Index → ℝ}
    (hϱ : ϱ.toDensityExpansion.IsPositive)
    (h : ∀ i, ∀ r : (ϱ.term i).label.Orientations P.toOperationParams,
      (ϱ.term i).IsRIntegralsSetting P hL 𝔫 r.extend s (B₃ i)) :
    (ϱ.rOperationMean P hL 𝔫 s c 𝔱).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [toMeasure_rOperationMean, Measure.sum_apply _ MeasurableSet.univ,
    DensityExpansion.toMeasure_apply_univ]
  exact tsum_congr fun i ↦ (ϱ.term i).rOperationMeanMeasure_apply_univ P hL 𝔫 s (hϱ i) (h i)

/-- **At each term, the new terms of all the orientations and choices integrate a test function to
its integral against the term** (Core, `lem:r-integrals`, for complex measures, averaged over the
orientations): `∑_{r, ρ} ∫ f d𝐓[(t, r, ρ)] = ∫ f d𝐓[τ_t]` for every bounded strongly measurable `f`
which does not read the field on the bonds with an end in a box `Λ_X` of a small and old component,
when the hypotheses of `lem:r-integrals` hold at every choice of the orientations
(`CoreTerm.sum_complexIntegral_rOperationTerm` at each choice). -/
theorem sum_complexIntegral_rOperationMean_term [ConnectedSpace G.carrier] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {B₃ : ℝ} (i : ϱ.Index)
    (h : ∀ r : (ϱ.term i).label.Orientations P.toOperationParams,
      (ϱ.term i).IsRIntegralsSetting P hL 𝔫 r.extend s B₃)
    {f : GField G (C.cellNum n) → E}
    (hf : (ϱ.term i).label.IsRIntegralsTest P ((ϱ.term i).smallOldComponents P) f) :
    ∑ p : (ϱ.term i).label.Orientations P.toOperationParams ×
        (ϱ.term i).label.SmallOldChoice P.toOperationParams,
      ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term ⟨i, p⟩).complexIntegral f =
      (ϱ.term i).complexIntegral f := by
  have hw : ∀ p : (ϱ.term i).label.Orientations P.toOperationParams ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams,
      ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term ⟨i, p⟩).complexIntegral f =
        ((ϱ.term i).label.orientationWeight P.toOperationParams : ℂ) •
          ((ϱ.term i).rOperationTerm P hL 𝔫 p.1.extend s p.2.choice).complexIntegral f :=
    fun p ↦ ExpansionTerm.complexIntegral_mulIntegrand_const _ _ f
  simp only [hw, Fintype.sum_prod_type, ← Finset.smul_sum,
    fun r ↦ (ϱ.term i).sum_complexIntegral_rOperationTerm P hL 𝔫 _ s (h r) hf, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Label.card_mul_orientationWeight, Complex.ofReal_one, one_smul]

end Density

end WilsonLoop

end CoreLean

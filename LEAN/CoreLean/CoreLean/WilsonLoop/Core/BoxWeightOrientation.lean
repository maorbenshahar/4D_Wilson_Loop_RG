import CoreLean.WilsonLoop.Core.BoxWeightLocality

/-!
# The measures of the box and the operations `𝐑'_X`, `𝐑̄'_X` at a fixed orientation

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-weight`, as restructured upstream on
17 Dec 2026) fixes the orientation `r` of a small and old component `X` once, uses it in all the
factors of `X`, and forms the operations of `X` with the measures at this `r`:

* (iii) "At fixed `r` write `ν_X = ν^r_X` and let `ν̄_X = ν̄^r_X` be the image of its product with
  normalised Haar measure on gauge transformations `u` in `Λ_X` under `(V_n, u) ↦ V_n^u`."
* (iv) `𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out` and `𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`.

The average over the `384` orientations is taken afterwards, of the whole operation
(`def:r-operation`, `eq:joint-operation`; `Density.rOperationMean`, `Core/ROperationMean.lean`).
This file defines `ν̄^r_X`, `𝐑'^r_X`, `𝐑̄'^r_X` from the measure `ν^r_X` (`Label.boxMeasureAt`,
`Core/BoxWeight.lean`) and proves `lem:r-normalisation` at a fixed orientation.  The measures
`Label.boxMean`, `Label.boxMeanGauge` and the operations `Label.rPrime`, `Label.rPrimeGauge` of
`Core/BoxWeight.lean` are the earlier definition of the Core, with `ν_X = (1/384) ∑_r ν^r_X`; they
are superseded by the ones here, and their consumers move to these in a follow-up.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxMeasureGaugeAt`: `ν̄^r_X`, the average of `ν^r_X` over the gauge
  transformations of the points of `T^{(n)}` in `Λ_X`.
* `Label.rPrimeAt`, `Label.rPrimeGaugeAt`: `𝐑'^r_X` and `𝐑̄'^r_X` (`eq:r-prime` at the
  orientation `r`).
* `Label.boxMeasureAtKernel`, `Label.boxMeasureGaugeAtKernel`: `ν^r_X` and `ν̄^r_X` as kernels from
  the outer field, total (`Kernel.ofFun`); `Label.boxKernelAt`: the kernel of `𝐑̄'^r_X` (`true`)
  and of `𝐑'^r_X` (`false`).

## Main statements

* `Label.isProbabilityMeasure_boxMeasureGaugeAt` (`lem:r-normalisation`(i)): `ν̄^r_X` is a
  probability measure where `𝒩^r_X ≠ 0`.
* `Label.boxMeasureGaugeAt_glue`, `Label.rPrimeAt_congr_outer`, `Label.rPrimeGaugeAt_congr_outer`
  (`def:box-weight`(ii), `eq:r-prime`): the operations depend on `τ` through `τ^out` only;
  `Label.boxMeasureGaugeAt_congr`, `Label.boxKernelAt_glue_of_disjoint`: the measures of the box
  read the outer field in `X` only.
* `Label.integral_rPrimeAt`, `Label.rPrimeAt_apply_univ` (`lem:r-normalisation`(ii)),
  `Label.integral_rPrimeGaugeAt` (`lem:r-normalisation`(iii)), at the orientation `r`.
* `Label.rPrimeAt_eq_resample`, `Label.rPrimeGaugeAt_eq_resample`: the operations are the
  resamplings with the kernels `boxKernelAt`.

## Implementation notes

* **The hypotheses.**  At a fixed orientation the measurability of the box is
  `Label.IsBoxWeightMeasurable` at this orientation, and the normalisation asks `𝒩^r_X ≠ 0` at this
  orientation only.  The Core's `lem:r-normalisation` keeps the hypothesis "`𝒩^r_X > 0` for all
  `r`" of the earlier mean; the statements here, which take it at one `r`, are more general.
* As for the mean, the measures are defined at every outer field without hypotheses, the kernels
  are total (`Kernel.ofFun`, the junk value `0` where the family is not measurable), and the
  operations are `GField.resample`.

## References

* Core, `def:box-weight`, `eq:r-prime`, `lem:r-normalisation`, `def:r-operation`,
  `eq:joint-operation`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The definitions -/

section Definitions

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The measure `ν̄^r_X`** (Core, `def:box-weight`(iii)) at the outer field `V`: the image of
`ν^r_X ⊗ Haar(u)` under `(v, u) ↦ u • v`, `u` the gauge transformations of the points in `Λ_X`,
that is the average of `ν^r_X` over `Haar(u)` (`Measure.smulAverage`). -/
def boxMeasureGaugeAt (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (ℓ.boxMeasureAt P X 𝔫 R s V).smulAverage (ℓ.boxGaugeHaar P X G)

/-- **The operation `𝐑'_X` at the orientation `r`** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑'_X τ = ν^r_X(·; V^out_n) ⊗ τ^out`, the field on the bonds with an end in `Λ_X` resampled with
the law `ν^r_X` (`GField.resample`). -/
def rPrimeAt (τ : Measure (GField G (C.cellNum n))) : Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeasureAt P X 𝔫 R s) τ

/-- **The operation `𝐑̄'_X` at the orientation `r`** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑̄'_X τ = ν̄^r_X(·; V^out_n) ⊗ τ^out`. -/
def rPrimeGaugeAt (τ : Measure (GField G (C.cellNum n))) : Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeasureGaugeAt P X 𝔫 R s) τ

/-- **`ν^r_X` as a kernel** from the outer field to the values on the bonds with an end in `Λ_X`
(`Kernel.ofFun`): `ν^r_X` where it is measurable in the outer field, as under
`IsBoxWeightMeasurable` (`boxMeasureAtKernel_apply`), and the junk value `0` otherwise. -/
def boxMeasureAtKernel : Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.ofFun (ℓ.boxMeasureAt P X 𝔫 R s)

/-- **`ν̄^r_X` as a kernel** (`Kernel.ofFun`): `ν̄^r_X` where it is measurable in the outer field,
as under `IsBoxWeightMeasurable` (`boxMeasureGaugeAtKernel_apply`), and the junk value `0`
otherwise. -/
def boxMeasureGaugeAtKernel :
    Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.ofFun (ℓ.boxMeasureGaugeAt P X 𝔫 R s)

/-- **The kernels of the box at the orientation `r`**: `ν̄^r_X` (`true`, the kernel of `𝐑̄'^r_X`)
and `ν^r_X` (`false`, the kernel of `𝐑'^r_X`). -/
def boxKernelAt (b : Bool) : Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  bif b then ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s else ℓ.boxMeasureAtKernel P X 𝔫 R s

@[simp]
theorem boxKernelAt_true :
    ℓ.boxKernelAt P X 𝔫 R s true = ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s :=
  rfl

@[simp]
theorem boxKernelAt_false : ℓ.boxKernelAt P X 𝔫 R s false = ℓ.boxMeasureAtKernel P X 𝔫 R s :=
  rfl

/-- `𝐑'^r_X` is the resampling with the kernel `ν^r_X`. -/
theorem rPrimeAt_eq_resample (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rPrimeAt P X 𝔫 R s τ = GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s false) τ := by
  rw [boxKernelAt_false, boxMeasureAtKernel, GField.resample_ofFun, rPrimeAt]

/-- `𝐑̄'^r_X` is the resampling with the kernel `ν̄^r_X`. -/
theorem rPrimeGaugeAt_eq_resample (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rPrimeGaugeAt P X 𝔫 R s τ = GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s true) τ := by
  rw [boxKernelAt_true, boxMeasureGaugeAtKernel, GField.resample_ofFun, rPrimeGaugeAt]

end Definitions

/-! ### The masses and the outer field -/

section Measures

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {τ : Measure (GField G (C.cellNum n))}

/-- The total mass of `ν^r_X` is at most one. -/
theorem boxMeasureAt_apply_univ_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAt P X 𝔫 R s V Set.univ ≤ 1 :=
  prob_le_one

/-- The total mass of `ν̄^r_X` is that of `ν^r_X`. -/
theorem boxMeasureGaugeAt_apply_univ (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V Set.univ = ℓ.boxMeasureAt P X 𝔫 R s V Set.univ := by
  rw [boxMeasureGaugeAt, Measure.smulAverage_apply_univ,
    measure_univ (μ := ℓ.boxGaugeHaar P X G), mul_one]

/-- The total mass of `ν̄^r_X` is at most one. -/
theorem boxMeasureGaugeAt_apply_univ_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V Set.univ ≤ 1 :=
  (boxMeasureGaugeAt_apply_univ V).trans_le (boxMeasureAt_apply_univ_le_one V)

/-- **`ν̄^r_X` is a probability measure where `𝒩^r_X ≠ 0`** (Core, `lem:r-normalisation`(i)). -/
theorem isProbabilityMeasure_boxMeasureGaugeAt [NeZero N] {V : GField G (C.cellNum n)}
    (h : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    IsProbabilityMeasure (ℓ.boxMeasureGaugeAt P X 𝔫 R s V) := by
  have := isProbabilityMeasure_boxMeasureAt h
  unfold boxMeasureGaugeAt
  infer_instance

/-- **`ν̄^r_X` reads the outer field only off the bonds with an end in `Λ_X`.** -/
@[simp]
theorem boxMeasureGaugeAt_glue (v : ℓ.treatedBoxBonds P X → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s (GField.glue _ v V) = ℓ.boxMeasureGaugeAt P X 𝔫 R s V := by
  rw [boxMeasureGaugeAt, boxMeasureAt_glue, boxMeasureGaugeAt]

/-- **`𝐑'^r_X τ` depends on `τ` only through `τ^out`** (Core, `eq:r-prime`). -/
theorem rPrimeAt_congr_outer {τ' : Measure (GField G (C.cellNum n))}
    (h : τ.map (GField.restrictCompl (ℓ.treatedBoxBonds P X)) =
      τ'.map (GField.restrictCompl (ℓ.treatedBoxBonds P X))) :
    ℓ.rPrimeAt P X 𝔫 R s τ = ℓ.rPrimeAt P X 𝔫 R s τ' :=
  GField.resample_congr_outer_of_le ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one
    boxMeasureAt_glue h

/-- **`𝐑̄'^r_X τ` depends on `τ` only through `τ^out`** (Core, `eq:r-prime`). -/
theorem rPrimeGaugeAt_congr_outer {τ' : Measure (GField G (C.cellNum n))}
    (h : τ.map (GField.restrictCompl (ℓ.treatedBoxBonds P X)) =
      τ'.map (GField.restrictCompl (ℓ.treatedBoxBonds P X))) :
    ℓ.rPrimeGaugeAt P X 𝔫 R s τ = ℓ.rPrimeGaugeAt P X 𝔫 R s τ' :=
  GField.resample_congr_outer_of_le ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one
    boxMeasureGaugeAt_glue h

/-- **`𝐑'^r_X τ` is s-finite** for an s-finite `τ`. -/
instance [SFinite τ] : SFinite (ℓ.rPrimeAt P X 𝔫 R s τ) :=
  GField.sFinite_resample ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one

/-- **`𝐑̄'^r_X τ` is s-finite** for an s-finite `τ`. -/
instance [SFinite τ] : SFinite (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) :=
  GField.sFinite_resample ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one

/-- **`𝐑'^r_X τ` is finite** for a finite `τ`. -/
instance [IsFiniteMeasure τ] : IsFiniteMeasure (ℓ.rPrimeAt P X 𝔫 R s τ) :=
  GField.isFiniteMeasure_resample ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one

/-- **`𝐑̄'^r_X τ` is finite** for a finite `τ`. -/
instance [IsFiniteMeasure τ] : IsFiniteMeasure (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) :=
  GField.isFiniteMeasure_resample ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one

end Measures

/-! ### The kernels -/

section Kernels

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ}

instance : IsFiniteKernel (ℓ.boxMeasureAtKernel P X 𝔫 R s) :=
  Kernel.isFiniteKernel_ofFun ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one

instance : IsFiniteKernel (ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s) :=
  Kernel.isFiniteKernel_ofFun ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one

instance (b : Bool) : IsFiniteKernel (ℓ.boxKernelAt P X 𝔫 R s b) := by
  cases b
  · exact inferInstanceAs (IsFiniteKernel (ℓ.boxMeasureAtKernel P X 𝔫 R s))
  · exact inferInstanceAs (IsFiniteKernel (ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s))

/-- **`ν̄^r_X` is measurable in the outer field**, under `IsBoxWeightMeasurable`: it is the average
of the kernel `ν^r_X` over the gauge transformations (`Kernel.smulAverage`). -/
theorem measurable_boxMeasureGaugeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxMeasureGaugeAt P X 𝔫 R s) := by
  convert ((ℓ.boxMeasureAtKernel P X 𝔫 R s).smulAverage (ℓ.boxGaugeHaar P X G)).measurable
    using 1
  ext1 V
  rw [Kernel.smulAverage_apply, boxMeasureAtKernel, Kernel.coe_ofFun (measurable_boxMeasureAt H),
    boxMeasureGaugeAt]

theorem coe_boxMeasureAtKernel [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ⇑(ℓ.boxMeasureAtKernel P X 𝔫 R s) = ℓ.boxMeasureAt P X 𝔫 R s :=
  Kernel.coe_ofFun (measurable_boxMeasureAt H)

/-- Under `IsBoxWeightMeasurable`, the kernel `boxMeasureAtKernel` is `ν^r_X`. -/
theorem boxMeasureAtKernel_apply [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAtKernel P X 𝔫 R s V = ℓ.boxMeasureAt P X 𝔫 R s V := by
  rw [coe_boxMeasureAtKernel H]

theorem coe_boxMeasureGaugeAtKernel [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ⇑(ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s) = ℓ.boxMeasureGaugeAt P X 𝔫 R s :=
  Kernel.coe_ofFun (measurable_boxMeasureGaugeAt H)

/-- Under `IsBoxWeightMeasurable`, the kernel `boxMeasureGaugeAtKernel` is `ν̄^r_X`. -/
theorem boxMeasureGaugeAtKernel_apply [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s V = ℓ.boxMeasureGaugeAt P X 𝔫 R s V := by
  rw [coe_boxMeasureGaugeAtKernel H]

/-- **Under `IsBoxWeightMeasurable`, `ν̄^r_X` is the average of `ν^r_X` over the gauge
transformations**, as kernels (Core, `def:box-weight`(iii)). -/
theorem boxMeasureGaugeAtKernel_eq_smulAverage [NeZero N]
    (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s =
      (ℓ.boxMeasureAtKernel P X 𝔫 R s).smulAverage (ℓ.boxGaugeHaar P X G) := by
  ext1 V
  rw [Kernel.smulAverage_apply, boxMeasureAtKernel_apply H, boxMeasureGaugeAtKernel_apply H,
    boxMeasureGaugeAt]

/-- **The kernel `ν^r_X` is a probability measure** at an outer field where `𝒩^r_X ≠ 0` (Core,
`lem:r-normalisation`(i)), under `IsBoxWeightMeasurable`. -/
theorem boxMeasureAtKernel_apply_univ [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {V : GField G (C.cellNum n)} (hV : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.boxMeasureAtKernel P X 𝔫 R s V Set.univ = 1 := by
  rw [boxMeasureAtKernel_apply H]
  exact (isProbabilityMeasure_boxMeasureAt hV).measure_univ

/-- **The kernel `ν^r_X` is almost surely a probability measure** where `𝒩^r_X ≠ 0` almost
surely (Core, `lem:r-normalisation`(i)), along any map `f` to the outer fields, under
`IsBoxWeightMeasurable`. -/
theorem ae_boxMeasureAtKernel_apply_univ [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → GField G (C.cellNum n)}
    (hN : ∀ᵐ x ∂μ, ℓ.boxNormaliser P X 𝔫 R s (f x) ≠ 0) :
    ∀ᵐ x ∂μ, ℓ.boxMeasureAtKernel P X 𝔫 R s (f x) Set.univ = 1 :=
  hN.mono fun _ hx ↦ boxMeasureAtKernel_apply_univ H hx

end Kernels

/-! ### The locality in `X` -/

section Locality

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} (hX : ℓ.IsSmallOld P.toOperationParams X)
  {V V' : GField G (C.cellNum n)}
  (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = V' b.1 b.2)
include hX hV

/-- **`ν̄^r_X` reads the outer field on the bonds of `X` with no end in `Λ_X` only** (Core,
`def:box-weight`(ii), (iii)). -/
theorem boxMeasureGaugeAt_congr :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V = ℓ.boxMeasureGaugeAt P X 𝔫 R s V' := by
  rw [boxMeasureGaugeAt, boxMeasureAt_congr hX hV, boxMeasureGaugeAt]

/-- The kernels of the box at the orientation `r` read the outer field on the bonds of `X` with
no end in `Λ_X` only. -/
theorem boxKernelAt_congr (b : Bool) :
    ℓ.boxKernelAt P X 𝔫 R s b V = ℓ.boxKernelAt P X 𝔫 R s b V' := by
  cases b
  · exact Kernel.ofFun_apply_congr (boxMeasureAt_congr hX hV)
  · exact Kernel.ofFun_apply_congr (boxMeasureGaugeAt_congr hX hV)

end Locality

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ}

/-- **The kernels of the box at the orientation `r` do not read the field on bonds outside `X`**:
a field glued on a set of bonds disjoint from the bonds in `X` has the same `ν^r_X` and `ν̄^r_X`,
as the commutation of the operations of different components asks
(`GField.resampleKernel_comp_comm`). -/
theorem boxKernelAt_glue_of_disjoint (hX : ℓ.IsSmallOld P.toOperationParams X)
    {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : Disjoint B (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))) (b : Bool)
    (v : B → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.boxKernelAt P X 𝔫 R s b (GField.glue B v V) = ℓ.boxKernelAt P X 𝔫 R s b V :=
  boxKernelAt_congr hX (fun _ hc ↦
    GField.glue_of_notMem (Finset.disjoint_right.1 hB (Scales.mem_outerBonds.1 hc).1)) b

/-! ### The operations of different components commute -/

section Comm

variable {Y : Finset (C.pi n ℓ.ord_le).Idx} {R' : SignedPerm (Fin 4)}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y)
  (τ : Measure (GField G (C.cellNum n)))
include hX hY hXY

/-- **The resamplings of the boxes of two distinct small and old components commute** (Core, the
remark after `def:r-operation`), each at its own orientation and with the kernel `ν̄` or `ν` at each
box: the boxes have no bond in common, and the kernel of each box does not read the field on the
other (`boxKernelAt_glue_of_disjoint`). -/
theorem resample_boxKernelAt_comm (b b' : Bool) :
    GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b)
        (GField.resample _ (ℓ.boxKernelAt P Y 𝔫 R' s b') τ) =
      GField.resample _ (ℓ.boxKernelAt P Y 𝔫 R' s b')
        (GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b) τ) :=
  GField.resample_comm _ _ (hX.disjoint_treatedBoxBonds hY hXY)
    (boxKernelAt_glue_of_disjoint hX (hX.disjoint_treatedBoxBonds_bondsWithin hY hXY) b)
    (boxKernelAt_glue_of_disjoint hY (hY.disjoint_treatedBoxBonds_bondsWithin hX hXY.symm) b')
    τ

/-- **`𝐑'^r_X` and `𝐑'^{r'}_Y` commute** for distinct small and old components `X`, `Y` (Core, the
remark after `def:r-operation`). -/
theorem rPrimeAt_comm :
    ℓ.rPrimeAt P X 𝔫 R s (ℓ.rPrimeAt P Y 𝔫 R' s τ) =
      ℓ.rPrimeAt P Y 𝔫 R' s (ℓ.rPrimeAt P X 𝔫 R s τ) := by
  simpa only [rPrimeAt_eq_resample] using resample_boxKernelAt_comm hX hY hXY τ false false

/-- **`𝐑̄'^r_X` and `𝐑̄'^{r'}_Y` commute** for distinct small and old components `X`, `Y`. -/
theorem rPrimeGaugeAt_comm :
    ℓ.rPrimeGaugeAt P X 𝔫 R s (ℓ.rPrimeGaugeAt P Y 𝔫 R' s τ) =
      ℓ.rPrimeGaugeAt P Y 𝔫 R' s (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) := by
  simpa only [rPrimeGaugeAt_eq_resample] using resample_boxKernelAt_comm hX hY hXY τ true true

/-- **`𝐑̄'^r_X` and `𝐑'^{r'}_Y` commute** for distinct small and old components `X`, `Y`. -/
theorem rPrimeGaugeAt_rPrimeAt_comm :
    ℓ.rPrimeGaugeAt P X 𝔫 R s (ℓ.rPrimeAt P Y 𝔫 R' s τ) =
      ℓ.rPrimeAt P Y 𝔫 R' s (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) := by
  simpa only [rPrimeAt_eq_resample, rPrimeGaugeAt_eq_resample] using
    resample_boxKernelAt_comm hX hY hXY τ true false

end Comm

/-! ### The normalisation at a fixed orientation (`lem:r-normalisation`) -/

section Normalisation

variable {τ : Measure (GField G (C.cellNum n))}

/-- **`𝐑'^r_X` keeps the integral of a function which does not read the field on the bonds with an
end in `Λ_X`** (Core, `lem:r-normalisation`(ii), at the orientation `r`), where `𝒩^r_X > 0`
(`τ`-a.e.), for every strongly measurable function `f`. -/
theorem integral_rPrimeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : ∀ᵐ V ∂τ, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f)
    (hfB : ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    ∫ W, f W ∂ℓ.rPrimeAt P X 𝔫 R s τ = ∫ W, f W ∂τ := by
  rw [rPrimeAt, ← coe_boxMeasureAtKernel H]
  exact GField.integral_resample_of_glue _ τ (ae_boxMeasureAtKernel_apply_univ H (f := id) hN) hf
    hfB

/-- **`𝐑'^r_X` keeps the total mass** (Core, `lem:r-normalisation`(ii), `f = 1`, at the
orientation `r`), where `𝒩^r_X > 0` (`τ`-a.e.). -/
theorem rPrimeAt_apply_univ [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : ∀ᵐ V ∂τ, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.rPrimeAt P X 𝔫 R s τ Set.univ = τ Set.univ := by
  rw [rPrimeAt, ← coe_boxMeasureAtKernel H]
  exact GField.resample_apply_univ _ τ (ae_boxMeasureAtKernel_apply_univ H (f := id) hN)

/-- **`𝐑̄'^r_X` and `𝐑'^r_X` give the same integral to a gauge invariant function** (Core,
`lem:r-normalisation`(iii), at the orientation `r`): to every strongly measurable function `f`
invariant under the gauge transformations of the points of `T^{(n)}` in `Λ_X`. -/
theorem integral_rPrimeGaugeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) (n := C.cellNum n)
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))), ∀ W,
        f (u • W) = f W) :
    ∫ W, f W ∂ℓ.rPrimeGaugeAt P X 𝔫 R s τ = ∫ W, f W ∂ℓ.rPrimeAt P X 𝔫 R s τ := by
  rw [rPrimeGaugeAt, rPrimeAt, ← coe_boxMeasureGaugeAtKernel H,
    boxMeasureGaugeAtKernel_eq_smulAverage H, ← coe_boxMeasureAtKernel H]
  exact GField.integral_resample_smulAverage _ τ (ℓ.boxGaugeHaar P X G)
    ae_boxGaugeHaar_mem_trivialOff containsBondsAt_treatedBoxBonds hf hfA

end Normalisation

end Label

end WilsonLoop

end CoreLean

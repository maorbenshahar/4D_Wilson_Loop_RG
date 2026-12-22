import CoreLean.WilsonLoop.Core.TreatedBoxRegion
import CoreLean.WilsonLoop.Lattice.RootedForestSlice

/-!
# The slice of the box and the Haar measure

The measure `ν^r_X` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-weight`(ii))
lives on the fields of the box `Λ_X` which equal `1` on the gauge tree `G_r`, and `ν̄^r_X`, its
average over the gauge transformations of the points of `Λ_X`, on all the fields of the box.  This
file proves `lem:box-slice`: `(v, u) ↦ v^u` is a bijection which carries the product of the Haar
measures of the slice and of the transformations to the Haar measure of the field on the bonds
with an end in `Λ_X`, and so `ν̄^r_X` has with respect to it the density
`V ↦ w^r_X(V^{u_V})/𝒩^r_X`, `u_V` the transformation with `V^{u_V} = 1` on `G_r`.

The statements are those of `Lattice/RootedForestSlice.lean` at the forest `G_r`.  They hold as soon
as `G_r` is a forest which spans the points of `T^{(n)}` in `Λ_X` and is rooted outside them, and
take this forest as an argument; for a small and old `X` it is `IsSmallOld.boxGaugeForest`, since
the box is then shorter than the torus.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxGaugeForest`: `G_r` of the box of a small and old
  component, as a forest.
* `CoreLean.WilsonLoop.Label.boxGauge`: the transformation `u_V`.
* `CoreLean.WilsonLoop.Label.boxDensity`: the density `w^r_X(V^{u_V})/𝒩^r_X`.

## Implementation notes

* **The fields.**  As in `Core/BoxWeight.lean`, the density is a function of the whole field, read
  at the field glued from the values `v` on the bonds with an end in `Λ_X` and the outer field `V`.
* **No hypothesis in the definitions.**  `boxGauge` is `1` where `G_r` is not a forest which spans
  the points of the box, and `boxDensity` is `0` where `𝒩^r_X = 0`.  The density is measurable
  under the hypotheses which make the weight measurable (`IsBoxWeightMeasurable`).
* The density is meant for the operation `𝐑` on the components of the first class
  (`def:r-operation`(iv)); the present `CoreTerm.rOperationCoreTerm` does not read it.

## References

* Core, `lem:box-slice`, `def:box-weight`, `def:box-background`(ii) and the remark after it,
  `lem:r-term`, `eq:box-density`.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The gauge tree of the box as a forest -/

/-- **The gauge tree `G_r` of the box of a small and old component as a forest** which spans the
points of `T^{(n)}` in `Λ_X` and is rooted outside them (Core, `def:box-background`(ii) and the
remark after it). -/
def IsSmallOld.boxGaugeForest {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (R : SignedPerm (Fin 4)) :
    RootedForest (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
      (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) :=
  (hX.isFreeDataRegion.nonempty_gaugeTreeForest _).some

/-! ### The transformation `u_V` -/

section Gauge

variable (ℓ) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (R : SignedPerm (Fin 4))

/-- **The transformation `u_V` of the box** (Core, `lem:box-slice`): the gauge transformation of the
points of `T^{(n)}` in `Λ_X` with `V^{u_V} = 1` on `G_r`, if `G_r` is a forest which spans these
points and is rooted outside them, and `1` otherwise (`forestGauge`). -/
def boxGauge (V : GField G (C.cellNum n)) : GaugeTransform G.carrier (C.cellNum n) :=
  forestGauge (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
    (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) V

variable {ℓ P X R}

/-- `u_V` is a gauge transformation of the points of `T^{(n)}` in `Λ_X`. -/
theorem boxGauge_mem_trivialOff (V : GField G (C.cellNum n)) :
    ℓ.boxGauge P X R V ∈
      GaugeTransform.trivialOff (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))) :=
  forestGauge_mem_trivialOff V

/-- `u_V` is a Borel function of the field. -/
theorem measurable_boxGauge :
    Measurable (ℓ.boxGauge P X R : GField G (C.cellNum n) → _) :=
  measurable_forestGauge

variable (F : RootedForest (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
  (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))))

/-- **`u_V` is the transformation of the forest `G_r`** (`RootedForest.transform`). -/
theorem boxGauge_eq_transform (V : GField G (C.cellNum n)) :
    ℓ.boxGauge P X R V = F.transform V :=
  forestGauge_eq F V

include F in
/-- `V^{u_V} = 1` on `G_r`. -/
theorem boxGauge_smul_apply_eq_one (V : GField G (C.cellNum n)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.boxGaugeTreeAt P X R) : (ℓ.boxGauge P X R V • V) b.1 b.2 = 1 :=
  forestGauge_smul_apply_eq_one F V hb

end Gauge

/-! ### The Haar measures of the slice and of the box -/

section Measures

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}
  (F : RootedForest (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
    (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))))

include F in
/-- **The slice of the box and the Haar measure** (Core, `lem:box-slice`, the first assertion):
`(v, u) ↦ v^u` carries the product of the Haar measure `boxHaar` of the fields equal to `1` on `G_r`
and of the Haar measure `boxGaugeHaar` of the gauge transformations of the points of `Λ_X` to the
Haar measure of the fields on the bonds with an end in `Λ_X`, if `G_r` is a forest which spans these
points and is rooted outside them. -/
theorem smulAverage_boxHaar :
    (ℓ.boxHaar P X G R).smulAverage (ℓ.boxGaugeHaar P X G) =
      Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G :=
  F.smulAverage_piDiracOn_haarOn containsBondsAt_treatedBoxBonds

variable (ℓ P X 𝔫 R s) in
/-- **The density `w^r_X(V^{u_V})/𝒩^r_X` of `ν̄^r_X`** (Core, `lem:box-slice`) with respect to the
Haar measure of the field on the bonds with an end in `Λ_X`
(`boxMeasureGaugeAt_eq_withDensity`).  It is `0` where `𝒩^r_X = 0`. -/
def boxDensity (V : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxWeight P X 𝔫 R s (ℓ.boxGauge P X R V • V) / (ℓ.boxNormaliser P X 𝔫 R s V).toReal

theorem boxDensity_nonneg [NeZero N] (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxDensity P X 𝔫 R s V :=
  div_nonneg (boxWeight_mem_Icc _).1 ENNReal.toReal_nonneg

/-- The density is `0` where `𝒩^r_X = 0`. -/
theorem boxDensity_of_boxNormaliser_eq_zero {V : GField G (C.cellNum n)}
    (h : ℓ.boxNormaliser P X 𝔫 R s V = 0) : ℓ.boxDensity P X 𝔫 R s V = 0 := by
  simp [boxDensity, h]

/-- **`𝒩^r_X` is invariant under the gauge transformations of the points in `Λ_X`**: it reads the
field on the other bonds only. -/
theorem boxNormaliser_smul {u : GaugeTransform G.carrier (C.cellNum n)}
    (hu : u ∈ GaugeTransform.trivialOff (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))))
    (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s (u • V) = ℓ.boxNormaliser P X 𝔫 R s V :=
  GField.apply_smul_eq_of_glue containsBondsAt_treatedBoxBonds boxNormaliser_glue hu V

include F in
/-- **The density is invariant under the gauge transformations of the points in `Λ_X`.** -/
theorem boxDensity_smul {u : GaugeTransform G.carrier (C.cellNum n)}
    (hu : u ∈ GaugeTransform.trivialOff (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))))
    (V : GField G (C.cellNum n)) :
    ℓ.boxDensity P X 𝔫 R s (u • V) = ℓ.boxDensity P X 𝔫 R s V := by
  rw [boxDensity, boxDensity, boxNormaliser_smul hu, boxGauge_eq_transform F,
    boxGauge_eq_transform F, F.transform_smul_smul hu]

include F in
/-- **On the slice the density is the density `w^r_X/𝒩^r_X` of `ν^r_X`** (Core,
`def:box-weight`(ii)). -/
theorem boxDensity_of_eq_one {V : GField G (C.cellNum n)}
    (hV : ∀ b ∈ ℓ.boxGaugeTreeAt P X R, V b.1 b.2 = 1) :
    ℓ.boxDensity P X 𝔫 R s V =
      ℓ.boxWeight P X 𝔫 R s V / (ℓ.boxNormaliser P X 𝔫 R s V).toReal := by
  rw [boxDensity, boxGauge_eq_transform F, F.transform_eq_one hV, one_smul]

/-- **The density is a Borel function of the field**, under `IsBoxWeightMeasurable`. -/
theorem measurable_boxDensity [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxDensity P X 𝔫 R s) :=
  ((measurable_boxWeight H).comp (measurable_boxGauge.smul measurable_id)).div
    (measurable_boxNormaliser H).ennreal_toReal

include F in
/-- **The average of `w^r_X · boxHaar`** over the gauge transformations of the points in `Λ_X` has
the density `V' ↦ w^r_X(V'^{u_{V'}})` with respect to the Haar measure of the field on the bonds
with an end in `Λ_X` (Core, `lem:box-slice`, before the normalisation). -/
theorem smulAverage_boxWeightedHaar [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    (ℓ.boxWeightedHaar P X 𝔫 R s V).smulAverage (ℓ.boxGaugeHaar P X G) =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity fun v ↦
        ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s
          (ℓ.boxGauge P X R (GField.glue _ v V) • GField.glue _ v V)) := by
  have hw : Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
      ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V)) :=
    ENNReal.measurable_ofReal.comp ((measurable_boxWeight H).comp (GField.measurable_glue_left V))
  have h := F.smulAverage_withDensity_piDiracOn_haarOn containsBondsAt_treatedBoxBonds V hw
  simp_rw [GField.glue_smul (F.transform_mem_trivialOff _) containsBondsAt_treatedBoxBonds,
    ← boxGauge_eq_transform F] at h
  exact h

include F in
/-- **The density of `ν̄^r_X`** (Core, `lem:box-slice`, the second assertion): at every outer field
`V`, `ν̄^r_X` has the density `v ↦ w^r_X(V'^{u_{V'}})/𝒩^r_X`, `V'` the field glued from `v` and `V`,
with respect to the Haar measure of the field on the bonds with an end in `Λ_X`, if `G_r` is a
forest which spans the points of `T^{(n)}` in `Λ_X` and is rooted outside them.  Where `𝒩^r_X = 0`
both sides are `0`. -/
theorem boxMeasureGaugeAt_eq_withDensity [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) := by
  by_cases hN : ℓ.boxNormaliser P X 𝔫 R s V = 0
  · have h0 : ℓ.boxWeightedHaar P X 𝔫 R s V = 0 := Measure.measure_univ_eq_zero.1 hN
    have hd (v : ℓ.treatedBoxBonds P X → G.carrier) :
        ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V) = 0 :=
      boxDensity_of_boxNormaliser_eq_zero (by rw [boxNormaliser_glue, hN])
    simp [boxMeasureGaugeAt, boxMeasureAt, h0, hd, Measure.smulAverage]
  · have hN' := boxNormaliser_ne_top (ℓ := ℓ) (P := P) (X := X) (𝔫 := 𝔫) (R := R) (s := s) V
    rw [boxMeasureGaugeAt, boxMeasureAt, Measure.smulAverage_smul_left,
      smulAverage_boxWeightedHaar F H, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hN)]
    congr 1
    funext v
    rw [boxDensity, boxNormaliser_glue, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hN hN'),
      ENNReal.ofReal_toReal hN', Pi.smul_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]

include F in
/-- **The density has the integral `1`** where `𝒩^r_X ≠ 0`, `ν̄^r_X` being a probability measure
(Core, `lem:r-normalisation`(i)). -/
theorem lintegral_boxDensity_glue [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {V : GField G (C.cellNum n)} (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ∫⁻ v, ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue (ℓ.treatedBoxBonds P X) v V))
      ∂Measure.pi (fun _ ↦ haar G) = 1 := by
  have := isProbabilityMeasure_boxMeasureGaugeAt hN
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← boxMeasureGaugeAt_eq_withDensity F H V, measure_univ]

end Measures

/-! ### The box of a small and old component -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (R : SignedPerm (Fin 4))
include hX

/-- **The bijection of `lem:box-slice`** (Core): for a small and old `X`, `(v, u) ↦ v^u` maps the
pairs of a field `v` on the bonds with an end in `Λ_X` which equals `1` on `G_r` and of a gauge
transformation `u` of the points of `T^{(n)}` in `Λ_X` bijectively onto the fields on these
bonds. -/
theorem bijOn_smul_box :
    Set.BijOn
      (fun p : (ℓ.treatedBoxBonds P X → G.carrier) × GaugeTransform G.carrier (C.cellNum n) ↦
        p.2 • p.1)
      ({v | ∀ b : ℓ.treatedBoxBonds P X, ↑b ∈ ℓ.boxGaugeTreeAt P X R → v b = 1} ×ˢ
        ↑(GaugeTransform.trivialOff (K := G.carrier)
          (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))))
      Set.univ :=
  (hX.boxGaugeForest R).bijOn_smul containsBondsAt_treatedBoxBonds

variable [CompactSpace G.carrier]

/-- **`lem:box-slice`, the first assertion** (Core), for a small and old `X`: `(v, u) ↦ v^u` carries
the product of the Haar measures of the slice and of the gauge transformations of the points of
`T^{(n)}` in `Λ_X` to the Haar measure of the field on the bonds with an end in `Λ_X`. -/
theorem smulAverage_boxHaar :
    (ℓ.boxHaar P X G R).smulAverage (ℓ.boxGaugeHaar P X G) =
      Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G :=
  Label.smulAverage_boxHaar (hX.boxGaugeForest R)

variable {𝔫 : StageNumbers C G} {R} {s : ℝ} [NeZero N]

/-- **`lem:box-slice`, the second assertion** (Core), for a small and old `X`: at every outer field
`V`, `ν̄^r_X` has the density `V' ↦ w^r_X(V'^{u_{V'}})/𝒩^r_X` with respect to the Haar measure of
the field on the bonds with an end in `Λ_X`. -/
theorem boxMeasureGaugeAt_eq_withDensity (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) :=
  Label.boxMeasureGaugeAt_eq_withDensity (hX.boxGaugeForest R) H V

end IsSmallOld

end Label

end WilsonLoop

end CoreLean

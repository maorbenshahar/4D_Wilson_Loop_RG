import CoreLean.RetainedDivergenceFixedFieldNorm
import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# The background field at a regular base — `thm:background-field`(i)–(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`, `eq:moved-minimiser`)
moves the minimiser `U₀` of regular data `V₀` to the minimiser of the moved data
`V_B = e^{iB}V₀`: with the constraint field `𝔟_B = 𝖻(V_B, V₀)` (part (i)), the fluctuation
`𝓗(𝔟_B)` (part (ii)) is holomorphic in `B`, vanishes at `B = 0`, is in the Landau gauge of `U₀`
and bounded by `B₆‖B‖_∞`; and (part (iii)) `U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}`, with a complex gauge
transformation `w_B` holomorphic in `B` and `w_0 = id`, is in the axial gauge of `U₀`, has the data
`V_B`, and for real `B` it is the configuration of `thm:minimiser` for `V_B` in the axial gauge.

Upstream proves the theorem on its sequences `SeqDom`
(`RetainedVariational.retained_background_field`, with the conclusion
`RetainedBackgroundFieldAt`).  This file reads it at every base, in a form which does not mention
its construction, and makes the field a definite object.

## Main definitions

* `CoreLean.RetainedVariational.LandauCriticalField S hG V₀ U₀ B A`: the form `A` takes its values
  in `𝔤`, is in the Landau gauge of `U₀`, `e^{ia₀A}U₀` is critical, and the relative average of `A`
  at `U₀` is the constraint `𝔟_B` of the moved data `e^{iB}V₀`: the defining properties of
  `𝓗(𝔟_B)` at real `B`.
* `CoreLean.RetainedVariational.IsBackgroundBase S hG a^v_0 B₃ ε V₀ U₀`: the base of the theorem,
  data `V₀` regular with `ε` and a minimal configuration `U₀` for them with the properties of
  `thm:minimiser`(i).
* `CoreLean.RetainedVariational.IsBackgroundField S hG a^v_0 V₀ U₀ r ε' B₆ φ w`: the pair `(φ, w)`
  has the properties (ii), (iii) of `thm:background-field` on the polydisc `‖B‖_∞ ≤ r`.
* `CoreLean.RetainedVariational.IsLandauFamily S hG V₀ U₀ φ`, `backgroundField S hG V₀ U₀`:
  a germ at `0` of Landau critical fields of the moved data, and one such germ, chosen: the
  fluctuation `B ↦ 𝓗(𝔟_B)`; `backgroundConfig S hG V₀ U₀ B = e^{ia₀𝓗(𝔟_B)}U₀`.

## Main statements

* `CoreLean.RetainedVariational.landauCriticalField_retainedBackgroundSolution`,
  `eq_retainedBackgroundSolution_of_landauCriticalField`: upstream's background solution is a
  Landau critical field of the moved data, and the only one in a ball (Core `thm:critical`(i),
  (ii)).
* `CoreLean.RetainedVariational.exists_backgroundField`: **the background field at a regular
  base**, Core `thm:background-field`(i)–(iii), with the uniqueness of the Landau critical field.
* `CoreLean.RetainedVariational.exists_backgroundField_spec`: the chosen field `backgroundField` is
  a Landau family, every Landau family agrees with it on the real rows near `0`, it is
  bounded by `B₆‖B‖`, it reads `B` through `𝔟_B` only, and `e^{ia₀𝓗(𝔟_B)}U₀` is a `G`-valued gauge
  transform of the minimiser of the moved data in the axial gauge of `U₀`.

## Implementation notes

* **The base.**  The Core takes `U₀` "a minimal configuration for `V₀` as in `thm:minimiser`", and
  its proof uses that `U₀` is critical and lies in `𝔘(B₃ε₁)` (`thm:minimiser`(i)).
  `IsBackgroundBase` asks these properties of `U₀`, with the numbers `a^v_0`, `B₃` of the theorem.
* **The constants.**  The numbers depend on `L` and `G` only, as in the Core.  The threshold `a^v_1`
  is upstream's, made smaller (as the Core allows, "with smaller numbers `a^v_1`") so that the
  clauses of upstream's critical configurations and its data chart apply on the polydisc.
* **The sequences.**  Upstream's theorem asks `10 M < L^{m_𝕋}`, which the Core's `def:sequence`
  does not state; it is applied to the sequence reblocked with a fixed block size, as in
  `exists_trivialBackgroundField`.  The objects of a reblocked sequence are those of the sequence.
* **The choice.**  `backgroundField` is chosen among the germs of Landau critical fields at `0`
  (`IsLandauFamily`); the uniqueness of the Landau critical field in a ball makes any two agree
  on the real rows near `0`.  The quantitative statements on the polydisc `‖B‖_∞ ≤ C_dε₁` are those
  of `exists_backgroundField`, for the field it gives.
* **Not re-exported.**  Upstream's conclusion also has `𝓗 = 𝓗₁` (an identity between its internal
  solutions), the derivative bounds of (iv) (`RetainedBackgroundDerivativeBounds`), and the
  admissibility of `w_B` (`RetainedGauge.Admissible`); they are not part of `IsBackgroundField`.
  Upstream's admissibility reads the determining blocks, hence the block size `L^{m₁}` of its
  construction, and does not carry over to the sequence with its own block size; the uniqueness of
  the axial representative, which is what admissibility serves, is part of `IsBackgroundField`.

## References

* Core, `thm:background-field`(i)–(iii), `eq:moved-minimiser`, `eq:background-bounds`,
  `thm:critical`(i), (ii), `thm:minimiser`(i), (ii), `def:axial-gauge`, `lem:axial-representative`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex RetainedGauge WalkLocal PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The field norm of the Landau theorems -/

/-- The field norm of upstream's Landau theorems vanishes at `0`. -/
@[simp]
theorem landauFieldNorm_zero {S : SeqDom} (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) : landauFieldNorm V w 0 = 0 := by
  refine le_antisymm ?_ (landauFieldNorm_nonneg V w hw 0)
  simpa using landauFieldNorm_smul_le V w 0 0

/-- **The sublevel sets of the unweighted field norm are neighbourhoods of `0`**: the norm is
continuous (`landauFieldNorm_one_continuous`) and vanishes at `0`. -/
theorem setOf_landauFieldNorm_lt_mem_nhds {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    {a : ℝ} (ha : 0 < a) :
    {A : Form1 N (SequenceAverages.N0 S) | landauFieldNorm V (fun _ ↦ 1) A < a} ∈ 𝓝 0 :=
  (landauFieldNorm_one_continuous V).continuousAt.preimage_mem_nhds
    (by rw [landauFieldNorm_zero V _ fun _ ↦ zero_le_one]; exact Iio_mem_nhds ha)

/-! ### Landau critical fields -/

/-- **A Landau critical field of the moved data `e^{iB}V₀` at the base `U₀`** (Core,
`thm:background-field`(ii) with `thm:critical`(i): the defining properties of the fluctuation
`𝓗(𝔟_B)` at real `B`): the form `A` takes its values in `𝔤`, it is in the Landau gauge of `U₀`
(`InLandauGauge`, `R D^* A = 0`), the configuration `e^{ia₀A}U₀` is critical, and the relative
average `X(A) = QA + 𝖢(A)` of `A` at `U₀` (`relativeAverage`) is the constraint `𝔟_B` of the moved
data (`retainedBackgroundConstraint`). -/
structure LandauCriticalField (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (B : LBond S → Mat)
    (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- `A` takes its values in `𝔤`. -/
  mem_lie : ∀ μ x, A μ x ∈ G.lie
  /-- `A` is in the Landau gauge of `U₀`. -/
  inLandauGauge : InLandauGauge S hG Set.univ U₀ A
  /-- `e^{ia₀A}U₀` is critical. -/
  criticalField : CriticalField S hG (AverageHolo.moveC U₀ (aC S • A))
  /-- The relative average of `A` is the constraint `𝔟_B`. -/
  relativeAverage_eq : relativeAverage S U₀ A = retainedBackgroundConstraint V₀ B

/-- **A Landau critical field depends on the moved data through their constraint only.** -/
theorem LandauCriticalField.of_constraint_eq {S : SeqDom} {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B B' : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} (h : LandauCriticalField S hG V₀ U₀ B A)
    (hB : retainedBackgroundConstraint V₀ B = retainedBackgroundConstraint V₀ B') :
    LandauCriticalField S hG V₀ U₀ B' A :=
  ⟨h.mem_lie, h.inLandauGauge, h.criticalField, h.relativeAverage_eq.trans hB⟩

/-- **The Landau critical fields of a reblocked sequence are those of the sequence**: the Landau
gauge, the criticality, the relative average and the constraint read the block size and the
separation of the sequence not at all. -/
theorem landauCriticalField_retainedBaseReblock_iff {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} :
    LandauCriticalField (retainedBaseReblock S m hm hC) hG V₀ U₀ B A ↔
      LandauCriticalField S hG V₀ U₀ B A :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

omit [NeZero N] in
/-- **The layer norm of the constraint `𝔟_B` is at most `C‖B‖`** (Core `thm:background-field`(i),
the bound of the constraint of the moved data `e^{iB}V₀`): the unweighted layer norm
`retainedLinearisingLayerNorm` of the principal constraint, which the radius of
`RetainedCriticalConfigurationsConclusion` bounds, from the constraint chart
`RetainedBackgroundConstraintAt`.  It parallels upstream's `retained_background_nearby_layer_norm`,
which bounds the layer norm of the layer data instead. -/
theorem retainedLinearisingLayerNorm_retainedBackgroundConstraint_le {S : SeqDom}
    {V₀ : LBond S → GLN} {r Ccf : ℝ} (hCcf : 0 ≤ Ccf)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf) {Y : LBond S → Mat} (hY : ‖Y‖ ≤ r) :
    retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
        (fun c ↦ retainedBackgroundConstraint V₀ Y c.val) ≤ Ccf * ‖Y‖ := by
  refine Real.sSup_le ?_ (mul_nonneg hCcf (norm_nonneg Y))
  rintro z ⟨c, rfl⟩
  simpa [retainedAverageLayerWeight] using (hChart.2.1 Y hY).2.2 c.val

/-- **Upstream's background solution is a Landau critical field of the moved data** (Core,
`thm:background-field`(ii) from `thm:critical`(i)): if the constraint `𝔟_B` of the moved data
`e^{iB}V₀` lies in `𝔤` and its layer norm is at most the radius `a₅` of the critical
configurations at `U₀`, the first clause of `RetainedCriticalConfigurationsConclusion` at `𝔟_B` says
that `𝓗(𝔟_B)` takes its values in `𝔤`, is in the Landau gauge of `U₀`, is critical, and has the
relative average `𝔟_B`. -/
theorem landauCriticalField_retainedBackgroundSolution {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {B : LBond T → Mat} (hb : ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hnb : retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
      (fun c ↦ retainedBackgroundConstraint V₀ B c.val) ≤ a₅) :
    LandauCriticalField T hG V₀ U₀ B (retainedBackgroundSolution d V₀ B) := by
  obtain ⟨-, hLie, hR, hX, hcrit, -⟩ := hd.1 _ (fun c ↦ hb c.val) hnb
  exact ⟨hLie, hR, hcrit, funext fun c ↦ congrFun hX ⟨c, Set.mem_univ _, Set.mem_univ _⟩⟩

/-- **The Landau critical field of the moved data is unique in a ball** (Core, `thm:critical`(ii)):
a Landau critical field of the moved data `e^{iB}V₀` at `U₀` whose field norm is at most the radius
`a₅` of the critical configurations is upstream's background solution `𝓗(𝔟_B)`, by the second
clause of `RetainedCriticalConfigurationsConclusion`. -/
theorem eq_retainedBackgroundSolution_of_landauCriticalField {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {B : LBond T → Mat} {A : Form1 N (SequenceAverages.N0 T)}
    (hA : LandauCriticalField T hG V₀ U₀ B A) (hAn : landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅) :
    A = retainedBackgroundSolution d V₀ B := by
  have h := hd.2.1 A hA.mem_lie hA.inLandauGauge hAn hA.criticalField
  rwa [show retainedLinearisingConstraint Set.univ U₀ A =
    fun c ↦ retainedBackgroundConstraint V₀ B c.val from
      funext fun c ↦ congrFun hA.relativeAverage_eq c.val] at h

/-! ### The base and the field -/

/-- **The base of the background field** (Core, `thm:background-field`, the hypotheses on `V₀` and
`U₀`): the data `V₀` take their values in `G` and are regular with the constant `ε ≥ 0`, and `U₀`
is a minimal configuration for them in the class `𝔘(a^v_0)` (`MinimalField`) which, as
`thm:minimiser`(i) gives, is critical and lies in `𝔘(B₃ε)`. -/
structure IsBackgroundBase (S : SeqDom) (hG : G.LieInput) (aV0 B₃ ε : ℝ) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) : Prop where
  /-- The constant of the data is nonnegative. -/
  nonneg : 0 ≤ ε
  /-- The data are regular with the constant `ε`. -/
  regularData : RegularData S V₀ ε
  /-- The data take their values in `G`. -/
  mem_carrier : ∀ c, V₀ c ∈ G.carrier
  /-- `U₀ ∈ 𝔘(B₃ε)` (`thm:minimiser`(i)). -/
  regularField : RegularField S hG U₀ (B₃ * ε)
  /-- `U₀` is minimal for `V₀` in the class `𝔘(a^v_0)`. -/
  minimalField : MinimalField S hG aV0 V₀ U₀
  /-- `U₀` is critical (`thm:minimiser`(i)). -/
  criticalField : CriticalField S hG U₀

omit [NeZero N] in
/-- Regular data are regular with every larger constant. -/
theorem RegularData.mono {S : SeqDom} {V : LBond S → GLN} {ε ε' : ℝ} (h : RegularData S V ε)
    (hε : ε ≤ ε') : RegularData S V ε' :=
  fun j μ ν x hx ↦ (h j μ ν x hx).trans hε

omit [NeZero N] in
/-- A base with the constant `ε` is a base with every larger constant, for `B₃ ≥ 0`. -/
theorem IsBackgroundBase.mono {S : SeqDom} {hG : G.LieInput} {aV0 B₃ ε ε' : ℝ}
    {V₀ : LBond S → GLN} {U₀ : Config N (SequenceAverages.N0 S)}
    (h : IsBackgroundBase S hG aV0 B₃ ε V₀ U₀) (hB₃ : 0 ≤ B₃) (hε : ε ≤ ε') :
    IsBackgroundBase S hG aV0 B₃ ε' V₀ U₀ :=
  ⟨h.nonneg.trans hε, h.regularData.mono hε, h.mem_carrier,
    retained_regularField_mono hG S U₀ (mul_le_mul_of_nonneg_left hε hB₃) h.regularField,
    h.minimalField, h.criticalField⟩

/-- **The trivial base**: the trivial data and configuration are a base with every constant
(`regularData_one`, `regular_oneC`, `minimalField_one`, `criticalField_one`). -/
theorem isBackgroundBase_one (S : SeqDom) (hG : G.LieInput) {aV0 B₃ ε : ℝ} (haV0 : 0 ≤ aV0)
    (hB₃ : 0 ≤ B₃) (hε : 0 ≤ ε) :
    IsBackgroundBase S hG aV0 B₃ ε 1 RelativeAverage.oneC :=
  ⟨hε, regularData_one S hε, fun _ ↦ G.carrier.one_mem,
    regular_oneC S hG _ (mul_nonneg hB₃ hε), minimalField_one S hG haV0, criticalField_one S hG⟩

/-- **A background field at the base `(V₀, U₀)` on the polydisc `‖B‖_∞ ≤ r`** (Core,
`thm:background-field`(ii), (iii), `eq:background-bounds`, `eq:moved-minimiser`): a family `φ(B)`
of forms (the fluctuation `𝓗(𝔟_B)`) and a family `w(B)` of complex gauge transformations of the
rows `B` on the bonds of the layers, such that, with `U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}`,

* at every `B` with values in `𝔤^c` and `‖B‖ ≤ r`: `φ` and `w` are holomorphic at `B`, `φ(B)` is
  in the Landau gauge of `U₀` and bounded by `B₆‖B‖` in the norms of `eq:background-bounds`,
  `w(B)` takes its values in `G^c`, and `U(B)` is in the axial gauge of `U₀` and has the data
  `e^{iB}V₀`;
* `φ(0) = 0` and `w(0) = id`;
* at every `B` with values in `𝔤` and `‖B‖ ≤ r`: `φ(B)` is a Landau critical field of the moved
  data, `w(B)` takes its values in `G`, the moved data are regular with the constant `ε'` (in the
  Core `C'_dε₁`), and `U(B)` is a minimal configuration for them in the class `𝔘(a^v_0)`, a regular
  critical configuration of them in the axial gauge of `U₀`, and the only one.

The admissibility of `w_B` in (iii) is not recorded (see the implementation notes of the
module). -/
structure IsBackgroundField (S : SeqDom) (hG : G.LieInput) (aV0 : ℝ) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (r ε' B₆ : ℝ)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
    (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN) : Prop where
  /-- `𝓗(𝔟_B)` is holomorphic on the polydisc (ii). -/
  analyticAt : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → AnalyticAt ℂ φ B
  /-- `𝓗(𝔟_0) = 0` (ii). -/
  map_zero : φ 0 = 0
  /-- `RD^*𝓗(𝔟_B) = 0` (ii, `eq:background-bounds`). -/
  inLandauGauge : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    InLandauGauge S hG Set.univ U₀ (φ B)
  /-- The bound of `eq:background-bounds`. -/
  norm_le : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    landauFieldNorm U₀ (fun _ ↦ 1) (φ B) +
        landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) U₀ (D1 (aC S) U₀ (φ B))) +
        landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) U₀ (φ B i)) ≤ B₆ * ‖B‖
  /-- `w_B` is holomorphic on the polydisc (iii). -/
  analyticAt_gauge : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    ∀ x, AnalyticAt ℂ (fun D ↦ (w D x : Mat)) B
  /-- `w_0 = id` (iii). -/
  gauge_zero : w 0 = 1
  /-- `w_B` is a complex gauge transformation (iii). -/
  gauge_mem_complexified : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    ∀ x, w B x ∈ G.complexified
  /-- `U(B)` is in the axial gauge of `U₀` (iii). -/
  inAxialGauge : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))
  /-- `M^j(U(B))(c) = V_B(c)` on the bonds of the layers (iii). -/
  layerData_eq : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    layerData S ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)) =
      retainedBackgroundMovedData V₀ B
  /-- At real `B`, `𝓗(𝔟_B)` is a Landau critical field of the moved data (ii). -/
  landauCriticalField : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    LandauCriticalField S hG V₀ U₀ B (φ B)
  /-- At real `B`, `w_B` takes its values in `G` (iii). -/
  gauge_mem_carrier : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    ∀ x, w B x ∈ G.carrier
  /-- At real `B`, the moved data are regular with the constant `ε'` (iii). -/
  regularData : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    RegularData S (retainedBackgroundMovedData V₀ B) ε'
  /-- At real `B`, `U(B)` is a minimal configuration for the moved data (iii). -/
  minimalField : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    MinimalField S hG aV0 (retainedBackgroundMovedData V₀ B)
      ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))
  /-- At real `B`, `U(B)` is a regular critical configuration of the moved data in the axial
  gauge of `U₀` (iii). -/
  axialCriticalField : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀
      ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))
  /-- At real `B`, `U(B)` is the only regular critical configuration of the moved data in the
  axial gauge of `U₀` (iii, with `thm:minimiser`(ii) and `lem:axial-representative`). -/
  eq_of_axialCriticalField : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ r →
    ∀ W, AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀ W →
      W = (AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)

omit [NeZero N] in
/-- **The constraint chart of a reblocked sequence is that of the sequence**: the constraint, its
domain and its locality read the block size and the separation of the sequence not at all. -/
theorem RetainedBackgroundConstraintAt.of_retainedBaseReblock {S : SeqDom} {m : ℕ}
    {hm : m ≤ S.mM} {hC : RetainedBaseCells S m} {V₀ : LBond S → GLN} {r Ccf : ℝ}
    (h : RetainedBackgroundConstraintAt (S := retainedBaseReblock S m hm hC) V₀ r Ccf) :
    RetainedBackgroundConstraintAt V₀ r Ccf :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- **A background field of a reblocked sequence is one of the sequence**: the Landau gauge, the
norms, the averages, the axial gauge, the admissibility and the variational problem read the block
size and the separation of the sequence not at all, and the Landau critical fields are those of the
sequence (`landauCriticalField_retainedBaseReblock_iff`). -/
theorem IsBackgroundField.of_retainedBaseReblock {S : SeqDom} {m : ℕ} {hm : m ≤ S.mM}
    {hC : RetainedBaseCells S m} {hG : G.LieInput} {aV0 r ε' B₆ : ℝ} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    {w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN}
    (h : IsBackgroundField (retainedBaseReblock S m hm hC) hG aV0 V₀ U₀ r ε' B₆ φ w) :
    IsBackgroundField S hG aV0 V₀ U₀ r ε' B₆ φ w where
  analyticAt := h.analyticAt
  map_zero := h.map_zero
  inLandauGauge := h.inLandauGauge
  norm_le := h.norm_le
  analyticAt_gauge := h.analyticAt_gauge
  gauge_zero := h.gauge_zero
  gauge_mem_complexified := h.gauge_mem_complexified
  inAxialGauge := h.inAxialGauge
  layerData_eq := h.layerData_eq
  landauCriticalField B hB hBr :=
    (landauCriticalField_retainedBaseReblock_iff hm hC).1 (h.landauCriticalField B hB hBr)
  gauge_mem_carrier := h.gauge_mem_carrier
  regularData := h.regularData
  minimalField := h.minimalField
  axialCriticalField B hB hBr :=
    ⟨(h.axialCriticalField B hB hBr).1, (h.axialCriticalField B hB hBr).2,
      (h.axialCriticalField B hB hBr).3, (h.axialCriticalField B hB hBr).4⟩
  eq_of_axialCriticalField B hB hBr W hW :=
    h.eq_of_axialCriticalField B hB hBr W ⟨hW.1, hW.2, hW.3, hW.4⟩

/-- **Upstream's conclusion gives a background field** (Core `thm:background-field`(ii), (iii)): if
upstream's background-field conclusion `RetainedBackgroundFieldAt` holds at `(V₀, U₀)` with the
radius `C_dε ≥ 0`, the critical configurations at `U₀` have the radius `a₅ ≥ C_cfC_dε`, and the
constraints `𝔟_B` of the real rows `B` of the polydisc lie in `𝔤`, then upstream's background
solution and its principal admissible transformation are a background field on the polydisc
(`IsBackgroundField`).  The Landau critical fields are
`landauCriticalField_retainedBackgroundSolution`; the rest is upstream's conclusion. -/
theorem isBackgroundField_retainedBackgroundSolution {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ}
    (h : RetainedBackgroundFieldAt d V₀ ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb) (hr : 0 ≤ C_d * ε)
    (hCcf : 0 ≤ Ccf) (ha₅ : Ccf * (C_d * ε) ≤ a₅)
    (hb : ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ C_d * ε →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie) :
    IsBackgroundField T hG aV0 V₀ U₀ (C_d * ε) (C_d' * ε) B₆ (retainedBackgroundSolution d V₀)
      (fun D ↦ principalAdmissibleTransformation T .mean U₀
        (AverageHolo.moveC U₀ (aC T • retainedBackgroundSolution d V₀ D))) := by
  obtain ⟨hChart, hφ0, hAt⟩ := h
  refine ⟨fun B hB hBr ↦ (hAt B hB hBr).1, hφ0, fun B hB hBr ↦ (hAt B hB hBr).2.2.1,
    fun B hB hBr ↦ (hAt B hB hBr).2.2.2.1, fun B hB hBr ↦ (hAt B hB hBr).2.2.2.2.1,
    (hAt 0 (fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
      (by rw [norm_zero]; exact hr)).2.2.2.2.2.1 rfl,
    fun B hB hBr ↦ (hAt B hB hBr).2.2.2.2.2.2.1, fun B hB hBr ↦ (hAt B hB hBr).2.2.2.2.2.2.2.1,
    fun B hB hBr ↦ (hAt B hB hBr).2.2.2.2.2.2.2.2.1, fun B hB hBr ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact landauCriticalField_retainedBackgroundSolution hd (hb B hB hBr)
      ((retainedLinearisingLayerNorm_retainedBackgroundConstraint_le hCcf hChart hBr).trans
        ((mul_le_mul_of_nonneg_left hBr hCcf).trans ha₅))
  all_goals
    intro B hB hBr
    obtain ⟨-, -, -, -, -, -, -, hax, -, hreal, -⟩ :=
      hAt B (fun c ↦ GaugeGroup.lie_subset_lieC (hB c)) hBr
    obtain ⟨hw, -, hreg, hmin, hcrit, huniq⟩ := hreal hB
  · exact hw
  · exact hreg
  · exact hmin
  · exact ⟨hmin.1, hmin.2.1, hcrit, hax⟩
  · exact fun W hW ↦ huniq W hW.mem_dataFibre hW.regularField hW.criticalField hW.inAxialGauge

/-- **The background field at a regular base** (Core, `thm:background-field`(i)–(iii), with
`thm:critical`(ii) for the uniqueness of the fluctuation): for a closed connected group and every
`L` there are numbers `M_c`, `a^v_0 > 0`, `a^v_1 > 0`, `B₃ ≥ 1`, `C_d ≥ 1`, `C'_d ≥ 1 + 4C_d`,
`C_cf > 0` and `B₆ ≥ 0` such that on every sequence with `L`, block size `M = L^{m_M} ≥ M_c` and
`R ≥ 27`, at every base `(V₀, U₀)` with data regular with a constant `ε` with `C'_dε ≤ a^v_1`
(`IsBackgroundBase`),

* (i) the constraint `𝔟_B` of the moved data is defined and holomorphic on `‖B‖ ≤ C_dε`, vanishes
  at `B = 0`, satisfies `a_j‖𝔟_B(c)‖ ≤ C_cf‖B‖`, and is local
  (`RetainedBackgroundConstraintAt`);
* (ii), (iii) there is a background field `(φ, w)` on the polydisc `‖B‖ ≤ C_dε`, with the moved
  data regular with the constant `C'_dε` at real `B` (`IsBackgroundField`);
* in a neighbourhood of `0`, `φ(B)` is the only Landau critical field of the moved data, for every
  real `B` with `‖B‖ ≤ C_dε`.

This is upstream's `retained_background_field` on the sequence reblocked with a fixed block size,
with `φ = 𝓗(𝔟_B)` upstream's `retainedBackgroundSolution` and `w` its principal admissible
transformation.  The threshold `a^v_1` is upstream's, made smaller so that at real `B` the
constraint `𝔟_B` lies in `𝔤` (`retained_nearby_critical_data_chart`) and in the ball of the
critical configurations, which gives `LandauCriticalField`
(`landauCriticalField_retainedBackgroundSolution`).
The neighbourhood of the uniqueness is a ball of the field norm of the reblocked sequence. -/
theorem exists_backgroundField (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 aV1 B₃ C_d C_d' Ccf B₆ : ℝ), 0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 1 ≤ C_d ∧
      1 + 4 * C_d ≤ C_d' ∧ 0 < Ccf ∧ 0 ≤ B₆ ∧
      ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      ∀ ⦃V₀ : LBond S → GLN⦄ ⦃U₀ : Config N (SequenceAverages.N0 S)⦄ ⦃ε : ℝ⦄,
        C_d' * ε ≤ aV1 → IsBackgroundBase S hG aV0 B₃ ε V₀ U₀ →
        RetainedBackgroundConstraintAt V₀ (C_d * ε) Ccf ∧
        ∃ (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
          (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN),
          IsBackgroundField S hG aV0 V₀ U₀ (C_d * ε) (C_d' * ε) B₆ φ w ∧
          ∃ 𝒰 ∈ 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), ∀ B : LBond S → Mat,
            (∀ c, B c ∈ G.lie) → ‖B‖ ≤ C_d * ε → ∀ A ∈ 𝒰,
              LandauCriticalField S hG V₀ U₀ B A → A = φ B := by
  -- the constants of upstream's theorem depend on `L` only, through a sequence with `L`
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨0, 1, 1, 1, 1, 5, 1, 0, one_pos, one_pos, le_rfl, le_rfl, by norm_num, one_pos, le_rfl,
      fun S hL ↦ absurd ⟨S, hL⟩ hT⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨m₁, R₂, aV0, -, B₃, Cpf, a₄, B_H, C₆, a₅, B₅, haV0, -, hB₃, ha₅, C_d, C_d', Ccf, B₆,
      B₆', aV1', δ₂, hCd, hCd', hCcf, hB₆, -, haV1', -, -, -, hR₂, hthm⟩ :=
    retained_background_field T hG hGc hconn (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num)
      one_pos
  have hL3 := T.three_le_L
  obtain ⟨cRef, rData, hcRef, hrData, hData⟩ :=
    retained_nearby_critical_data_chart hG hGc (SequenceAverages.hS T) (by
      change 1 ≤ (T.L - 1) / 2; omega)
  have hCd0 : 0 < C_d := by linarith
  have hCd'0 : 0 < C_d' := by linarith
  -- the threshold: upstream's, with the conditions of the critical configurations and the chart
  set t := min (aV1' / C_d') (min (a₅ / (Ccf * C_d)) (min (rData / (Ccf * C_d)) (cRef / B₃)))
  have ht : 0 < t := lt_min (div_pos haV1' hCd'0) (lt_min (div_pos ha₅ (by positivity))
    (lt_min (div_pos hrData (by positivity)) (div_pos hcRef (by linarith))))
  -- a fixed block size `L^{m''}` above upstream's threshold `L R₂ L^{m₁}`
  have hL1 : 1 < T.L := by omega
  set m'' := m₁ + 1 + R₂
  have hthr : T.L * R₂ * T.L ^ m₁ ≤ T.L ^ m'' := by
    have h := (Nat.lt_pow_self hL1 : R₂ < T.L ^ R₂).le
    calc T.L * R₂ * T.L ^ m₁ = T.L ^ (m₁ + 1) * R₂ := by ring
      _ ≤ T.L ^ (m₁ + 1) * T.L ^ R₂ := Nat.mul_le_mul_left _ h
      _ = T.L ^ m'' := by rw [← pow_add]
  refine ⟨T.L ^ (m'' + 3), aV0, C_d' * t, B₃, C_d, C_d', Ccf, B₆, haV0, mul_pos hCd'0 ht, hB₃,
    hCd, hCd', hCcf, hB₆, fun S hL hMc hR V₀ U₀ ε hε hbase ↦ ?_⟩
  -- the conditions on `ε`
  have hεt : ε ≤ t := le_of_mul_le_mul_left hε hCd'0
  have hε₀ := hbase.nonneg
  have hεV : C_d' * ε ≤ aV1' := by
    have := (hεt.trans (min_le_left _ _))
    rwa [le_div_iff₀ hCd'0, mul_comm] at this
  have hεcf : ∀ {a : ℝ}, ε ≤ a / (Ccf * C_d) → Ccf * (C_d * ε) ≤ a := fun h ↦ by
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hεa₅ : Ccf * (C_d * ε) ≤ a₅ := hεcf ((hεt.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεr : Ccf * (C_d * ε) ≤ rData :=
    hεcf (((hεt.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεc : B₃ * ε ≤ cRef := by
    have := ((hεt.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at this
  have hm'' : m'' ≤ S.mM := by
    rw [hL] at hMc
    have := (Nat.pow_le_pow_iff_right hL1).1 hMc
    omega
  -- upstream's theorem on the sequence reblocked with the block size `L^{m''}`
  set S'' := WalkLocal.retainedBaseReblock S m'' hm'' (WalkLocal.retained_base_cells hm'')
  have hR'' : 27 ≤ S''.R :=
    hR.trans (Nat.le_mul_of_pos_right _ (pow_pos (by rw [hL]; omega) _))
  have hWalk : 10 * S''.L ^ S''.mM < S''.L ^ S''.mT :=
    S.ten_mul_pow_lt_pow_mT (by rw [hL]; rwa [hL] at hMc)
  have hm₁ : m₁ ≤ m'' := by omega
  obtain ⟨d, hConcl, hAt⟩ := hthm S'' hL hm₁
    (by change S.L * R₂ * S.L ^ m₁ ≤ S.L ^ m''; rwa [hL])
    hR'' hWalk V₀ U₀ ε hε₀ hεV hbase.regularData hbase.mem_carrier hbase.regularField
    hbase.minimalField hbase.criticalField
  have hChart := hAt.1
  set T' := WalkLocal.retainedBaseReblock S'' m₁ hm₁ (WalkLocal.retained_base_cells hm₁)
  -- the constraint `𝔟_B` of real rows lies in `𝔤`, by the data chart on the sequence `S''`
  have hRM'' : 2 * S''.L ≤ S''.R * S''.L ^ S''.mM := by
    have : S.L ≤ S.L ^ m'' := Nat.le_self_pow (by omega) _
    change 2 * S.L ≤ S''.R * S.L ^ m''
    nlinarith
  have hSize := nearby_level_size S'' (by change 2 ≤ m''; omega) hWalk
  have hVU : layerData S'' U₀ = V₀ := hbase.minimalField.1.2
  have hb : ∀ B : LBond S'' → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ C_d * ε →
      ∀ c, retainedBackgroundConstraint (S := S'') V₀ B c ∈ G.lie := by
    intro B hB hBr
    have hV : ∀ c, retainedBackgroundMovedData (S := S'') V₀ B c ∈ G.carrier :=
      fun c ↦ G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hB c)) (hbase.mem_carrier c)
    have hN := (retained_background_nearby_layer_norm (S := S'') V₀ hCcf.le hChart B hBr).trans
      ((mul_le_mul_of_nonneg_left hBr hCcf.le).trans hεr)
    obtain ⟨hEq, -, hLie⟩ := hData S'' (by change (S.L - 1) / 2 = (T.L - 1) / 2; rw [hL]) hSize
      hRM'' U₀ (B₃ * ε) (by positivity) hεc hbase.regularField _ hV
      (by rw [hVU]; exact (hChart.2.1 B hBr).1.1) (by rw [hVU]; exact hN)
    rw [hVU] at hEq hLie
    intro c
    change principalConstraintField S'' _ V₀ c ∈ G.lie
    rw [congrFun hEq c]
    exact hLie c
  have hField := isBackgroundField_retainedBackgroundSolution hConcl hAt
    (by positivity) hCcf.le hεa₅ hb
  have hField' := (hField.of_retainedBaseReblock (S := S'')).of_retainedBaseReblock (S := S)
  refine ⟨?_, _, _, hField', ?_⟩
  · exact (hChart.of_retainedBaseReblock (S := S'')).of_retainedBaseReblock (S := S)
  refine ⟨{A | landauFieldNorm (S := T') U₀ (fun _ ↦ 1) A < a₅},
    setOf_landauFieldNorm_lt_mem_nhds _ ha₅, fun B hB hBr A hAU hA ↦ ?_⟩
  exact eq_retainedBackgroundSolution_of_landauCriticalField hConcl
    ((landauCriticalField_retainedBaseReblock_iff _ _).2
      ((landauCriticalField_retainedBaseReblock_iff _ _).2 hA)) hAU.le

/-! ### The chosen field -/

/-- **A Landau family at the base `(V₀, U₀)`** (Core, `thm:background-field`(ii)): a family `φ`
of forms of the rows on the bonds of the layers, holomorphic at `0`, with `φ(0) = 0`, such that for
the real rows `B` near `0` the form `φ(B)` is a Landau critical field of the moved data `e^{iB}V₀`
(`LandauCriticalField`).  At a base of the theorem the field of `exists_backgroundField` is one, and
any two agree on the real rows near `0` (`exists_backgroundField_spec`). -/
def IsLandauFamily (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S))
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop :=
  AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧
    ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → LandauCriticalField S hG V₀ U₀ B (φ B)

open scoped Classical in
/-- **The background field** `B ↦ 𝓗(𝔟_B)` at the base `(V₀, U₀)` (Core, `thm:background-field`(ii),
`eq:moved-minimiser`): a Landau family (`IsLandauFamily`), chosen; `0` at the bases which
have none.  At the bases of the theorem it is a Landau family, and on the real rows near `0` it
does not depend on the choice (`exists_backgroundField_spec`). -/
def backgroundField (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) :
    (LBond S → Mat) → Form1 N (SequenceAverages.N0 S) :=
  if h : ∃ φ, IsLandauFamily S hG V₀ U₀ φ then h.choose else 0

/-- **The moved configuration in the Landau gauge** `e^{ia₀𝓗(𝔟_B)}U₀` at the base `(V₀, U₀)`
(Core, `eq:moved-minimiser`): its transform by `w_B` is the minimiser of the moved data in the
axial gauge of `U₀` (`exists_backgroundField_spec`). -/
def backgroundConfig (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (B : LBond S → Mat) :
    Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC U₀ (aC S • backgroundField S hG V₀ U₀ B)

/-- **The chosen background field** (Core, `thm:background-field`(ii), (iii)): for a closed
connected group and every `L` there are numbers `M_c`, `a^v_0 > 0`, `a^v_1 > 0`, `B₃ ≥ 1`,
`C'_d > 0` and `B₆ ≥ 0` such that on every sequence with `L`, block size `M ≥ M_c` and `R ≥ 27`,
at every base `(V₀, U₀)` with data regular with a constant `ε` with `C'_dε ≤ a^v_1`
(`IsBackgroundBase`),

* `backgroundField` is a Landau family (`IsLandauFamily`);
* every Landau family agrees with it on the real rows near `0`, so that it does not depend on
  the choice there;
* near `0` it reads the real rows `B` through the constraint `𝔟_B` only (Core
  `thm:background-field`(ii): `𝓗(𝔟_B)` is a function of `𝔟_B`);
* for the real rows `B` near `0` it satisfies the bounds `eq:background-bounds` with the constant
  `B₆`, and `e^{ia₀𝓗(𝔟_B)}U₀` (`backgroundConfig`) has a transform by a gauge transformation with
  values in `G` which is a minimal configuration for the moved data `e^{iB}V₀` in the class
  `𝔘(a^v_0)`, a regular critical configuration of them in the axial gauge of `U₀`, and the only
  one (`eq:moved-minimiser`).

All of this is `exists_backgroundField` at the constant `a^v_1/C'_d ≥ ε` (`IsBackgroundBase.mono`),
with the uniqueness of the Landau critical field in a neighbourhood of `0`: a Landau family is
continuous at `0`, so its values near `0` lie in that neighbourhood. -/
theorem exists_backgroundField_spec (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 aV1 B₃ C_d' B₆ : ℝ), 0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < C_d' ∧ 0 ≤ B₆ ∧
      ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      ∀ ⦃V₀ : LBond S → GLN⦄ ⦃U₀ : Config N (SequenceAverages.N0 S)⦄ ⦃ε : ℝ⦄,
        C_d' * ε ≤ aV1 → IsBackgroundBase S hG aV0 B₃ ε V₀ U₀ →
        IsLandauFamily S hG V₀ U₀ (backgroundField S hG V₀ U₀) ∧
        (∀ φ, IsLandauFamily S hG V₀ U₀ φ →
          ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → φ B = backgroundField S hG V₀ U₀ B) ∧
        (∃ 𝒱 ∈ 𝓝 (0 : LBond S → Mat), ∀ B ∈ 𝒱, ∀ B' ∈ 𝒱, (∀ c, B c ∈ G.lie) →
          (∀ c, B' c ∈ G.lie) →
          retainedBackgroundConstraint V₀ B = retainedBackgroundConstraint V₀ B' →
            backgroundField S hG V₀ U₀ B = backgroundField S hG V₀ U₀ B') ∧
        ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) →
          landauFieldNorm U₀ (fun _ ↦ 1) (backgroundField S hG V₀ U₀ B) +
              landauValueNorm (S := S) (fun _ ↦ 1) (-3)
                (Ds2 (aC S) U₀ (D1 (aC S) U₀ (backgroundField S hG V₀ U₀ B))) +
              landauValueNorm (S := S) (fun _ ↦ 1) (-3)
                (fun i ↦ Lap (aC S) U₀ (backgroundField S hG V₀ U₀ B i)) ≤ B₆ * ‖B‖ ∧
          ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
            MinimalField S hG aV0 (retainedBackgroundMovedData V₀ B)
              ((backgroundConfig S hG V₀ U₀ B).gauge w) ∧
            AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀
              ((backgroundConfig S hG V₀ U₀ B).gauge w) ∧
            ∀ W, AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀ W →
              W = (backgroundConfig S hG V₀ U₀ B).gauge w := by
  obtain ⟨Mc, aV0, aV1, B₃, C_d, C_d', Ccf, B₆, haV0, haV1, hB₃, hCd, hCd', -, hB₆, h⟩ :=
    exists_backgroundField hG hGc hconn L
  have hCd'0 : 0 < C_d' := by linarith
  refine ⟨Mc, aV0, aV1, B₃, C_d', B₆, haV0, haV1, hB₃, hCd'0, hB₆,
    fun S hL hMc hR V₀ U₀ ε hε hbase ↦ ?_⟩
  -- the theorem at the constant `ε₀ = a^v_1/C'_d ≥ ε`, with the radius `r = C_dε₀ > 0`
  set ε₀ := aV1 / C_d'
  have hεε₀ : ε ≤ ε₀ := by rw [le_div_iff₀ hCd'0, mul_comm]; exact hε
  obtain ⟨-, φ₀, w, hF, 𝒰, h𝒰, huniq⟩ := h S hL hMc hR (le_of_eq (mul_div_cancel₀ aV1 hCd'0.ne'))
    (hbase.mono (by linarith) hεε₀)
  have hr : 0 < C_d * ε₀ := mul_pos (by linarith) (div_pos haV1 hCd'0)
  have hball : ∀ᶠ B in 𝓝 (0 : LBond S → Mat), ‖B‖ ≤ C_d * ε₀ := by
    filter_upwards [Metric.closedBall_mem_nhds 0 hr] with B hB
    simpa using hB
  have hlieC : ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ∀ c, B c ∈ G.lieC :=
    fun B hB c ↦ GaugeGroup.lie_subset_lieC (hB c)
  have hfam₀ : IsLandauFamily S hG V₀ U₀ φ₀ :=
    ⟨hF.analyticAt 0 (hlieC 0 fun _ ↦ G.zero_mem_lie) (by simpa using hr.le), hF.map_zero, by
      filter_upwards [hball] with B hB hBl using hF.landauCriticalField B hBl hB⟩
  have hU₀ : ∀ᶠ B in 𝓝 (0 : LBond S → Mat), φ₀ B ∈ 𝒰 :=
    (hF.map_zero ▸ hfam₀.1.continuousAt.tendsto).eventually h𝒰
  -- every Landau family is `φ₀` on the real rows near `0`
  have hagree : ∀ φ, IsLandauFamily S hG V₀ U₀ φ →
      ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → φ B = φ₀ B := by
    rintro φ ⟨hφa, hφ0, hφL⟩
    have ht : Tendsto φ (𝓝 0) (𝓝 0) := by
      simpa only [hφ0] using hφa.continuousAt.tendsto
    filter_upwards [hball, hφL, ht.eventually h𝒰] with B hB hBL hBU hBl
      using huniq B hBl hB _ hBU (hBL hBl)
  have hspec : IsLandauFamily S hG V₀ U₀ (backgroundField S hG V₀ U₀) := by
    have hex : ∃ φ, IsLandauFamily S hG V₀ U₀ φ := ⟨φ₀, hfam₀⟩
    unfold backgroundField
    split_ifs
    exact Exists.choose_spec _
  have hsame := hagree _ hspec
  refine ⟨hspec, fun φ hφ ↦ ?_, ?_, ?_⟩
  · filter_upwards [hagree φ hφ, hsame] with B h1 h2 hB using (h1 hB).trans (h2 hB).symm
  · refine ⟨_, hball.and (hU₀.and hsame), fun B hB B' hB' hBl hB'l hb ↦ ?_⟩
    rw [hB.2.2 hBl, hB'.2.2 hB'l]
    exact (huniq B' hB'l hB'.1 _ hB.2.1 ((hF.landauCriticalField B hBl hB.1).of_constraint_eq hb))
  · filter_upwards [hsame, hball] with B h1 hB hBl
    rw [backgroundConfig, h1 hBl]
    exact ⟨hF.norm_le B (hlieC B hBl) hB, w B, hF.gauge_mem_carrier B hBl hB,
      hF.minimalField B hBl hB, hF.axialCriticalField B hBl hB,
      hF.eq_of_axialCriticalField B hBl hB⟩

end CoreLean.RetainedVariational

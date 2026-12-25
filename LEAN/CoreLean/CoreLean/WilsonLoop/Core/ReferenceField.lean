module

public import CoreLean.CubicNorms
public import CoreLean.HolderNorm
public import CoreLean.WideClassCover
public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# Reference fields and bases of a localised sequence

The estimates for the minimisers of localised sequences (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `sec:chain-estimates`) compare two sequences of domains near a set `Y'`:
the given sequence `{Ω_i}_{i ≤ n}`, whose layers give the *unit* `a(x)` at a site `x`, and the
sequence `{Ω'_i}` localised to `Y'` (`def:localised-sequence`), whose layers give the *spacing*
`b(x) ≤ a(x)`.  This file defines the two kinds of fields in the hypotheses of these estimates (the
paragraphs of `eq:unit-gauge`, `eq:unit-norms` and `eq:base`, before `lem:complex-minimisers`): a
*reference field* with the constant `t`, and a *base* with the constant `τ` over it.

**This is not the reference field of `lem:old-tests`(iii).**  `CubeTestParams.cubeReferenceField`
(`Core/DeviationTest.lean`) and `OldTestsConstants.ReferenceFieldHolds` (`Core/OldTestsParts.lean`)
concern the field `V^{(n)}_{□'}` of a cube `□'` of a step (`def:step-regions`(iii)), a gauge field
on `T^{(n)}`, not a class of regular fields on `T^{(0)}`.  The two notions share the name only.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.spacingAt`: the spacing `a_{j(x)}` of the layer of a site: the unit
  `a(x)` for the given sequence, the spacing `b(x)` for the localised one.
* `CoreLean.WilsonLoop.DomainSeq.unitCube`: the cube `Q(x) = {z | |z - x|_∞ ≤ 2 a(x)}`.
* `CoreLean.Blocks.RegOnCube`: the gauge of `def:regular-pairs`(ii) on one cube of the covering
  space, the condition common to `Blocks.DomSeq.RegWide` (`Blocks.DomSeq.regWide_iff`) and
  `RegClass`.
* `CoreLean.Blocks.DomSeq.RegClass`: the regularity to the second order on the cubes of the class
  (`def:regular-pairs`(ii)), for the cubes in a set.
* `CoreLean.WilsonLoop.LocalisedSetting`: **the setting of the section**, the two sequences, the
  support and the set which carries the fields; `CoreLean.WilsonLoop.DomainSeq.localisedSetting`: a
  sequence, its localised sequence and `Y'^∼`.
* `CoreLean.WilsonLoop.HasUnitGaugeOn`: the condition `eq:unit-gauge` on a set of sites.
* `CoreLean.WilsonLoop.IsReferenceField`: **a reference field with the constant `t`**.
* `CoreLean.WilsonLoop.unitNorm`, `CoreLean.WilsonLoop.DomainSeq.weightedUnitNorm`,
  `CoreLean.WilsonLoop.DomainSeq.unitHolder`: the norms `N(c; x)`, `n_c(x)` and `[c]_β(x)` of
  `eq:unit-norms`; `CoreLean.WilsonLoop.plusSites`: the set `Y'^+`.
* `CoreLean.WilsonLoop.IsBaseRep`, `CoreLean.WilsonLoop.IsBase`: **a base with the constant `τ`**
  (`eq:base`), with the form `𝐒` named, and with the form existing.

## Main statements

* `IsReferenceField.mono`, `IsBaseRep.mono`, `IsBase.mono`: monotonicity in the constant.
* `IsReferenceField.restrict`, `IsBaseRep.restrict`, `IsBase.restrict`: restriction to smaller sets.
* `IsBaseRep.congr`, `IsBase.congr`: the configurations are read on the bonds of `X` only.
* `isReferenceField_one`, `isBase_one`: the trivial field is a reference field with every constant
  `t ≥ 0`, and a base over itself with every constant `τ ≥ 0`.
* `DomainSeq.unitCube_subset_enlargeSites`: `Q(x) ⊆ Y'^∼` for `x ∈ Y'` ("which is contained in
  `Y'^∼` because `2a(x) < M a_n`").

`Core/ReferenceFieldLemmas.lean` has what needs heavier imports: the covariance under the gauge
transformations, the API of the norms `n_c(x)` and `[c]_β(x)`, which comes from upstream's
`RetainedSmallField.supOn` and `RetainedSmallField.holderNormOn`, and the comparisons with
upstream's regularity on the class of `cor:minimiser-regular`
(`Blocks.DomSeq.regClass_univ_iff_retainedMinimiserRegularOnClass`), with `HasGaugeOn` and
`HolderBoundOn` of `def:pair-space`, and with the left side of `eq:comparison`.

## Implementation notes

* **The sequences and the sets are a setting** (`LocalisedSetting`): the given sequence `D`, a
  second sequence `D'`, its support `Y`, and the set `X` on whose bonds the fields are given.  In
  the text `D'` is the sequence localised to `Y'` and `X = Y'^∼` (`DomainSeq.localisedSetting`);
  for a refinement of the given sequence on a set `Y' ⊆ Y^∘` ((G1), (G2) after
  `lem:complex-minimisers`) `D'` is the refinement and `X = Y^{∘∼}`.  The given sequence is
  `{Ω_i}_{i ≤ n}`, so its domains above `n` are empty.
* **The bonds of the first property** are the bonds of `X` all of whose plaquettes are plaquettes of
  `X`, as in `def:support`(i) (`regularFields`): the current at another bond reads the field off
  the bonds of `X`, where it is not given.
* **`∂A_x` in `eq:unit-gauge` is read as the gradient `∇_{id} A_x`.**  By `def:differences`(ii), (v)
  the symbol `∂` of a `1`-form is its curl.  The text uses all first differences: in the proof of
  `lem:collar-response` ("The gauge") the bound gives `eq:gauge-maps`, the difference of `Ad_U` at
  two bonds which are translates of each other in any direction, and the proof of
  `lem:local-reference`(i) ("The gauges of the units") obtains `eq:unit-gauge` from the bound of
  `∇_{id} A` in `eq:local-reference-cube`.
* **The bonds of the second-order bounds** differ in the two places. On the cubes of the class
  (`RegOnCube`) the condition is upstream's (`Blocks.DomSeq.RegWide` to the second order,
  `RetainedVariational.RetainedMinimiserRegularOnCube`; `regOnCube_iff_retained` in
  `Core/ReferenceFieldLemmas.lean`): the bound of `D^*D A` at the bonds `(μ, z)` for which every
  site within the `ℓ^∞`-distance one of `z` lies in the cube. On `Q(x)`, where there is no predicate
  of upstream to match, it is the literal one: at every bond all of whose plaquettes lie in `Q(x)`,
  which asks more next to the boundary. The gauge of the text lives on a cube which contains `Q(x)`
  well inside, so it gives this bound.
* **Units.**  `RegClass` is in upstream's units `a₀ = 1`, as `RegWide`; the other conditions are in
  the units of the text, `a_j = S.spacing j`.
* `Q(x)` is a cube of the torus: `4 a_j < ℓ_𝕋` (`Scales.four_mul_pow_lt_size`), so it does not wrap.
* **The base is relative to a gauge field `U`**, which is not asked to be a reference field: the
  statements which need it assume it (`lem:complex-minimisers`, `lem:reference-field`(ii)).
* A norm of a form at a site is the largest norm of its components there (Core: "with the norms of
  the components at the site"), the norm of the finite product.

## References

* Core `sec:chain-estimates`, `eq:unit-gauge`, `eq:unit-norms`, `eq:base`;
  `def:localised-sequence`, `def:regular-fields`(i), `def:support`(i), `def:regular-pairs`(i), (ii),
  (v), `def:differences`.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The regularity to the second order on the cubes of the class -/

namespace Blocks

open DomSeq

/-- **`U` has the gauge of `def:regular-pairs`(ii) on the cube `□` with the corner `c` and the side
`s` of the covering space, at the scale `j`, with the constant `α`** (Core, `eq:regular`), in the
units `a₀ = 1`, `a_j = L^j`: there are a gauge transformation `u` with values in `G` and a `1`-form
`A` with values in `𝔤` such that `U^u = e^{iA}` on the bonds of `□` and `‖A‖ ≤ (s/a_j) α a_j⁻¹`,
`‖∇_{id} A‖ ≤ (s/a_j) α a_j⁻²`, and for `two = true` also the second order,
`‖D^*_{id} D_{id} A‖ ≤ (s/a_j) α a_j⁻³`.

It is the condition on one cube in upstream's `Blocks.DomSeq.RegWide` (`regWide_iff`) and, with
`two = true`, `RetainedVariational.RetainedMinimiserRegularOnCube` (`regOnCube_iff_retained` in
`Core/ReferenceFieldLemmas.lean`). -/
def RegOnCube (G : GaugeGroup N) (L : ℕ) (U : Config N n) (j : ℕ) (c : Zp) (s : ℕ) (α : ℝ)
    (two : Bool := true) : Prop :=
  ∃ (u : Zp → GLN) (A : Fin 4 → Zp → Mat),
    (∀ z ∈ Box c s, u z ∈ G.carrier) ∧
    (∀ μ z, z ∈ Box c s → z + ez μ ∈ Box c s →
      A μ z ∈ G.lie ∧ u z * U μ (proj z) * (u (z + ez μ))⁻¹ = expU (I • A μ z) ∧
        ‖A μ z‖ ≤ ((s : ℝ) / (L : ℝ) ^ j) * α / (L : ℝ) ^ j) ∧
    (∀ μ ν z, z ∈ Box c s → z + ez μ ∈ Box c s → z + ez ν ∈ Box c s →
      z + ez μ + ez ν ∈ Box c s →
      ‖A ν (z + ez μ) - A ν z‖ ≤ ((s : ℝ) / (L : ℝ) ^ j) * α / (L : ℝ) ^ (2 * j)) ∧
    (two = true → ∀ μ z, (∀ w, supZ w z ≤ 1 → w ∈ Box c s) →
      ‖DsDA A μ z‖ ≤ ((s : ℝ) / (L : ℝ) ^ j) * α / (L : ℝ) ^ (3 * j))

namespace RegOnCube

variable {G : GaugeGroup N} {L j s : ℕ} {U U' : Config N n} {c : Zp} {α α' : ℝ} {two : Bool}

/-- The condition weakens with the constant. -/
theorem mono (h : RegOnCube G L U j c s α two) (hα : α ≤ α') : RegOnCube G L U j c s α' two :=
  let ⟨u, A, hu, hA, hdA, hddA⟩ := h
  ⟨u, A, hu, fun μ z hz hz' ↦ ⟨(hA μ z hz hz').1, (hA μ z hz hz').2.1,
    (hA μ z hz hz').2.2.trans (by gcongr)⟩,
    fun μ ν z h₀ h₁ h₂ h₃ ↦ (hdA μ ν z h₀ h₁ h₂ h₃).trans (by gcongr),
    fun h2 μ z hz ↦ (hddA h2 μ z hz).trans (by gcongr)⟩

/-- The trivial field has the gauge `u = 1`, `A = 0`, with every constant `α ≥ 0`. -/
theorem one (hα : 0 ≤ α) : RegOnCube G L (1 : Config N n) j c s α two :=
  ⟨1, 0, fun _ _ ↦ G.carrier.one_mem,
    fun μ z _ _ ↦ ⟨G.zero_mem_lie, by ext1; simp, by
      simp only [Pi.zero_apply, norm_zero]; positivity⟩,
    fun μ ν z _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity,
    fun _ μ z _ ↦ by
      simp only [DsDA, DA, Pi.zero_apply, sub_self, sum_const_zero, norm_zero]; positivity⟩

variable [NeZero n]

/-- **The condition reads the field on the bonds of the cube only, and it is covariant**: if
`U' = U^v` there with `v` with values in `G`, then `U'` has the gauge `u v⁻¹` with the same form. -/
theorem of_eq_gauge (h : RegOnCube G L U j c s α two) {v : Site n → GLN}
    (hv : ∀ z ∈ Box c s, v (proj z) ∈ G.carrier)
    (hU : ∀ μ z, z ∈ Box c s → z + ez μ ∈ Box c s → U' μ (proj z) = U.gauge v μ (proj z)) :
    RegOnCube G L U' j c s α two :=
  let ⟨u, A, hu, hA, hdA, hddA⟩ := h
  ⟨fun z ↦ u z * (v (proj z))⁻¹, A,
    fun z hz ↦ G.carrier.mul_mem (hu z hz) (G.carrier.inv_mem (hv z hz)),
    fun μ z hz hz' ↦ by
      refine ⟨(hA μ z hz hz').1, ?_, (hA μ z hz hz').2.2⟩
      rw [← (hA μ z hz hz').2.1, hU μ z hz hz', Config.gauge]
      simp only [proj_add_ez]
      group,
    hdA, hddA⟩

end RegOnCube

end Blocks

namespace Blocks.DomSeq

variable (S : DomSeq n)

/-- **`U` is regular to the second order with the constant `α` on the cubes of the class in `Y`**
(Core, `def:regular-pairs`(i), (ii), `eq:regular`), for the block size `L^m`, the cubes being taken
in the covering space and in the units `a₀ = 1`: `U` has the gauge `RegOnCube` on every cube of the
class of an index `j`, with sides `10 M a_j ≤ s ≤ 20 M a_j`, whose projection lies in `Y`.
Upstream's `RegWide` asks it for the cubes of the wide class. -/
def RegClass (G : GaugeGroup N) (m : ℕ) (U : Config N n) (α : ℝ) (Y : Set (Pt n)) : Prop :=
  ∀ j ≤ S.k, ∀ (c : Zp) (s : ℕ), S.LiftCube m j (20 * S.L ^ m * S.L ^ j) c s →
    (∀ z ∈ Box c s, proj z ∈ Y) → RegOnCube G S.L U j c s α

variable {S} {G : GaugeGroup N} {m : ℕ} {U U' : Config N n} {α α' : ℝ} {Y Y' : Set (Pt n)}

/-- Upstream's regularity on the wide class is the condition `RegOnCube` on its cubes. -/
theorem regWide_iff {two : Bool} : S.RegWide G m U α Y two ↔
    ∀ j ≤ S.k, ∀ (c : Zp) (s : ℕ), S.LiftCube m j (20 * S.L * S.L ^ m * S.L ^ j) c s →
      (∀ z ∈ Box c s, proj z ∈ Y) → RegOnCube G S.L U j c s α two := Iff.rfl

/-- The regularity on the wide class to the second order implies that on the class. -/
theorem RegWide.regClass (h : S.RegWide G m U α Y true) : S.RegClass G m U α Y :=
  fun j hj c s ⟨h₁, h₂, h₃, h₄, h₅⟩ hY ↦
    have hle : 20 * S.L ^ m * S.L ^ j ≤ 20 * S.L * S.L ^ m * S.L ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by
        have := S.three_le_L; omega)))
    regWide_iff.1 h j hj c s ⟨h₁, h₂, h₃, h₄.trans hle, h₅⟩ hY

/-- The regularity weakens with the constant. -/
theorem RegClass.mono (h : S.RegClass G m U α Y) (hα : α ≤ α') : S.RegClass G m U α' Y :=
  fun j hj c s hc hY ↦ (h j hj c s hc hY).mono hα

/-- The regularity holds on smaller sets. -/
theorem RegClass.mono_set (h : S.RegClass G m U α Y) (hY : Y' ⊆ Y) : S.RegClass G m U α Y' :=
  fun j hj c s hc hY' ↦ h j hj c s hc fun z hz ↦ hY (hY' z hz)

/-- The trivial field is regular with every constant `α ≥ 0`. -/
theorem regClass_one (hα : 0 ≤ α) : S.RegClass G m (1 : Config N n) α Y :=
  fun _ _ _ _ _ _ ↦ .one hα

variable [NeZero n]

/-- **The regularity in `Y` reads the field on the bonds of `Y` only, and it is covariant**: if
`U' = U^v` on the bonds of `Y` with `v` with values in `G`, then `U'` is regular if `U` is. -/
theorem RegClass.of_eq_gauge (h : S.RegClass G m U α Y) {v : Site n → GLN}
    (hv : ∀ x ∈ Y, v x ∈ G.carrier)
    (hU : ∀ μ x, x ∈ Y → x + unit n μ ∈ Y → U' μ x = U.gauge v μ x) :
    S.RegClass G m U' α Y := fun j hj c s hc hY ↦
  (h j hj c s hc hY).of_eq_gauge (fun z hz ↦ hv _ (hY z hz)) fun μ z hz hz' ↦
    hU μ _ (hY z hz) (proj_add_ez (N := n) z μ ▸ hY _ hz')

/-- The regularity in `Y` reads the field on the bonds of `Y` only. -/
theorem RegClass.congr (h : S.RegClass G m U α Y)
    (hU : ∀ μ x, x ∈ Y → x + unit n μ ∈ Y → U' μ x = U μ x) : S.RegClass G m U' α Y :=
  h.of_eq_gauge (v := 1) (fun _ _ ↦ G.carrier.one_mem) fun μ x hx hx' ↦ by
    simp [hU μ x hx hx', Config.gauge]

end Blocks.DomSeq

namespace WilsonLoop

open Blocks Transports LatticePaths

/-! ### The gauge of the units -/

/-- **The gauge of `eq:unit-gauge` on a set `Q` of sites** (Core, `sec:chain-estimates`), with the
spacing `a₀` and the unit `a`: there are a gauge transformation `u` with values in `G` and a
`1`-form `A` with values in `𝔤` on the bonds of `Q` such that `U^u = e^{i a₀ A}` and
`a ‖A‖_∞ + a² ‖∂A‖_∞ + a³ ‖∂^*∂A‖_∞ ≤ t` on `Q`, the three numbers `r₀, r₁, r₂ ≥ 0` bounding the
three terms.  Here `∂A` is the gradient `∇_{id} A`, whose component `∂_μ A_ν(x)` belongs to `Q` if
the corners of `p_{μν}(x)` do, and `∂^*∂A = D^*_{id} D_{id} A` is taken at the bonds all of whose
plaquettes are plaquettes of `Q` (see the implementation notes for both). -/
def HasUnitGaugeOn [NeZero n] (G : GaugeGroup N) (a₀ a : ℝ) (U : Config N n) (Q : Finset (Site n))
    (t : ℝ) : Prop :=
  ∃ (u : Site n → G.carrier) (A : Form1 N n) (r₀ r₁ r₂ : ℝ≥0), (r₀ + r₁ + r₂ : ℝ) ≤ t ∧
    (∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lie ∧
      U.gauge (fun x ↦ (u x : GLN)) b.1 b.2 = expU ((I * a₀) • A b.1 b.2) ∧
        a * ‖A b.1 b.2‖ ≤ r₀) ∧
    (∀ x μ ν, plaqCorners x μ ν ⊆ Q → a ^ 2 * ‖gradU (a₀ : ℂ) 1 A (μ, ν) x‖ ≤ r₁) ∧
    ∀ b ∈ innerBondsIn Q, a ^ 3 * ‖Ds2 (a₀ : ℂ) 1 (D1 (a₀ : ℂ) 1 A) b.1 b.2‖ ≤ r₂

namespace HasUnitGaugeOn

variable [NeZero n] {G : GaugeGroup N} {a₀ a t t' : ℝ} {U U' : Config N n} {Q Q' : Finset (Site n)}

/-- The constant of the condition is nonnegative. -/
theorem nonneg (h : HasUnitGaugeOn G a₀ a U Q t) : 0 ≤ t :=
  let ⟨_, _, _, _, _, hr, _⟩ := h
  (by positivity : (0 : ℝ) ≤ _).trans hr

/-- The condition weakens with the constant. -/
theorem mono (h : HasUnitGaugeOn G a₀ a U Q t) (ht : t ≤ t') : HasUnitGaugeOn G a₀ a U Q t' :=
  let ⟨u, A, r₀, r₁, r₂, hr, hA⟩ := h
  ⟨u, A, r₀, r₁, r₂, hr.trans ht, hA⟩

/-- The condition holds on smaller sets. -/
theorem mono_set (h : HasUnitGaugeOn G a₀ a U Q t) (hQ : Q' ⊆ Q) : HasUnitGaugeOn G a₀ a U Q' t :=
  let ⟨u, A, r₀, r₁, r₂, hr, hA, hdA, hddA⟩ := h
  ⟨u, A, r₀, r₁, r₂, hr, fun b hb ↦ hA b (bondsIn_mono hQ hb),
    fun x μ ν hp ↦ hdA x μ ν (hp.trans hQ), fun b hb ↦ hddA b (innerBondsIn_mono hQ hb)⟩

/-- **The condition reads the field on the bonds of `Q` only, and it is covariant** (Core, the proof
of `lem:collar-response`, "The gauge"): if `U' = U^v` on the bonds of `Q`, with `v` with values in
`G`, then `U'` has the gauge `u v⁻¹` with the same form. -/
theorem of_eqOnBondsIn_gauge (h : HasUnitGaugeOn G a₀ a U Q t) (v : Site n → G.carrier)
    (hU : EqOnBondsIn Q U' (U.gauge fun x ↦ (v x : GLN))) : HasUnitGaugeOn G a₀ a U' Q t := by
  obtain ⟨u, A, r₀, r₁, r₂, hr, hA, hdA, hddA⟩ := h
  refine ⟨u * v⁻¹, A, r₀, r₁, r₂, hr, fun b hb ↦ ⟨(hA b hb).1, ?_, (hA b hb).2.2⟩, hdA, hddA⟩
  rw [← (hA b hb).2.1]
  simp only [Config.gauge, hU b hb, Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul,
    Subgroup.coe_inv]
  group

/-- The condition reads the field on the bonds of `Q` only. -/
theorem congr (h : HasUnitGaugeOn G a₀ a U Q t) (hU : EqOnBondsIn Q U' U) :
    HasUnitGaugeOn G a₀ a U' Q t :=
  h.of_eqOnBondsIn_gauge 1 fun b hb ↦ by simp [hU b hb, Config.gauge]

/-- The trivial field has the gauge `u = 1`, `A = 0`, with every constant `t ≥ 0`. -/
theorem one (ht : 0 ≤ t) : HasUnitGaugeOn G a₀ a (1 : Config N n) Q t := by
  refine ⟨1, 0, 0, 0, 0, by simpa using ht, fun b _ ↦ ⟨G.zero_mem_lie, ?_, by simp⟩,
    fun x μ ν _ ↦ ?_, fun b _ ↦ ?_⟩
  · ext1; simp [Config.gauge]
  · simp [gradU, Dfw]
  · simp [Ds2, Dbw, D1, Dfw, Ad]

end HasUnitGaugeOn

/-! ### The first differences of a `1`-form -/

section Gradient

variable [NeZero n] {U U' : Config N n} {c : Form1 N n}

/-- The first differences at a site read the field at the bonds which leave it. -/
theorem gradU_congr_of_eqOnBondsIn {X : Finset (Site n)} (hU : EqOnBondsIn X U U')
    (a : ℂ) {z : Site n} (hz : z ∈ X) (hz' : ∀ μ, z + unit n μ ∈ X) (i : Fin 4 × Fin 4) :
    gradU a U c i z = gradU a U' c i z :=
  Dfw_congr a hU i.1 (c i.2) hz (hz' i.1)

end Gradient

/-! ### The norms of a form in a unit -/

section Norms

variable {S : Scales}

/-- **`N(c; x) = a ‖c(x)‖ + a² ‖(∇_U c)(x)‖`** (Core, `eq:unit-norms`), for a `1`-form `c` in the
unit `a`, with the norms of the components at the site.  In the text `a = a(x)` is the unit
`D.spacingAt x`.  These are the first two terms of the left side of `eq:comparison`
(`unitNorm_le_comparisonFieldSize`). -/
def unitNorm (U : Config N S.size) (c : Form1 N S.size) (a : ℝ) (x : Site S.size) : ℝ :=
  a * ‖fun μ ↦ c μ x‖ + a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U c i x‖

/-- **The increment of the first differences along a path**:
`‖Ad_{U(γ)} (∇_U c)(z) - (∇_U c)(x)‖`, with the norm of the components at the site (Core,
`eq:unit-norms`, `eq:base`). -/
def gradIncrement (U : Config N S.size) (c : Form1 N S.size) (x z : Site S.size)
    (γ : List (Bond S.size)) : ℝ :=
  ‖fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x‖

variable {U U' : Config N S.size} {c : Form1 N S.size} {x z : Site S.size} {a : ℝ}

/-- `N(c; x)` is nonnegative. -/
theorem unitNorm_nonneg (ha : 0 ≤ a) : 0 ≤ unitNorm U c a x := by
  unfold unitNorm; positivity

/-- `N(0; x) = 0`. -/
@[simp]
theorem unitNorm_zero : unitNorm U (0 : Form1 N S.size) a x = 0 := by
  simp [unitNorm, gradU, Dfw, Ad, ← Pi.zero_def]

/-- `N(c; x)` reads the background field at the bonds which leave `x`. -/
theorem unitNorm_congr {X : Finset (Site S.size)} (hU : EqOnBondsIn X U U') (hx : x ∈ X)
    (hx' : ∀ μ, x + unit S.size μ ∈ X) : unitNorm U c a x = unitNorm U' c a x := by
  simp only [unitNorm, gradU_congr_of_eqOnBondsIn (c := c) hU (S.spacing 0 : ℂ) hx hx']

/-- The increments of the first differences are nonnegative. -/
theorem gradIncrement_nonneg {γ : List (Bond S.size)} : 0 ≤ gradIncrement U c x z γ :=
  norm_nonneg _

/-- The increments of the first differences of the zero form vanish. -/
@[simp]
theorem gradIncrement_zero {γ : List (Bond S.size)} :
    gradIncrement U (0 : Form1 N S.size) x z γ = 0 := by
  simp [gradIncrement, gradU, Dfw, Ad, ← Pi.zero_def]

end Norms

/-! ### The set `Y'^+` -/

/-- **The set `Y'^+`** (Core, `sec:chain-estimates` and (G2)): the sites of `X` at an
`ℓ^∞`-distance of at most `a₀` from `Y`. -/
def plusSites [NeZero n] (Y X : Finset (Site n)) : Finset (Site n) := X ∩ siteNbhd Y 1

/-- `Y'^+` consists of the sites of `X` with `dist_∞(y, Y) ≤ 1`. -/
theorem mem_plusSites [NeZero n] {Y X : Finset (Site n)} {y : Site n} :
    y ∈ plusSites Y X ↔ y ∈ X ∧ infDinf y Y ≤ 1 := by
  rw [plusSites, mem_inter, mem_siteNbhd_iff_infDinf_le, Nat.cast_one]

/-! ### The unit and the spacing at a site, and the norms in the units -/

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The spacing `a_{j(x)}` of the layer of a sequence of domains which contains the site `x`**
(Core, `sec:chain-estimates`): the *unit* `a(x)` for the given sequence and the *spacing* `b(x)` for
the localised one. -/
def spacingAt (D : DomainSeq S e he R) (x : Site S.size) : ℝ := S.spacing (D.toDomSeq.sc x)

variable (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')

/-- The spacing of the layer of a site is positive. -/
theorem spacingAt_pos (x : Site S.size) : 0 < D.spacingAt x := S.spacing_pos _

variable {D D'} in
/-- **The spacing is at most the unit**, `b(x) ≤ a(x)` (Core: `j'(x) ≤ n(x)`), for a sequence whose
domains lie in those of the given one, such as the localised sequence (`localisedSeq_Ω_subset`). -/
theorem spacingAt_le_of_Ω_subset (h : ∀ i, D'.Ω i ⊆ D.Ω i) (x : Site S.size) :
    D'.spacingAt x ≤ D.spacingAt x :=
  S.spacing_monotone ((D.toDomSeq.mem_iff x _).1 (h _ (D'.toDomSeq.mem_sc x)))

/-- **The cube `Q(x)`** (Core, `sec:chain-estimates`): the sites `z` with `|z - x|_∞ ≤ 2 a(x)`. -/
def unitCube (x : Site S.size) : Finset (Site S.size) := siteBox x (2 * S.L ^ D.toDomSeq.sc x)

/-- `Q(x)` is the set of the `z` with `|z - x|_∞ ≤ 2 a(x)`. -/
@[simp]
theorem mem_unitCube {x z : Site S.size} :
    z ∈ D.unitCube x ↔ dinf z x ≤ 2 * S.L ^ D.toDomSeq.sc x := by
  simp [unitCube, siteBox]

/-- **`n_c(x) = sup_y e^{-δ d'(x, y)} N(c; y)`** (Core, `eq:unit-norms`), the supremum over `Y'^+`,
with the weighted distance `d'` of the second sequence and the rate `δ`, the number `δ_⋆` of
`def:minimal-sequence` in the text.  Its API is in `Core/ReferenceFieldLemmas.lean`, from upstream's
suprema over the points with a property (`weightedUnitNorm_eq_supOn`). -/
def weightedUnitNorm [NeZero R'] (δ : ℝ) (Y X : Finset (Site S.size)) (U : Config N S.size)
    (c : Form1 N S.size) (x : Site S.size) : ℝ :=
  sSup ((fun y ↦ Real.exp (-δ * D'.siteDist x y) * unitNorm U c (D.spacingAt y) y) ''
    {y | y ∈ plusSites Y X})

/-- **`[c]_β(x) = sup_{z,γ} a(x)² (|z - x|₁ / a(x))^{-β} ‖Ad_{U(γ)} (∇_U c)(z) - (∇_U c)(x)‖`**
(Core, `eq:unit-norms`), the supremum over the sites `z ≠ x` of `X = Y'^∼` with `|z - x|₁ ≤ a(x)`,
the shortest paths `γ` from `x` to `z` and the components of `∇_U c`.

It is `a(x)²` times upstream's Hölder number `RetainedSmallField.holderNormOn` of `eq:holder` for
the pairs with the first site `x` and the second one in `X` (`unitHolder_eq_holderNormOn` in
`Core/ReferenceFieldLemmas.lean`, from which its API is derived); the definition writes the supremum
out, to keep the imports of `holderNormOn` out of this file. -/
def unitHolder (X : Finset (Site S.size)) (β : ℝ) (U : Config N S.size) (c : Form1 N S.size)
    (x : Site S.size) : ℝ :=
  D.spacingAt x ^ 2 * sSup {t | ∃ i, ∃ z ∈ X, ∃ γ, x ≠ z ∧ d1 x z ≤ S.L ^ D.toDomSeq.sc x ∧
    IsShortest x z γ ∧ t = ((d1 x z : ℝ) / (S.L : ℝ) ^ D.toDomSeq.sc x) ^ (-β) *
      ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x‖}

variable {D D'} {U U' : Config N S.size} {c : Form1 N S.size} {X Y : Finset (Site S.size)}
  {x : Site S.size}

/-! ### The sites which the norms read -/

/-- A site within the distance `a(x)` of `x` and its neighbours lie in `Q(x)`. -/
theorem mem_unitCube_of_dinf_le_succ {z : Site S.size}
    (h : dinf z x ≤ S.L ^ D.toDomSeq.sc x + 1) : z ∈ D.unitCube x := by
  have := pow_pos S.L_pos (D.toDomSeq.sc x)
  rw [mem_unitCube]; omega

/-- `x ∈ Q(x)`. -/
theorem self_mem_unitCube (x : Site S.size) : x ∈ D.unitCube x :=
  mem_unitCube_of_dinf_le_succ (by simp)

/-- `x + e_μ ∈ Q(x)`. -/
theorem add_unit_mem_unitCube (μ : Fin 4) : x + unit S.size μ ∈ D.unitCube x :=
  mem_unitCube_of_dinf_le_succ (by have := dinf_add_unit x μ; omega)

/-- The bond `(x, x + e_μ)` with all its plaquettes lies in `Q(x)`. -/
theorem mem_innerBondsIn_unitCube (μ : Fin 4) : (μ, x) ∈ innerBondsIn (D.unitCube x) := by
  have hL := pow_pos S.L_pos (D.toDomSeq.sc x)
  have h2 : ∀ {y z : Site S.size}, dinf y x ≤ 1 → dinf z y ≤ 1 → z ∈ D.unitCube x :=
    fun {y z} h h' ↦ by
      have := dinf_triangle z y x
      rw [mem_unitCube]; omega
  have h0 : dinf x x ≤ 1 := by simp
  refine mem_innerBondsIn.2 fun ν _ ↦ ⟨plaqCorners_subset_iff.2 ⟨self_mem_unitCube x,
    h2 h0 (dinf_add_unit x ν), h2 h0 (dinf_add_unit x μ),
    h2 (dinf_add_unit x ν) (dinf_add_unit _ μ)⟩, plaqCorners_subset_iff.2
    ⟨h2 h0 (dinf_sub_unit x ν), by rw [sub_add_cancel]; exact self_mem_unitCube x,
      h2 (dinf_sub_unit x ν) (dinf_add_unit _ μ), ?_⟩⟩
  rw [sub_add_cancel]
  exact h2 h0 (dinf_add_unit x μ)

/-- The increments of the first differences over the distance `a(x)` read the background field on
the bonds of a set which contains `Q(x)`. -/
theorem gradIncrement_congr (hU : EqOnBondsIn X U U') (hX : D.unitCube x ⊆ X) {z : Site S.size}
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hz : d1 x z ≤ S.L ^ D.toDomSeq.sc x) :
    gradIncrement U c x z γ = gradIncrement U' c x z γ := by
  have key : ∀ p, d1 x p ≤ S.L ^ D.toDomSeq.sc x → dinf p x ≤ S.L ^ D.toDomSeq.sc x := fun p hp ↦
    (dinf_comm p x).trans_le ((dinf_le_d1 x p).trans hp)
  have hstar : ∀ p, d1 x p ≤ S.L ^ D.toDomSeq.sc x → p ∈ X ∧ ∀ μ, p + unit S.size μ ∈ X :=
    fun p hp ↦ ⟨hX (mem_unitCube_of_dinf_le_succ ((key p hp).trans (Nat.le_succ _))),
      fun μ ↦ hX (mem_unitCube_of_dinf_le_succ ((dinf_triangle _ p x).trans
        (by have := key p hp; have := dinf_add_unit p μ; omega)))⟩
  have hhol : U.hol γ = U'.hol γ := Config.hol_congr hU fun b hb ↦ by
    obtain ⟨h1, h2⟩ := between_of_shortest hγ b hb
    exact ⟨(hstar _ (by omega)).1, (hstar _ (by omega)).1⟩
  have hx0 : d1 x x ≤ S.L ^ D.toDomSeq.sc x := by simp [d1, cd_zero]
  have hx := gradU_congr_of_eqOnBondsIn (c := c) hU (S.spacing 0 : ℂ)
    (hstar x hx0).1 (hstar x hx0).2
  have hz' := gradU_congr_of_eqOnBondsIn (c := c) hU (S.spacing 0 : ℂ) (hstar z hz).1 (hstar z hz).2
  simp only [gradIncrement, hhol, hx, hz']

/-- **`Q(x) ⊆ Y'^∼` for the sites `x` of `Y'`** (Core, `sec:chain-estimates`: "which is contained in
`Y'^∼` because `2a(x) < M a_n`"), for the enlargement by one layer of a grid whose side is at least
`2a_n`, and a sequence whose domains above `n` are empty. -/
theorem unitCube_subset_enlargeSites {n : ℕ} (hn : D.Ω (n + 1) = ∅) (g : CubeGrid S.size)
    (hg : 2 * S.L ^ n ≤ g.side) (hx : x ∈ Y) : D.unitCube x ⊆ g.enlargeSites 1 Y := fun z hz ↦ by
  have hsc : D.toDomSeq.sc x ≤ n := not_lt.1 fun h ↦ by
    have := D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x (n + 1)).2 h)
    simp [hn] at this
  have h := (g.distGE_enlargeSites_compl 1 Y).symm
  rw [one_mul] at h
  exact h.mem_of_dinf_le (Nat.pos_of_ne_zero fun h0 ↦ by have := g.odd_side; simp [h0] at this) hx
    (((D.mem_unitCube).1 hz).trans ((Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right S.L_pos hsc)).trans hg))

end DomainSeq

/-! ### The setting -/

/-- **The setting of the estimates for the minimisers of localised sequences** (Core,
`sec:chain-estimates`, the second paragraph; for a refinement, the properties (a)–(d) after the
definition of refinements): the given sequence of domains `D`, the localised sequence `D'`, its
support `Y` (`Y'`) and the set `X` (`Y'^∼`, or `Y^{∘∼}` for a refinement) on whose bonds the fields
are given.  Of the properties which the proofs of the section use, two are its fields:

* (b) the domains of `D'` are contained in those of `D`;
* (c) `X` contains the cubes `Q(x)` of `eq:unit-gauge` for the sites `x` of `Y`, and with them the
  sites `z` with `|z - x|₁ ≤ a(x)` (`mem_X_of_d1_le`).

The other two concern the operators and the paths, not the fields and the norms.  (a), that `Y` is a
support of `D'`, is `DomainSeq.Support` of `D'` with the sites `Y`, which has numbers `M₁`, `R₂` of
its own (`DomainSeq.localisedSeqSupport` for a localised sequence); the block size and the
separation are parameters of the type of `D'`.  (d), the paths in `Y'^+`, comes from (G1) near a
site (`lem:collar-geometry`(iii)).  The statements which need (a) or (d) assume it besides the
setting. -/
structure LocalisedSetting {S : Scales} {e e' : ℕ} (he : e ≤ S.mT) (R : ℕ) (he' : e' ≤ S.mT)
    (R' : ℕ) where
  /-- The given sequence of domains `{Ω_i}`. -/
  D : DomainSeq S e he R
  /-- The localised sequence, or a refinement, `{Ω'_i}`. -/
  D' : DomainSeq S e' he' R'
  /-- The support `Y'` of the localised sequence. -/
  Y : Finset (Site S.size)
  /-- The set on whose bonds the fields are given. -/
  X : Finset (Site S.size)
  /-- (b): `Ω'_i ⊆ Ω_i`. -/
  Ω_subset : ∀ i, D'.Ω i ⊆ D.Ω i
  /-- (c): `Q(x) ⊆ X` for the sites `x` of `Y`. -/
  unitCube_subset : ∀ x ∈ Y, D.unitCube x ⊆ X

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R') {x : Site S.size}

/-- The support lies in the set which carries the fields. -/
theorem Y_subset_X : 𝔖.Y ⊆ 𝔖.X := fun x hx ↦
  𝔖.unitCube_subset x hx (DomainSeq.self_mem_unitCube x)

/-- The neighbours of the sites of the support lie in the set which carries the fields. -/
theorem add_unit_mem_X (hx : x ∈ 𝔖.Y) (μ : Fin 4) : x + unit S.size μ ∈ 𝔖.X :=
  𝔖.unitCube_subset x hx (DomainSeq.add_unit_mem_unitCube μ)

/-- The second part of (c): the sites `z` with `|z - x|₁ ≤ a(x)` lie in the set which carries the
fields. -/
theorem mem_X_of_d1_le (hx : x ∈ 𝔖.Y) {z : Site S.size}
    (hz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : z ∈ 𝔖.X :=
  𝔖.unitCube_subset x hx (DomainSeq.mem_unitCube_of_dinf_le_succ
    (((dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hz)).trans (Nat.le_succ _)))

/-- `j'(x) ≤ n(x)`: the layer of a site in the localised sequence is at most that in the given one,
so that the spacing is at most the unit (`DomainSeq.spacingAt_le_of_Ω_subset`). -/
theorem sc_le (x : Site S.size) : 𝔖.D'.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x :=
  (𝔖.D.toDomSeq.mem_iff x _).1 (𝔖.Ω_subset _ (𝔖.D'.toDomSeq.mem_sc x))

/-- The setting for the same sequences and other sets, if the second contains the cubes `Q(x)` of
the sites of the first. -/
@[simps]
def withSets (Y X : Finset (Site S.size)) (hQ : ∀ x ∈ Y, 𝔖.D.unitCube x ⊆ X) :
    LocalisedSetting he R he' R' where
  D := 𝔖.D
  D' := 𝔖.D'
  Y := Y
  X := X
  Ω_subset := 𝔖.Ω_subset
  unitCube_subset := hQ

end LocalisedSetting

/-- **The setting of the text** (Core, `sec:chain-estimates`): the sequence localised to `Y` of the
order `n`, and `X = Y^∼`, the enlargement by one layer of a grid whose side is at least `2a_n`
(`π_n` or the grid of side `(M/L) a_n`), for a sequence `{Ω_i}_{i ≤ n}`. -/
@[simps]
def DomainSeq.localisedSetting {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (eMc M₁ : ℕ) (Y : Finset (Site S.size)) (heMc : eMc ≤ S.mT)
    (heMc_le : eMc ≤ e) (hR : 27 ≤ R) (n : ℕ) (hn : n ≤ S.k) (hD : D.Ω (n + 1) = ∅)
    (g : CubeGrid S.size) (hg : 2 * S.L ^ n ≤ g.side) : LocalisedSetting he R heMc 27 where
  D := D
  D' := D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn
  Y := Y
  X := g.enlargeSites 1 Y
  Ω_subset := DomainSeq.localisedSeq_Ω_subset
  unitCube_subset _ hx := DomainSeq.unitCube_subset_enlargeSites hD g hg hx

/-! ### Reference fields -/

section Reference

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {G : GaugeGroup N}
  {𝔖 : LocalisedSetting he R he' R'}

/-- **A reference field with the constant `t`** (Core, `sec:chain-estimates`, the paragraph of
`eq:unit-gauge`): in the setting `𝔖`, a gauge field `U` on the bonds of `X`
(`Y'^∼` in the text) such that

1. it satisfies the conditions `eq:plaquette-regular` of the given sequence `D` with the constant
  `t` at the plaquettes and the bonds of `X`;
2. its restriction to `Y` (`Y'`) is regular to the second order with the constant `t` for the
  localised sequence `D'` (`def:regular-pairs`(ii));
3. at every site `x` of `Y` it has the gauge `eq:unit-gauge` on the cube `Q(x)`, with the unit
  `a(x)` of the given sequence and the constant `t`.

It is not the field of `CubeTestParams.cubeReferenceField` and
`OldTestsConstants.ReferenceFieldHolds` (`lem:old-tests`(iii)); see the module docstring, also for
the readings of the three properties. -/
structure IsReferenceField (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (t : ℝ)
    (U : SupportField G 𝔖.X) : Prop where
  /-- The conditions `eq:plaquette-regular` of the given sequence on `X`. -/
  mem_regularFields : U ∈ regularFields 𝔖.D 𝔖.X hG t
  /-- The regularity to the second order on the cubes of the class of the localised sequence. -/
  regClass : 𝔖.D'.toDomSeq.RegClass G e' (U.extend 1).toConfig t 𝔖.Y
  /-- The gauges of the units, `eq:unit-gauge`. -/
  unitGauge : ∀ x ∈ 𝔖.Y,
    HasUnitGaugeOn G (S.spacing 0) (𝔖.D.spacingAt x) (U.extend 1).toConfig (𝔖.D.unitCube x) t

namespace IsReferenceField

variable {hG : G.LieInput} {t t' : ℝ} {U : SupportField G 𝔖.X}

/-- A reference field with the constant `t` is one with every larger constant. -/
theorem mono (h : IsReferenceField 𝔖 hG t U) (ht : t ≤ t') : IsReferenceField 𝔖 hG t' U where
  mem_regularFields := regularFields_mono ht h.mem_regularFields
  regClass := h.regClass.mono ht
  unitGauge x hx := (h.unitGauge x hx).mono ht

/-- **The restriction of a reference field**: to the bonds of a smaller set `X₂` and for a smaller
set `Y₂`, if `X₂` contains the cubes `Q(x)` of the sites of `Y₂`.  The two sequences are the same.
-/
theorem restrict (h : IsReferenceField 𝔖 hG t U) {Y₂ X₂ : Finset (Site S.size)} (hY : Y₂ ⊆ 𝔖.Y)
    (hX : X₂ ⊆ 𝔖.X) (hQ : ∀ x ∈ Y₂, 𝔖.D.unitCube x ⊆ X₂) :
    IsReferenceField (𝔖.withSets Y₂ X₂ hQ) hG t (SupportField.restrict X₂ (U.extend 1)) := by
  have hU := SupportField.eqOnBondsIn_toConfig_extend_restrict X₂ (U.extend 1) 1
  exact ⟨SupportField.restrict_mem_regularFields h.mem_regularFields hX,
    (h.regClass.mono_set (coe_subset.2 hY)).congr fun μ x hx hx' ↦
      hU (μ, x) (mem_bondsIn.2 ⟨hQ x hx (DomainSeq.self_mem_unitCube x),
        hQ _ hx' (DomainSeq.self_mem_unitCube _)⟩),
    fun x hx ↦ (h.unitGauge x (hY hx)).congr (hU.mono (hQ x hx))⟩

end IsReferenceField

/-- **The trivial field is a reference field with every constant `t ≥ 0`.** -/
theorem isReferenceField_one [NeZero N] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)
    {t : ℝ} (ht : 0 ≤ t) : IsReferenceField 𝔖 hG t (1 : SupportField G 𝔖.X) where
  mem_regularFields := one_mem_regularFields ht
  regClass := SupportField.toConfig_extend_one_one (G := G) (D := 𝔖.X) ▸ DomSeq.regClass_one ht
  unitGauge _ _ := SupportField.toConfig_extend_one_one (G := G) (D := 𝔖.X) ▸ HasUnitGaugeOn.one ht

/-! ### Bases -/

/-- **A base with the constant `τ` over the gauge field `U`, with its form `𝐒`** (Core, `eq:base`):
the configuration `W` equals `e^{i a₀ 𝐒} U` on the bonds of `X` (`Y'^∼`) with a `1`-form `𝐒`, here
`A`, with values in `𝔤^c`, and at the sites `x` of `Y` (`Y'`)

* `N(𝐒; x) ≤ τ`;
* `b(x)³ ‖J(W)(x)‖ ≤ τ`;
* `a(x) b(x) ‖Ad_{U(γ)} (∇_U 𝐒)(z) - (∇_U 𝐒)(x)‖ ≤ τ (|z - x|₁ / b(x))^{β_b}` for the sites `z` of
  `X` with `|z - x|₁ ≤ b(x)` and the shortest paths `γ` from `x` to `z`, with
  `β_b = ½ (1 + β_d)`, `β_d` the exponent of `def:regular-pairs`(v).

Here `a(x)` is the unit, of the given sequence `D`, and `b(x)` the spacing, of the localised
sequence `D'`.  The configurations are configurations of the torus which are read on the bonds of
`X` (`IsBaseRep.congr`). -/
structure IsBaseRep (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (βd τ : ℝ)
    (U : Config N S.size) (A : Form1 N S.size) (W : Config N S.size) : Prop where
  /-- `W = e^{i a₀ 𝐒} U` on the bonds of `X`. -/
  eq : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) A U)
  /-- `𝐒` has its values in `𝔤^c`. -/
  form_mem : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC
  /-- `N(𝐒; x) ≤ τ`. -/
  unitNorm_le : ∀ x ∈ 𝔖.Y, unitNorm U A (𝔖.D.spacingAt x) x ≤ τ
  /-- `b(x)³ ‖J(W)(x)‖ ≤ τ`. -/
  current_le : ∀ x ∈ 𝔖.Y,
    𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ τ
  /-- The Hölder condition on the first differences of `𝐒`, at the spacing. -/
  gradIncrement_le : ∀ x ∈ 𝔖.Y, ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x z γ →
    d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U A x z γ ≤
        τ * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2)

/-- **A base with the constant `τ`** over the gauge field `U` on the bonds of `X` (Core, `eq:base`):
a configuration `W = e^{i a₀ 𝐒} U` with a `1`-form `𝐒` as in `IsBaseRep`.  The field `U` is a
reference field in the text; the statements assume it separately (`IsReferenceField`). -/
def IsBase (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (βd τ : ℝ)
    (U : SupportField G 𝔖.X) (W : Config N S.size) : Prop :=
  ∃ A, IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W

namespace IsBaseRep

variable {hG : G.LieInput} {βd τ τ' : ℝ} {U U' W W' : Config N S.size} {A : Form1 N S.size}

/-- The conditions weaken with the constant. -/
theorem mono (h : IsBaseRep 𝔖 hG βd τ U A W) (hτ : τ ≤ τ') : IsBaseRep 𝔖 hG βd τ' U A W where
  eq := h.eq
  form_mem := h.form_mem
  unitNorm_le x hx := (h.unitNorm_le x hx).trans hτ
  current_le x hx := (h.current_le x hx).trans hτ
  gradIncrement_le x hx z hz γ hγ hd := (h.gradIncrement_le x hx z hz γ hγ hd).trans (by gcongr)

/-- The conditions hold for smaller sets. -/
theorem restrict (h : IsBaseRep 𝔖 hG βd τ U A W) {Y₂ X₂ : Finset (Site S.size)} (hY : Y₂ ⊆ 𝔖.Y)
    (hX : X₂ ⊆ 𝔖.X) (hQ : ∀ x ∈ Y₂, 𝔖.D.unitCube x ⊆ X₂) :
    IsBaseRep (𝔖.withSets Y₂ X₂ hQ) hG βd τ U A W where
  eq := h.eq.mono hX
  form_mem b hb := h.form_mem b (bondsIn_mono hX hb)
  unitNorm_le x hx := h.unitNorm_le x (hY hx)
  current_le x hx := h.current_le x (hY hx)
  gradIncrement_le x hx z hz := h.gradIncrement_le x (hY hx) z (hX hz)

/-- **The configurations of a base are read on the bonds of `X` only.** -/
theorem congr (h : IsBaseRep 𝔖 hG βd τ U A W) (hU : EqOnBondsIn 𝔖.X U U')
    (hW : EqOnBondsIn 𝔖.X W W') : IsBaseRep 𝔖 hG βd τ U' A W' where
  eq := hW.symm.trans (h.eq.trans (hU.expMul _ A))
  form_mem := h.form_mem
  unitNorm_le x hx := (unitNorm_congr hU (𝔖.Y_subset_X hx) (𝔖.add_unit_mem_X hx)).symm.trans_le
    (h.unitNorm_le x hx)
  current_le x hx := by
    have hJ := fun μ ↦ current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG hW
      (innerBondsIn_mono (𝔖.unitCube_subset x hx) (DomainSeq.mem_innerBondsIn_unitCube μ))
    simpa only [hJ] using h.current_le x hx
  gradIncrement_le x hx z hz γ hγ hd := by
    rw [← DomainSeq.gradIncrement_congr hU (𝔖.unitCube_subset x hx) hγ
      (hd.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)))]
    exact h.gradIncrement_le x hx z hz γ hγ hd

/-- **The field `U` is a base over itself**, with `𝐒 = 0`, if its current satisfies the second
condition. -/
theorem zero (hτ : 0 ≤ τ) (hJ : ∀ x ∈ 𝔖.Y,
    𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG U μ x‖ ≤ τ) :
    IsBaseRep 𝔖 hG βd τ U 0 U where
  eq b _ := by ext1; simp [expMul]
  form_mem _ _ := (GaugeGroup.lieCSubmodule hG).zero_mem
  unitNorm_le x _ := by simpa using hτ
  current_le := hJ
  gradIncrement_le x _ z _ γ _ _ := by
    rw [gradIncrement_zero, mul_zero]; positivity

end IsBaseRep

namespace IsBase

variable {hG : G.LieInput} {βd τ τ' : ℝ} {U : SupportField G 𝔖.X} {W W' : Config N S.size}

/-- A base with the constant `τ` is one with every larger constant. -/
theorem mono (h : IsBase 𝔖 hG βd τ U W) (hτ : τ ≤ τ') : IsBase 𝔖 hG βd τ' U W :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.mono hτ⟩

/-- A base is read on the bonds of `X` only. -/
theorem congr (h : IsBase 𝔖 hG βd τ U W) (hW : EqOnBondsIn 𝔖.X W W') : IsBase 𝔖 hG βd τ U W' :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.congr (.refl _ _) hW⟩

/-- **The restriction of a base** is a base over the restriction of the field, for a set `X₂` which
contains the cubes `Q(x)` of the sites of `Y₂`. -/
theorem restrict (h : IsBase 𝔖 hG βd τ U W) {Y₂ X₂ : Finset (Site S.size)} (hY : Y₂ ⊆ 𝔖.Y)
    (hX : X₂ ⊆ 𝔖.X) (hQ : ∀ x ∈ Y₂, 𝔖.D.unitCube x ⊆ X₂) :
    IsBase (𝔖.withSets Y₂ X₂ hQ) hG βd τ (SupportField.restrict X₂ (U.extend 1)) W :=
  let ⟨_, hA⟩ := h
  ⟨_, (hA.restrict hY hX hQ).congr
    (SupportField.eqOnBondsIn_toConfig_extend_restrict X₂ (U.extend 1) 1).symm (.refl _ _)⟩

end IsBase

/-- **The trivial configuration is a base over the trivial field with every constant `τ ≥ 0`.** -/
theorem isBase_one [NeZero N] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (βd : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) : IsBase 𝔖 hG βd τ (1 : SupportField G 𝔖.X) 1 := by
  refine ⟨0, SupportField.toConfig_extend_one_one (G := G) (D := 𝔖.X) ▸ .zero hτ fun x _ ↦ ?_⟩
  simpa [current_one, ← Pi.zero_def] using hτ

end Reference

end WilsonLoop

end CoreLean

end

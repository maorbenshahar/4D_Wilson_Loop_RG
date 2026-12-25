module

public import CoreLean.RetainedComparison
public import CoreLean.RetainedSupportedInnerBackground
public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# The background field on a support — `thm:background-field` on a support (`thm:support`)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a minimal configuration `U₀` of regular
data `V₀` to the minimal configuration of the moved data `V_B = e^{iB}V₀`:
`U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}` (`thm:background-field`(iii), `eq:moved-minimiser`), where
`𝓗(𝔟) = T(𝒜₀(H₀𝔟) + H₀𝔟)` is the function of `def:background-field` at the pair `(U₀, J(U₀))`, and
`𝔟_B = 𝖻(V_B, V₀)` the constraint field.  By `thm:support` the theorem holds on a support `W`, with
the Dirichlet domain `W` (or an inner one), at a continuation of `U₀` off `W`; the identities of the
chain (`prop:chain-identities`(i), (ii)) read it on the supports of the chain.

Upstream proves the supported theorem for its sequences `SeqDom`: at a base its supported
background `retainedSupportedComparisonSolution` (with the charts `D`, `F₀` of its fixed points)
is holomorphic, vanishes at `0`, is supported in the Dirichlet domain and in its Landau gauge
(`RetainedSupportedInnerBackgroundAt`), has the constraint `𝔟_B` as its relative average, and its
moved configuration in the axial gauge is minimal on `W` for the moved data
(`RetainedComparisonBackgroundAt`).  This file states these defining properties without the
charts (`SupportLandauCriticalField`), makes the field a definite object by choosing a germ of
such fields at `0` (`supportBackgroundField`), as `backgroundField` does on the torus, and reads
it for our sequences, supports, data and fields (`DomainSeq.supportBackgroundField`).

## Main definitions

* `CoreLean.RetainedVariational.SupportLandauCriticalField S hG a W ΩD V₀ U₀ B A`: the form `A` is
  supported in the Dirichlet domain `ΩD`, in its Landau gauge at `U₀`, its relative average is the
  constraint `𝔟_B`, and the axial transform of `e^{ia₀A}U₀` is in the axial gauge of `U₀` and
  minimal on `W` for the moved data `e^{iB}V₀` in the class `𝔘_W(a)`.
* `CoreLean.RetainedVariational.IsSupportLandauFamilyOn`: a family of such fields on a polydisc,
  holomorphic, `0` at `0`: the properties of `B ↦ 𝓗(𝔟_B)` on the support.
* `CoreLean.RetainedVariational.IsSupportLandauFamily`, `supportBackgroundField`: a germ at `0` of
  such fields, and one, chosen.
* `CoreLean.WilsonLoop.DomainSeq.dataRows D V V₀`: the rows `(1/i) log(V(c) V₀(c)⁻¹)` of two data on
  the bonds of the layers, the `B` with `V = e^{iB}V₀`.
* `CoreLean.WilsonLoop.DomainSeq.supportBackgroundField D hG a W V₀ U₀`: the background field on the
  support `W` (Dirichlet domain the closed union of its cells) of the data `V₀` at the field `U₀`.

## Main statements

* `CoreLean.RetainedVariational.isSupportLandauFamily_supportBackgroundField`: the chosen field is a
  family wherever one exists.
* `CoreLean.RetainedVariational.isSupportLandauFamilyOn_retainedSupportedComparisonSolution`:
  upstream's supported background is such a family (the bridge).

## Implementation notes

* **The characterisation.**  `thm:critical`(ii) characterises `𝓗(𝔟)` at real `𝔟` as the small
  critical field in the Landau gauge with relative average `𝔟`; on a support the criticality is
  read through the minimality of the axial transform on `W`, which is what upstream's supported
  theorem gives.  The support in `ΩD` excludes the exterior term of `lem:support-moved-minimiser`
  (its form `𝒜_B` differs from `𝓗(𝔟_B)` on the band of `W` unless `B` vanishes there).
* **The choice.**  As for `backgroundField`: the uniqueness of the critical field in a ball makes
  any two families agree on the real rows near `0`; the identities which use the field (the
  minimal orbit of the moved data) hold for every family.
* **The values in `𝔤`** of `𝓗(𝔟_B)` at real `B` are not among the defining properties: the
  supported statements upstream do not state them for the comparison solution.

## References

* Core, `def:background-field`, `thm:background-field`(ii), (iii), `thm:critical`(ii),
  `thm:support`, `lem:support-moved-minimiser`, `prop:comparison`, `prop:chain-identities`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-! ### Landau critical fields on a support -/

/-- **A Landau critical field of the moved data `e^{iB}V₀` on the support `W`** at the base `U₀`
(Core, `thm:background-field`(ii), (iii) on a support with the Dirichlet domain `ΩD`, `thm:support`;
the defining properties of `𝓗(𝔟_B)` at real `B`, `thm:critical`(ii)): `A` is supported on the bonds
of `ΩD` and in its Landau gauge at `U₀` (`R D^* A = 0`), its relative average `X(A)` on the bonds of
the layers in `ΩD` is the constraint `𝔟_B` of the moved data, and the transform of `e^{ia₀A}U₀` by
the principal admissible transformation (`constraintChartMove`) is in the axial gauge of `U₀` and
minimal on `W` for the moved data in the class `𝔘_W(a)`. -/
structure SupportLandauCriticalField (S : SeqDom) (hG : G.LieInput) (a : ℝ) (W : Set Fine[S])
    (ΩD : Set Torus[S]) (V₀ : LBond S → GLN) (U₀ : Cfg[S]) (B : LBond S → Mat) (A : Forms[S]) :
    Prop where
  /-- `A` is supported on the bonds of the Dirichlet domain. -/
  piF1_eq : piF1 hG (S.ef ⁻¹' ΩD) A = A
  /-- `A` is in the Landau gauge of `U₀` on the Dirichlet domain. -/
  inLandauGauge : InLandauGauge S hG ΩD U₀ A
  /-- The relative average of `A` is the constraint `𝔟_B`. -/
  constraint_eq : retainedLinearisingConstraint ΩD U₀ A =
    retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B)
  /-- The axial transform of `e^{ia₀A}U₀` is in the axial gauge of `U₀`. -/
  inAxialGauge : InAxialGauge S .mean U₀ (constraintChartMove S U₀ A)
  /-- The axial transform of `e^{ia₀A}U₀` is minimal on `W` for the moved data. -/
  supportedMinimalField : SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B)
    (restrictSupport S W (constraintChartMove S U₀ A))

/-- **A Landau family on the support `W`** at the base `(V₀, U₀)` (Core, `thm:background-field`(ii)
on a support): a family `φ` of forms of the rows on the bonds of the layers, holomorphic at `0`,
with `φ(0) = 0`, such that for the real rows `B` near `0` the form `φ(B)` is a Landau critical
field of the moved data on `W` (`SupportLandauCriticalField`). -/
def IsSupportLandauFamily (S : SeqDom) (hG : G.LieInput) (a : ℝ) (W : Set Fine[S])
    (ΩD : Set Torus[S]) (V₀ : LBond S → GLN) (U₀ : Cfg[S]) (φ : (LBond S → Mat) → Forms[S]) :
    Prop :=
  AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧
    ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → SupportLandauCriticalField S hG a W ΩD V₀ U₀ B (φ B)

/-- **A Landau family on the support `W` on a polydisc** at the base `(V₀, U₀)` (Core,
`thm:background-field`(ii), (iii) on a support, on the polydisc `‖B‖_∞ ≤ r`): `φ` is holomorphic on
the complex polydisc, `φ(0) = 0`, and at the real rows of the polydisc `φ(B)` is a Landau critical
field of the moved data on `W`.  The identities which read `𝓗(𝔟_B)` at a given `B` ask a family
on a polydisc containing `B`. -/
structure IsSupportLandauFamilyOn (S : SeqDom) (hG : G.LieInput) (a : ℝ) (W : Set Fine[S])
    (ΩD : Set Torus[S]) (V₀ : LBond S → GLN) (U₀ : Cfg[S]) (r : ℝ)
    (φ : (LBond S → Mat) → Forms[S]) : Prop where
  /-- `𝓗(𝔟_B)` is holomorphic on the complex polydisc. -/
  analyticOnNhd : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond S) r)
  /-- `𝓗(𝔟_0) = 0`. -/
  map_zero : φ 0 = 0
  /-- At the real rows of the polydisc, `𝓗(𝔟_B)` is a Landau critical field of the moved data. -/
  supportLandauCriticalField : ∀ B ∈ rowPolydisc G (LBond S) r,
    SupportLandauCriticalField S hG a W ΩD V₀ U₀ B (φ B)

open scoped Classical in
/-- **The background field on the support `W`** `B ↦ 𝓗(𝔟_B)` at the base `(V₀, U₀)`, with the
Dirichlet domain `ΩD` (Core, `thm:background-field`(ii), `eq:moved-minimiser`, on a support by
`thm:support`): a Landau family on `W` (`IsSupportLandauFamily`), chosen; `0` at the bases which
have none. -/
def supportBackgroundField (S : SeqDom) (hG : G.LieInput) (a : ℝ) (W : Set Fine[S])
    (ΩD : Set Torus[S]) (V₀ : LBond S → GLN) (U₀ : Cfg[S]) : (LBond S → Mat) → Forms[S] :=
  if h : ∃ φ, IsSupportLandauFamily S hG a W ΩD V₀ U₀ φ then h.choose else 0

variable {S : SeqDom} {hG : G.LieInput} {a : ℝ} {W : Set (Site (SequenceAverages.N0 S))}
  {ΩD : Set (Tor (ellT S.L S.mT))} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U₀ : Config N (SequenceAverages.N0 S)}

/-- **The chosen field is a Landau family on the support** wherever there is one. -/
theorem isSupportLandauFamily_supportBackgroundField
    (h : ∃ φ, IsSupportLandauFamily S hG a W ΩD V₀ U₀ φ) :
    IsSupportLandauFamily S hG a W ΩD V₀ U₀ (supportBackgroundField S hG a W ΩD V₀ U₀) := by
  rw [supportBackgroundField, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- **The moved configuration of a Landau family is minimal** for the moved data near `0`: the
real rows `B` near `0` for which the axial transform of `e^{ia₀φ(B)}U₀` is minimal on `W` for
`e^{iB}V₀` (`eq:moved-minimiser`). -/
theorem IsSupportLandauFamily.eventually_supportedMinimalField
    {φ : (LBond S → Mat) → Forms[S]} (h : IsSupportLandauFamily S hG a W ΩD V₀ U₀ φ) :
    ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) →
      SupportedMinimalField S hG W a (retainedBackgroundMovedData V₀ B)
        (restrictSupport S W (constraintChartMove S U₀ (φ B))) :=
  h.2.2.mono fun _ hB hl ↦ (hB hl).supportedMinimalField

/-- **A Landau family on a polydisc of positive radius is a Landau family** (its germ at `0`). -/
theorem IsSupportLandauFamilyOn.isSupportLandauFamily {r : ℝ}
    {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
    (h : IsSupportLandauFamilyOn S hG a W ΩD V₀ U₀ r φ) (hr : 0 < r) :
    IsSupportLandauFamily S hG a W ΩD V₀ U₀ φ :=
  ⟨h.analyticOnNhd 0 (rowPolydisc_subset_rowPolydiscC (zero_mem_rowPolydisc hr.le)), h.map_zero,
    by filter_upwards [eventually_mem_rowPolydisc hr] with B hB hBl
       using h.supportLandauCriticalField B (hB hBl)⟩

/-- A Landau family on a polydisc is one on every smaller polydisc. -/
theorem IsSupportLandauFamilyOn.mono {r r' : ℝ}
    {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
    (h : IsSupportLandauFamilyOn S hG a W ΩD V₀ U₀ r φ) (hr : r' ≤ r) :
    IsSupportLandauFamilyOn S hG a W ΩD V₀ U₀ r' φ :=
  ⟨h.analyticOnNhd.mono (rowPolydiscC_mono hr), h.map_zero,
    fun B hB ↦ h.supportLandauCriticalField B (rowPolydisc_mono hr hB)⟩

/-! ### Upstream's supported background -/

/-- **Upstream's supported background is a Landau family on the support** (Core,
`thm:background-field` on a support, `thm:support`): if the comparison solution
`retainedSupportedComparisonSolution` of the charts `D`, `F₀` satisfies upstream's conclusions on
the inner Dirichlet domain (`RetainedSupportedInnerBackgroundAt`: holomorphic, `0` at `0`, supported
in `ΩD`, in its Landau gauge) and of the comparison (`RetainedComparisonBackgroundAt`: its axial
moved configuration is minimal on `W` in the axial gauge), and its relative average is the
constraint `𝔟_B` at the real rows of a ball, it is a Landau family on `W` on every polydisc in
their radii. -/
theorem isSupportLandauFamilyOn_retainedSupportedComparisonSolution
    {D : Forms[S] → (retainedLayerBonds S ΩD → Mat)}
    {F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]}
    {r δ βb B₆ B₆' r' δ' βb' B₆'' B₆''' r'' ρ : ℝ}
    (hInner : RetainedSupportedInnerBackgroundAt hG ΩD U₀ V₀ D F₀ r δ βb B₆ B₆')
    (hCmp : RetainedComparisonBackgroundAt hG W ΩD U₀ V₀ D F₀ a r' δ' βb' B₆'' B₆''')
    (hX : ∀ B : LBond S → Mat, ‖B‖ < r'' → (∀ c, B c ∈ G.lie) →
      retainedLinearisingConstraint ΩD U₀ (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀ B)
        = retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B))
    (hρ : ρ ≤ r) (hρ' : ρ ≤ r') (hρ'' : ρ < r'') :
    IsSupportLandauFamilyOn S hG a W ΩD V₀ U₀ ρ
      (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀) := by
  refine ⟨fun B hB ↦ (hInner.2 B hB.1 (hB.2.trans hρ)).1, hInner.1, fun B hB ↦ ?_⟩
  have hlC : ∀ c, B c ∈ G.lieC := fun c ↦ GaugeGroup.lie_subset_lieC (hB.1 c)
  obtain ⟨-, hpi, hLandau, -⟩ := hInner.2 B hlC (hB.2.trans hρ)
  obtain ⟨hmin, hax⟩ := (hCmp.2 B hlC (hB.2.trans hρ')).2.2 hB.1
  exact ⟨hpi, hLandau, hX B (hB.2.trans_lt hρ'') hB.1, hax, hmin⟩

end CoreLean.RetainedVariational

/-! ### Our sequences, supports and data -/

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **The rows of two data** `(1/i) log(V(c) V₀(c)⁻¹)` on the bonds `c` of the layers of `D`
(Core, `thm:background-field`: the `B` with `V = e^{iB}V₀` for data close to each other), as
upstream's rows: at a bond of a layer, the field `bondLog` of the two data. -/
def dataRows (V V₀ : Data G S) (c : LBond D.toSeqDom) : Mat :=
  (-Complex.I) • Average.logU (V.toLayer D c * (V₀.toLayer D c)⁻¹)

/-- **The background field on the support `W`** of the data `V₀` at the field `U₀` of the fine
lattice (Core, `thm:background-field`(ii) on a support, `thm:support`, `def:background-field`):
upstream's `supportBackgroundField` for `D.toSeqDom`, the transported support, the closed union of
the cells of `W` as the Dirichlet domain, the data `V₀` on the bonds of the layers, and `U₀` as the
continuation of the base; the minimality is in the class `𝔘_W(a)`. -/
def supportBackgroundField (hG : G.LieInput) (a : ℝ) (W : Finset (Site S.size)) (V₀ : Data G S)
    (U₀ : GField G S.size) :
    (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom) :=
  RetainedVariational.supportBackgroundField D.toSeqDom hG a
    (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (S.toTorus W) (V₀.toLayer D)
    (U₀.toConfig.cast D.size_eq_N0)

/-- **The moved configuration on a support** `e^{ia₀𝓗(𝔟)}U₀` of `eq:moved-minimiser`, for the
data `V` and `V₀` (`𝔟 = 𝖻(V, V₀)`, the rows `dataRows V V₀`), at the field `U₀`. -/
def supportMovedConfig (hG : G.LieInput) (a : ℝ) (W : Finset (Site S.size)) (V V₀ : Data G S)
    (U₀ : GField G S.size) : Config N (SequenceAverages.N0 D.toSeqDom) :=
  AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0)
    (aC D.toSeqDom • D.supportBackgroundField hG a W V₀ U₀ (D.dataRows V V₀))

end DomainSeq

end CoreLean.WilsonLoop

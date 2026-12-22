import CoreLean.WilsonLoop.Core.CriticalFieldsClosed
import CoreLean.WilsonLoop.Core.FreeData
import CoreLean.WilsonLoop.Core.RegularDataClosed
import CoreLean.WilsonLoop.ForMathlib.Topology.ClosedGraph

/-!
# The continuity of the minimiser up to gauge, and the minimiser with free data

The minimiser of `thm:minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is unique
up to the gauge transformations of `𝒢_𝐁`.  The functions of it which these transformations do not
change, such as the plaquette deviations, are functions of the data, and the Core uses that they
are continuous where the minimiser is defined (the proof of `lem:step-term`).  Here the continuity
serves the Borel measurability of the tests of the box (`lowerSemicontinuous_boxTest`), which the
Core leaves implicit.  This file reduces it to one property of the fields without the data, that the
critical fields of `𝔘_W(B₃ a^v_1)` form a closed set, and applies it to the minimiser with free data
`U_{n,Z}(V_n)` of `sec:free-data`.

The argument is the closed graph theorem for the relation "`U` is critical in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)`".  Under the conclusion of `thm:minimiser`, the minimiser lies in
`𝔘_W(B₃ a^v_1)` and is critical, and the critical fields for `V` form its orbit under `𝒢_𝐁`.  So a
function `φ` invariant under `𝒢_𝐁` is constant on the fibre of the relation over `V`, and it is
continuous in `V` if the relation is closed
(`IsClosed.continuousOn_of_forall_mem_eq`).  The constraints of `𝔙_W(V)` define a closed
set of pairs (`isClosed_preimage_minimiserGraph`); the condition of criticality is on `U` alone.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.plaqDev_extend_gauge`: the plaquette deviations
  of the continuation of a field are invariant under `𝒢_𝐁`, on all the plaquettes.
* `CoreLean.WilsonLoop.isAxialMinimiserDefined_iff_isRegularData`: under the conclusion of
  `thm:minimiser`, the minimiser is defined exactly for the data regular with the constant `a^v_1`.
* `CoreLean.WilsonLoop.continuousOn_comp_axialMinimiser_of_isClosed`: a continuous function of the
  field invariant under `𝒢_𝐁`, at the minimiser of regular data, is continuous in the data, if the
  critical fields form a closed set.
* `CoreLean.WilsonLoop.CubeTestParams.isClosed_setOf_isFreeDefined`: the fields `V_n` at which
  `U_{n,Z}` is defined form a closed set.
* `CoreLean.WilsonLoop.CubeTestParams.isFreeMinimiserContinuous_of_isClosed_regularCriticalFields`:
  `U_{n,Z}` is continuous up to gauge where it is defined, if the critical fields form a closed set.
* `CoreLean.WilsonLoop.CubeTestParams.continuousOn_plaqDev_freeMinimiser` (sorried): the plaquette
  deviations of `U_{n,Z}` are continuous where it is defined, without this hypothesis.
* `CoreLean.WilsonLoop.CubeTestParams.isFreeMinimiserContinuous`: `U_{n,Z}` is continuous up to
  gauge where it is defined, from `isClosed_setOf_isFreeDefined` and the sorried statement.

## Implementation notes

* **The closedness of the critical fields** (`regularCriticalFields`) is not a statement of the
  Core.  The Core has the surjectivity from which it follows: for plaquettes at most `c_b` and
  `RM ≥ 4L`, `Q(U)` maps the forms onto the data of the layers (`prop:constraint-chart`(iii), on a
  support by (v)), so that its kernel depends continuously on `U`.  Our theorem is
  `exists_isClosed_setOf_supportedCriticalField` (`Core/CriticalFieldsClosed.lean`): on a set with
  upstream's `SupportCollar`, for `RM ≥ 4L` and `ε₀` below a number which depends on `L` and `G`
  only.
* **What the sorried statement lacks.**  The Core's `thm:minimiser` has `B₃ a^v_1 ≤ c_b` and
  `RM ≥ 4L`, and its supports have the collar.  None of the three is a hypothesis of
  `CubeTestParams.continuousOn_plaqDev_freeMinimiser`, which has `2L ≤ 27 M_c` only.  Without them
  it is not known, and it may be false as stated; no counterexample is known.
* **The bound `ε₀`.**  The minimiser lies in `𝔘_W(a^v_0)` and in `𝔘_W(B₃ a^v_1)`, so the closedness
  is needed on one of the two sets only; the statements take it on `𝔘_W(ε₀)` for any
  `ε₀ ≥ min {a^v_0, B₃ a^v_1}`.
* **The gauge.**  The rule `𝔱` of the axial gauge is arbitrary: its fields need not form a closed
  set, and the functions considered do not see the choice of the point of the orbit.

## References

* Core, `thm:minimiser`, `thm:support`, `def:minimal`(i), `def:support`(iii),
  `prop:constraint-chart`(iii), (v), `sec:free-data`, `def:cube-minimiser`, `lem:step-term`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedVariational

variable {N : ℕ}

/-! ### Functions of the minimiser which do not see the gauge -/

section Minimiser

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **The plaquette deviations of the continuation of a field are invariant under `𝒢_𝐁`** (Core,
`lem:norms`(ii)), for every plaquette `p`, also one which leaves `W`: a transformation of `𝒢_𝐁`
acts on the continuation as on the field, if every bond with an end in `Ω₁` is a bond of `W`
(`DomainSeq.ContainsΩOneBonds.extend_gauge`).  For all the gauge transformations, on the
plaquettes of `W` only, it is `plaqDev_extend_gauge_of_subset`. -/
theorem DomainSeq.ContainsΩOneBonds.plaqDev_extend_gauge (hW : D.ContainsΩOneBonds W)
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) (B : GField G S.size)
    (U : SupportField G W) (p : Site S.size × Fin 4 × Fin 4) :
    plaqDev ((U.gauge ⇑u).extend B) p = plaqDev (U.extend B) p := by
  rw [hW.extend_gauge hu, plaqDev_gauge]

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} [NeZero R]
  {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}

/-- **The minimiser in the axial gauge is defined exactly for the regular data** (Core,
`thm:minimiser`(i) with `lem:axial-representative`): under the conclusion `MinimalOrbit` of
`thm:minimiser` with `a^v_1 ≥ 0`, the existence of a minimal field in the axial gauge follows from
the regularity of the data with the constant `a^v_1` (`exists_isMinimal_isAxialGaugeOn`). -/
theorem isAxialMinimiserDefined_iff_isRegularData (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W)
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V : Data G S} :
    IsAxialMinimiserDefined hr D W hG 𝔱 a₀v a₁v V ↔ IsRegularData hr D W V a₁v :=
  and_iff_left_of_imp fun hV ↦
    let ⟨U, _, hU⟩ := exists_isMinimal_isAxialGaugeOn hRM hWL hW H ha₁ le_rfl hV
    ⟨U, hU⟩

/-- **The gauge invariant functions of the minimiser are continuous in the data, if the critical
fields form a closed set** (Core, `thm:minimiser`(ii); "continuous functions of the data where they
are defined", the proof of `lem:step-term`).  Let the conclusion `MinimalOrbit` of `thm:minimiser`
hold on `W`, and let the data `d x` depend continuously on a parameter `x` at the orders `i ≤ j`,
`Ω_{j+1} = ∅`.  Let the constraint sets `𝔘_W(a^v_0) ∩ 𝔙_W(V)` lie in the domain `𝒪_W` of the
averages (`hO`, which `constraintSet_subset_avgDomainOn` supplies for `0 ≤ a^v_0 ≤ c₂`).  If the
critical fields of `𝔘_W(ε₀)` form a closed set (`regularCriticalFields`), for some
`ε₀ ≥ min {a^v_0, B₃ a^v_1}`, then every continuous function `φ` of the field invariant under `𝒢_𝐁`,
taken at the minimiser of the data `d x`, is continuous on the set of the `x` at which these data
are regular with the constant `a^v_1`.

The minimiser is critical and lies in `𝔘_W(ε₀)`, the pairs `(x, U)` with `U ∈ 𝔘_W(ε₀)` critical
in `𝔘_W(a^v_0) ∩ 𝔙_W(d x)` form a closed set (`isClosed_setOf_isCritical_and_mem_regularFields`),
and at regular data the critical fields form the orbit of the minimiser
(`MinimalOrbit.isCritical_iff_mem_orbit`), on which `φ` is constant
(`IsClosed.continuousOn_of_forall_mem_eq`).

The minimiser itself, in the axial gauge of the mean transports, is continuous on the data regular
with a smaller constant: `MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`
(`Core/BackgroundFieldContinuity.lean`), from the same closed set and the uniqueness of the critical
field in the axial gauge. -/
theorem continuousOn_comp_axialMinimiser_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hRM : 2 * S.L ≤ R * S.L ^ e) (hWL : D.ContainsLayerBlocks W)
    (hW : D.ContainsΩOneBonds W) (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    (hO : ∀ V, constraintSet hr D W hG a₀v V ⊆ avgDomainOn hr D W V)
    {ε₀ : ℝ} (hε₀ : min a₀v (B₃ * a₁v) ≤ ε₀)
    (hC : IsClosed (regularCriticalFields D W hG ε₀))
    {d : X → Data G S} {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) (hd : ∀ i ≤ j, Continuous fun x ↦ d x i)
    {φ : SupportField G W → Y} (hφ : Continuous φ)
    (hinv : ∀ u ∈ D.detGauges G, ∀ U, φ (U.gauge ⇑u) = φ U) :
    ContinuousOn (fun x ↦ φ (axialMinimiser hr D W hG 𝔱 a₀v a₁v (d x)))
      {x | IsRegularData hr D W (d x) a₁v} := by
  refine (isClosed_setOf_isCritical_and_mem_regularFields hO hC hΩ hd).continuousOn_of_forall_mem_eq
    hφ (fun x hx ↦ ?_) fun x hx U hU ↦ ?_
  · -- the minimiser is critical and lies in `𝔘_W(ε₀)`
    have hmin := isMinimal_axialMinimiser (𝔱 := 𝔱) hRM hWL hW H ha₁ hx
    refine ⟨_, H.isCritical_of_isMinimal ha₁ le_rfl hx hmin, regularFields_mono hε₀ ?_⟩
    rcases min_choice a₀v (B₃ * a₁v) with h | h <;> rw [h]
    exacts [hmin.1.1, axialMinimiser_mem_regularFields hRM hWL hW H ha₁ le_rfl hx]
  · -- a critical field is in the orbit of the minimiser
    obtain ⟨u, hu, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1
      ((H.isCritical_iff_mem_orbit ha₁ le_rfl hx
        (isMinimal_axialMinimiser (𝔱 := 𝔱) hRM hWL hW H ha₁ hx) U).1 hU.1)
    exact hinv u hu _

end Minimiser

/-! ### The minimiser with free data -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z : Finset (Site C.size))

variable {n hn Z}

/-- **The fields `V_n` at which `U_{n,Z}` is defined form a closed set** (Core, `sec:free-data`,
`thm:minimiser`(i)), under the conclusion `MinimalOrbit` of `thm:minimiser` on `Z` and for every
`a^v_1 ≥ 0`: they are the fields with regular data
(`isAxialMinimiserDefined_iff_isRegularData`), and the data `M^i(Q^{s*}_n V_n)` are continuous in
`V_n` (`isClosed_setOf_isRegularData_cubeData`). -/
theorem isClosed_setOf_isFreeDefined (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : (P.freeSeq n hn Z).ContainsLayerBlocks Z) (hW : (P.freeSeq n hn Z).ContainsΩOneBonds Z)
    {B₃ : ℝ} (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v) :
    IsClosed {V | P.IsFreeDefined 𝔱 n hn Z V} := by
  simp only [IsFreeDefined, isAxialMinimiserDefined_iff_isRegularData hRM hWL hW H ha₁]
  exact isClosed_setOf_isRegularData_cubeData C P.hr _ Z hn (P.freeSeq_Ω_succ n hn Z) P.a₁v

/-- **`U_{n,Z}` is continuous up to gauge where it is defined, if the critical fields form a closed
set** (Core, `thm:minimiser`, `sec:free-data`): the conclusion of `isFreeMinimiserContinuous` under
the further hypothesis `hC` that the critical fields of `𝔘_Z(ε₀)` (`regularCriticalFields`) form a
closed set, for some `ε₀ ≥ min {a^v_0, B₃ a^v_1}`, for instance `ε₀ = B₃ a^v_1`.  For `ε₀` below a
number which depends on `L` and `G` only, `4L ≤ 27 M_c` and `Z` with upstream's `SupportCollar`,
`hC` is `exists_isClosed_setOf_supportedCriticalField`. -/
theorem isFreeMinimiserContinuous_of_isClosed_regularCriticalFields
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : (P.freeSeq n hn Z).ContainsLayerBlocks Z) (hW : (P.freeSeq n hn Z).ContainsΩOneBonds Z)
    {B₃ : ℝ} (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (hO : ∀ V, constraintSet P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v V ⊆
      avgDomainOn P.hr (P.freeSeq n hn Z) Z V)
    {ε₀ : ℝ} (hε₀ : min P.a₀v (B₃ * P.a₁v) ≤ ε₀)
    (hC : IsClosed (regularCriticalFields (P.freeSeq n hn Z) Z P.hG ε₀)) :
    P.IsFreeMinimiserContinuous 𝔱 n hn Z where
  isClosed := P.isClosed_setOf_isFreeDefined 𝔱 hRM hWL hW H ha₁
  continuousOn_plaqDev p :=
    (continuousOn_comp_axialMinimiser_of_isClosed hRM hWL hW H ha₁ hO hε₀ hC
      (P.freeSeq_Ω_succ n hn Z) (fun _ hi ↦ continuous_cubeData_of_le C P.hr hn hi)
      ((continuous_plaqDev p).comp (SupportField.continuous_extend 1))
      fun _ hu U ↦ hW.plaqDev_extend_gauge hu 1 U p).mono fun _ hV ↦ hV.1

variable (n hn Z)

/-- **The plaquette deviations of `U_{n,Z}` are continuous where it is defined** (Core,
`thm:minimiser`; the proof of `lem:step-term`), under the hypotheses of `measurable_freeMinimiser`:
the conclusion `MinimalOrbit` of `thm:minimiser` on `Z` makes the minimal configuration unique up to
gauge where the data are regular, so that its gauge invariant plaquette deviations are determined by
the data.

**Owed, and possibly false as stated.**
`isFreeMinimiserContinuous_of_isClosed_regularCriticalFields` proves it if the critical fields of
`𝔘_Z(ε₀)` form a closed set, for some `ε₀ ≥ min {a^v_0, B₃ a^v_1}`.  That is known
(`exists_isClosed_setOf_supportedCriticalField`) for `ε₀` below a number `c(L, G)`, for
`4L ≤ 27 M_c` and for `Z` with upstream's `SupportCollar`.  The Core's `thm:minimiser` has the
counterparts of the three, `B₃ a^v_1 ≤ c_b`, `RM ≥ 4L` and the collar of a support; none is a
hypothesis here (there is only `2L ≤ 27 M_c`).  Without them the statement is not known and may
fail: at a limit field where `Q(U)` is not onto, we do not know that `U` is critical.  No
counterexample is known. -/
theorem continuousOn_plaqDev_freeMinimiser [NeZero N] [ConnectedSpace G.carrier]
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : (P.freeSeq n hn Z).ContainsLayerBlocks Z) (hW : (P.freeSeq n hn Z).ContainsΩOneBonds Z)
    {B₃ : ℝ} (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (hO : ∀ V, constraintSet P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v V ⊆
      avgDomainOn P.hr (P.freeSeq n hn Z) Z V) (p : Site C.size × Fin 4 × Fin 4) :
    ContinuousOn (fun V ↦ plaqDev ((P.freeMinimiser 𝔱 n hn Z V).extend 1) p)
      {V | P.IsFreeDefined 𝔱 n hn Z V} := by
  -- the closedness of the critical fields, from which the reduction proves this, is missing
  have _ := @isFreeMinimiserContinuous_of_isClosed_regularCriticalFields
  sorry

/-- **`U_{n,Z}` is continuous up to gauge where it is defined** (Core, `thm:minimiser`; the proof of
`lem:step-term`), under the hypotheses of `measurable_freeMinimiser`: the conclusion `MinimalOrbit`
of `thm:minimiser` on `Z`, which makes the minimal configuration unique up to gauge where the data
are regular.  The set where it is defined is closed (`isClosed_setOf_isFreeDefined`); the continuity
of the plaquette deviations is `continuousOn_plaqDev_freeMinimiser`, which is owed and may be false
as stated, since the hypotheses `B₃ a^v_1 ≤ c_b`, `RM ≥ 4L` and the collar of a support of the Core
are missing. -/
theorem isFreeMinimiserContinuous [NeZero N] [ConnectedSpace G.carrier]
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : (P.freeSeq n hn Z).ContainsLayerBlocks Z) (hW : (P.freeSeq n hn Z).ContainsΩOneBonds Z)
    {B₃ : ℝ} (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (hO : ∀ V, constraintSet P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v V ⊆
      avgDomainOn P.hr (P.freeSeq n hn Z) Z V) :
    P.IsFreeMinimiserContinuous 𝔱 n hn Z where
  isClosed := P.isClosed_setOf_isFreeDefined 𝔱 hRM hWL hW H ha₁
  continuousOn_plaqDev := P.continuousOn_plaqDev_freeMinimiser 𝔱 n hn Z hRM hWL hW H ha₁ hO

end CubeTestParams

end WilsonLoop

end CoreLean

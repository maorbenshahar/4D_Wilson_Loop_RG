module

public import CoreLean.WilsonLoop.Core.RIntegratedTop
public import CoreLean.WilsonLoop.Core.TrivialStepTerm
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral

/-!
# The terms of `ϱ^h_n` with the label of `ℓ₀` at the trivial field — [WL] `eq:flat-value-ratio`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`lem:flat-values`) divides by `N_j[1](1; ℓ₀) = exp A_j(1) > 0`, the value at `V_j = 1` of the part
of the density with the label `ℓ₀` of the trivial term (`sec:reference-gas`: "its reference data,
the trivial field, lie in the support of all its test functions").  In the Lean densities this part
is carried by several terms (`Density.labelPart`): the new term of the trivial term with
`Ω = Λ = 𝕋`, and the terms which the `𝐑`-operation forms from a term with large fields all of whose
components it treats in the first class (`Label.rLabel`).  The block field of each of them is a
measure-preserving coordinate of its fields (`DensityTerm.ComponentForm.blockEquiv`), so that the
value of the part is the sum of the values at the trivial field of representatives of their
integrands continuous there (`Density.hasLabelValue_top`).  This file states what the value needs
of these terms in the densities of a history: that their integrands have such representatives, and
that one of them, the term of the trivial term, is itself continuous and positive there.

## Main definitions

* `HistoryTests.StepIdentitySetting.fibreReach`: the block fields of the order `n + 1` in the
  interior of the set `𝒲` of a step whose fluctuations land in a given region almost surely.
* `ParameterConstants.TubeSetting.historyBlockEquiv`: the block coordinate of a term of `ϱ^h_n` with
  the label of `ℓ₀`, from its component form (`historyForm`).
* `ParameterConstants.TubeSetting.topReach`: the region which the fluctuations of the steps of the
  terms with the label of `ℓ₀` reach, by recursion on the order.

## Main statements

* `RunData.hasContinuousPositiveTopTerm_next`: the operation keeps a term with the label of `ℓ₀`
  continuous on a region and positive at a block field.
* `TubeSetting.one_mem_topReach`: the trivial field lies in the region (`sorry`).
* `TubeSetting.exists_continuousAt_ae_eq_integrand_historyDensity_top`: the integrands of the
  terms of `ϱ^h_n` with the label of `ℓ₀` are almost everywhere equal to functions continuous on the
  region (`sorry`).
* `TubeSetting.continuousAt_integrand_step_univ_historyDensity`: the step carries the continuity
  of the term of the trivial term on the region (`sorry`).
* `TubeSetting.hasContinuousPositiveTopTerm_historyFresh`: the step carries the continuity on the
  region and the positivity at the trivial field.
* `TubeSetting.hasContinuousPositiveTopTerm_historyDensity`: the integrand of one term with the
  label of `ℓ₀`, the term of the trivial term, is continuous on the region and positive at the
  trivial field, by induction on the order.

## Implementation notes

* **Several terms with the label of `ℓ₀`.**  The `𝐑`-operation of the order `n` may treat every
  component of the region of large fields of a term in the first class (Core, `def:r-operation`);
  the new label is then that of `ℓ₀` (`Label.rLabel`: `Λ_j ∪ 𝒵 = 𝕋`).  So at the orders at which the
  operation is active (`OperationParams.IsActive`) the term of the trivial term is not the only term
  with the label of `ℓ₀`, and the value is the sum over these terms.  [WL] and the Core index the
  terms by their labels and speak of the term `ℓ₀`, the sum.
* **A representative continuous at the trivial field is asked of every term.**  The source asserts
  the value of the whole part, `exp A_j(1)` (Supplement `S-prop:flat-values`: the density of the
  part at `V_j = 1`); that each of its terms has a density continuous at the trivial field is
  stronger, and is the form in which the Lean value is computed (`Density.hasLabelValue_top`).  It
  is asked of a representative, not of the integrand itself: the integrands of the terms formed by
  the `𝐑`-operation with components in the first class read data which
  `ROperationData.IsConstruction` determines only almost everywhere, and their values at the single
  trivial field depend on the choice of these data.
* **Pointwise for the term of the trivial term.**  Its integrand reads no such data: the minimiser
  of the step is the unique minimiser of `thm:minimiser` on regular data (`axialMinimiser`), the
  reference field is continuous on `𝒲` (`IsStepReferenceFamily`), and the setting of the fibre
  (`StepIdentitySetting.componentFibre`) replaces the data and the fixed field of the chosen setting
  by those of the fibre.  Its continuity is that of the function `Φ` which the step at the next
  order reads (`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`); it
  agrees there with its representative (`ContinuousAt.eq_of_ae_eq`).
* **The region.**  The continuity at the trivial field alone is not carried by a step: the new
  integrand at `W` integrates the old term over the fluctuations `A` with
  `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, at the fields `V_n(A; W)` of the fibre of `W`, which leave every
  small neighbourhood of `V_n = 1`, and the fibres of distinct `W` are disjoint (a bounded `Φ` equal
  to `1` near `V_n = 1` and raised on the fibres of a dense null set of `W` makes the new integrand
  discontinuous at `W = 1`).  The continuity is therefore carried on the region `topReach` of the
  block fields from which almost every chain of fluctuations stays in the interior of the sets
  `𝒲`: its complement plays the part of a closed set off which the term is continuous, and which
  the fibres of the next step meet in a null set.  The order `0`, the operation and the positivity
  at the trivial field are proved; the continuity carried by the step and the membership of the
  trivial field in the region are the open parts.

## References

* [WL] `sec:reference-gas`, `lem:flat-values`, `eq:flat-value-ratio`; Supplement
  `S-prop:flat-values`; Core `def:r-operation`, `lem:step-term`, `thm:inductive`(i).
-/

@[expose] public section

open MeasureTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **One step of the construction keeps a term without large fields continuous on a region and
positive at a block field once the fresh density has one** (Core, `def:r-operation`; [WL]
`sec:reference-gas`): the operation `𝐑` of the order `n + 1` acts on the small and old components of
the terms of `F T ϱ` (`RunData.oldComponents`), of which a term with the label of `ℓ₀` has none
(`Label.smallOldComponents_eq_empty_of_Z_eq_empty`), so that it has integrals of the construction
(`HasROperationData.of_eq_empty`) and is not dropped, and the new term formed from it is the old
one in the block coordinate (`Density.HasContinuousPositiveTopTerm.rCoreMeanOn`). -/
theorem RunData.hasContinuousPositiveTopTerm_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {U : Set (GField G (C.cellNum (n + 1)))}
    {V : GField G (C.cellNum (n + 1))}
    (h : (𝔇.fresh f hk a).HasContinuousPositiveTopTerm hk (𝔇.freshForm f hk a) U V) :
    (𝔇.next f hk 𝔥 a).HasContinuousPositiveTopTerm hk (𝔇.nextForm f hk 𝔥 a) U V := by
  have hS : ∀ i, 𝔇.oldComponents f hk 𝔥 a i ⊆
      ((𝔇.fresh f hk a).term i).label.smallOldComponents (𝔇.op (n + 1)).toOperationParams :=
    Density.markedOldComponents_subset
  refine h.rCoreMeanOn _ _ _ _ _ _ _ (fun i hi ↦ ?_) hS _
  have : Nonempty ((𝔇.fresh f hk a).term i).Field :=
    ⟨((𝔇.freshForm f hk a i).blockEquiv (Label.Z_eq_empty_of_eq_top hi)).symm V⟩
  exact DensityTerm.ComponentForm.HasROperationData.of_eq_empty _ <| Finset.subset_empty.1 <|
    Label.smallOldComponents_eq_empty_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi) ▸ hS i

/-! ### The region which the fluctuations of the trivial term reach -/

namespace HistoryTests.StepIdentitySetting

variable {C : CubeSystem} {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The block fields whose fluctuations land in a region** (Core, `thm:step-identity`,
`lem:step-term`; [WL] `sec:reference-gas`), for a region `Ω_{n+1}` of the step and a set `U` of
fields of the order `n`: the block fields `V` of the order `n + 1` such that at every field
`V^{out}_n` and every field `W` on `𝖼(Ω_{n+1})` with `(W, M(V^{out}_n)) = V` (`stepNewField`), `W`
lies in the interior of the set `𝒲` of the step (`regularSet`), and the field `V_n(A; W)` of the
step (`stepField`, `eq:step-field`) lies in `U` for almost every fluctuation `A` of the domain
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the integral over `A`.

These are the block fields at which the new term is continuous once the old one is continuous on
`U`: the factor `𝟏_{W ∈ 𝒲}` is `1` near `W`, and the integral over `A` of the old term at
`V_n(A; W)` is continuous at `W` by dominated convergence, since `V_n(A; W)` is continuous in `W`
on `𝒲` (`continuousOn_stepField`) and the old term is continuous at almost every point of the
fibre.  The complement of `U` is the set off which the old term is continuous, and the condition
asks that the fibre meet it in a null set. -/
def fibreReach (Ω : ℓ.newRegions hk) (U : Set (GField G (C.cellNum n))) :
    Set (GField G (C.cellNum (n + 1))) :=
  {V | ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse →
      G.carrier), H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout) = V →
    w ∈ interior (T.regularSet Ω Vout) ∧
      ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
        H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈ U}

/-- The block fields whose fluctuations land in a region grow with the region. -/
theorem fibreReach_mono (Ω : ℓ.newRegions hk) {U U' : Set (GField G (C.cellNum n))}
    (h : U ⊆ U') : T.fibreReach Ω U ⊆ T.fibreReach Ω U' :=
  fun _ hV Vout w hw ↦ ⟨(hV Vout w hw).1, (hV Vout w hw).2.mono fun _ hA ↦ h hA⟩

end HistoryTests.StepIdentitySetting

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The block coordinate of a term of `ϱ^h_n` with the label of `ℓ₀`** ([WL], the proof of
`lem:flat-values`: "on the trivial term the operation `𝐓_j` holds no integrations"): the block
coordinate of its component form `historyForm` (`DensityTerm.ComponentForm.blockEquiv`), which is
the map to `V_n` and carries the measure of the term to the Haar measure. -/
abbrev historyBlockEquiv {n : ℕ} (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ((S.historyDensity 𝔇 β x n hn).term i).Field ≃ᵐ GField G (S.cubeSystem.cellNum n) :=
  (S.historyForm 𝔇 β x n hn i).blockEquiv (Label.Z_eq_empty_of_eq_top h)

/-- **The region which the fluctuations of the terms with the label of `ℓ₀` reach** ([WL]
`sec:reference-gas`: the trivial field lies "in the support of all its test functions, so that the
identities of Section `sec:inductive-class` hold there"; Core `thm:step-identity`,
`lem:step-term`): all block fields at the order `0`, and at the order `n + 1` the block fields from
which the fluctuations of the step of every term of `ϱ^h_n` with the label of `ℓ₀` land in the
region of the order `n` (`StepIdentitySetting.fibreReach` at the region `Ω_{n+1} = 𝕋`), with the
step data of the run (`RunData.stepData`) and the setting of the fibre of the fields of the
components (`StepIdentitySetting.componentFibre`, which fixes the data and the fixed field of the
setting to those of the fibre).

It is the region on which the continuity of the term of the trivial term is carried from one order
to the next (`hasContinuousPositiveTopTerm_historyFresh`).  That it contains the trivial field is
`one_mem_topReach`. -/
def topReach : (n : ℕ) → n ≤ S.k → Set (GField G (S.cubeSystem.cellNum n))
  | 0, _ => Set.univ
  | n + 1, hn => {V | ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn,
      ∀ (i : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).Index)
        (h : ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label =
          Label.top S.cubeSystem n (Nat.le_of_succ_le hn)) (φ : (σ.componentForm i).Fields),
        V ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreReach (Label.univRegion (Label.Λ_eq_univ_of_eq_top h))
            (topReach n (Nat.le_of_succ_le hn))}

@[simp]
theorem topReach_zero (h0 : 0 ≤ S.k) : S.topReach 𝔇 β x 0 h0 = Set.univ :=
  rfl

/-- **The trivial field lies in the region which the fluctuations of the trivial term reach** ([WL]
`sec:reference-gas`: "its reference data, the trivial field, lie in the support of all its test
functions, so that the identities of Section `sec:inductive-class` hold there"; Core
`thm:step-identity`, `lem:old-tests`): at every order `n ≤ k`, `V_n = 1` is a block field from which
almost every chain of fluctuations of the steps of the terms with the label of `ℓ₀` stays in the
interior of the sets `𝒲` of the steps (`topReach`).

`sorry`.  The source states the membership of the trivial field in the supports of the tests and
does not discuss the fluctuations; that they stay, up to a null set, in the interior of the regular
sets is what makes the value of the term at the trivial field a limit of its values nearby. -/
theorem one_mem_topReach (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    1 ∈ S.topReach 𝔇 β x n hn := by
  have _ := @HistoryTests.StepIdentitySetting.one_mem_regularSet
  have _ := @HistoryTests.StepIdentitySetting.fibreField_one
  sorry

/-- **The terms of `ϱ^h_n` with the label of `ℓ₀` have densities continuous on the region which the
fluctuations reach** (Supplement `S-prop:flat-values`: `N_j[1](1; ℓ₀)` is "the density, with
respect to the Haar measure of `V_j`, of the part of it which carries the label `ℓ₀`, at
`V_j = 1`"; [WL] `sec:reference-gas`, the proof of `lem:flat-values`; Core `thm:inductive`(i)): the
integrand of every term with the label of `ℓ₀`, read in its block coordinate (`historyBlockEquiv`),
is almost everywhere equal to a function continuous at every block field of `topReach`, which
contains `V_n = 1` (`one_mem_topReach`).

`sorry`.  This is stronger than the source, which asserts the density of the whole part at
`V_n = 1`: it asks it of each of the Lean terms which carry the part (see the module docstring),
and on the region of the fluctuations, the form in which it is carried by the steps
(`hasContinuousPositiveTopTerm_historyFresh`).  It is stated through a representative, not as the
continuity of the integrand itself, because the integrand of a term which the `𝐑`-operation forms
by treating all the components of a term in the first class (`ROperationData.rCoreTerm`) reads the
densities of the integrals of the operation (`HasROperationData.data`), which
`ROperationData.IsConstruction` determines only almost everywhere. -/
theorem exists_continuousAt_ae_eq_integrand_historyDensity_top (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index)
    (h : ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn) :
    ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
      (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x hn i h).symm V)) =ᵐ[haarField G _] g ∧
      ∀ W ∈ S.topReach 𝔇 β x n hn, ContinuousAt g W := by
  sorry

/-- **The step keeps the term of the trivial term continuous on the region of the fluctuations**
(Core, `lem:step-term`, `def:step-operation`, `thm:step-density`; [WL] `sec:reference-gas`): if a
term of `ϱ^h_n` with the label of `ℓ₀` is continuous on `topReach n` in its block coordinate, the
term of `F T ϱ^h_n` of the index `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of it, which has the label of
`ℓ₀` (`Density.label_mulFactor_step_univ`), is continuous on `topReach (n + 1)` in its block
coordinate, for the step data of the run and any coefficient `a` of the factor `F`.

`sorry`.  The new integrand at a block field `W` integrates the old term over the fluctuations `A`
at the fields `V_n(A; W)` of the fibre of `W`, which for `W` in `topReach (n + 1)` lie in
`topReach n` for almost every `A`, with `W` in the interior of `𝒲`: dominated convergence (`Φ` is
bounded, `exists_norm_reducedIntegrand_historyDensity_le`), with `V_n(A; W)` continuous in `W`
(`HistoryTests.continuousOn_stepField`) and the factors of the step continuous there (the tests,
the Jacobian, `stepJacobianRatio`, the reference field of the setting, continuous on `𝒲` by
`IsStepReferenceFamily`, and the minimiser of the factor `F`, unique on regular data). -/
theorem continuousAt_integrand_step_univ_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {σ : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).StepData 𝔇.c hn}
    (hσ : σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn) (a : ℝ)
    {i : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).Index}
    (h : ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label =
      Label.top S.cubeSystem n (Nat.le_of_succ_le hn))
    (hc : ∀ W ∈ S.topReach 𝔇 β x n (Nat.le_of_succ_le hn), ContinuousAt (fun V ↦
      ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).integrand
        ((S.historyBlockEquiv 𝔇 β x (Nat.le_of_succ_le hn) i h).symm V)) W)
    (f : ((((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).step σ).mulFactor a).term
      ⟨i, Label.univStepTermIndex (Label.Λ_eq_univ_of_eq_top h)⟩).ComponentForm) :
    ∀ W ∈ S.topReach 𝔇 β x (n + 1) hn, ContinuousAt (fun V ↦
      ((((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).step σ).mulFactor a).term
        ⟨i, Label.univStepTermIndex (Label.Λ_eq_univ_of_eq_top h)⟩).integrand
        ((f.blockEquiv (Label.Z_eq_empty_of_eq_top
          (Density.label_mulFactor_step_univ σ a h))).symm V)) W := by
  have _ := @HistoryTests.continuousOn_stepField
  have _ := @exists_norm_reducedIntegrand_historyDensity_le
  sorry

/-- **The step keeps a term with the label of `ℓ₀` continuous on the region of the fluctuations and
positive at the trivial field** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`;
[WL] `sec:reference-gas`): if a term of `ϱ^h_n` with the label of `ℓ₀` is continuous on
`topReach n` and positive at `V_n = 1` in its block coordinate, and `1 ∈ topReach n`, a term of the
fresh density `F_{n+1} T ϱ^h_n` with the label of `ℓ₀` is continuous on `topReach (n + 1)` and
positive at `V_{n+1} = 1` in its block coordinate (`RunData.freshForm`).

The term is the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` of the old one
(`Label.existsUnique_stepTermIndex_newΛ_eq_univ`, `Density.label_mulFactor_step_univ`), times the
factor `F` (`Density.mulFactor`), for the step data of the construction, which exist
(`exists_isConstruction_historyDensity`).  Its continuity is
`continuousAt_integrand_step_univ_historyDensity` (`sorry`); its positivity at the trivial field
follows from that of the old term and its continuity at `V_n = 1`
(`Density.integrand_mulFactor_step_univ_pos`, with the bounded factor of the step,
`stepData_factorHyp_historyDensity`). -/
theorem hasContinuousPositiveTopTerm_historyFresh (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (h : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).HasContinuousPositiveTopTerm
      (Nat.le_of_succ_le hn) (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn))
      (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) 1)
    (h1 : 1 ∈ S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)) :
    (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).HasContinuousPositiveTopTerm hn
      (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n))
      (S.topReach 𝔇 β x (n + 1) hn) 1 := by
  obtain ⟨i, hi, hc, hpos⟩ := h
  obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
    (S.exists_isConstruction_historyDensity 𝔇 β x hR hn (hnum n le_rfl))
  have hmem : σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn := hσ
  have hF := S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ hmem
  have hc1 := hc 1 h1
  rw [(S.historyForm 𝔇 β x n _ i).blockEquiv_eq_blockEquiv _ (σ.componentForm i)] at hc1 hpos
  unfold RunData.freshForm RunData.fresh
  rw [hσ]
  exact ⟨⟨i, Label.univStepTermIndex (Label.Λ_eq_univ_of_eq_top hi)⟩,
    Density.label_mulFactor_step_univ σ _ hi,
    S.continuousAt_integrand_step_univ_historyDensity 𝔇 β x hR hop hx hreg hn hnum hmem _ hi hc _,
    Density.integrand_mulFactor_step_univ_pos σ _ _ (hF i)
      (S.isPositive_historyDensity 𝔇 β x n _ i) hc1 hpos
      (DensityTerm.ComponentForm.toBlock_blockEquiv_symm _ _ _)⟩

/-- **The term of the trivial term is continuous on the region of the fluctuations and positive at
the trivial field** ([WL] `sec:reference-gas`: "its reference data, the trivial field, lie in the
support of all its test functions"; `eq:flat-value-ratio`: `N_j[1](1; ℓ₀) = exp A_j(1) > 0`): some
term of `ϱ^h_n` with the label of `ℓ₀` has, read in its block coordinate (`historyBlockEquiv`), an
integrand continuous at every block field of `topReach n` and positive at `V_n = 1`
(`Density.HasContinuousPositiveTopTerm`).

The source's value is that of the whole part with the label `ℓ₀`; here one term is asked to be
positive, the others being nonnegative, which is the form in which the positivity of the value is
computed (`Density.exists_hasLabelValue_top_pos`).  The term is that of the trivial term
(`Density.HistoryIndexing.HasSmallFieldTerm`, `Core/LabelNumbers.lean`), which passes through no
treated component, so that its integrand reads no data determined only almost everywhere and its
continuity can be asked pointwise.  The proof is an induction on the order: at the order `0` it is
the term of `ϱ₀`, continuous everywhere (`Density.hasContinuousPositiveTopTerm_initial`); the step
gives a term of the fresh density (`hasContinuousPositiveTopTerm_historyFresh`, with the continuity
`sorry`, at the trivial field of the region, `one_mem_topReach`, `sorry`), and the operation, which
treats no component of a term without large fields, keeps it (its weight `384^0 = 1`,
`RunData.hasContinuousPositiveTopTerm_next`). -/
theorem hasContinuousPositiveTopTerm_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (S.historyDensity 𝔇 β x n hn).HasContinuousPositiveTopTerm hn (S.historyForm 𝔇 β x n hn)
      (S.topReach 𝔇 β x n hn) 1 := by
  induction n with
  | zero => exact Density.hasContinuousPositiveTopTerm_initial _ hn _ _
  | succ n ih =>
    exact 𝔇.hasContinuousPositiveTopTerm_next
      (S.hasContinuousPositiveTopTerm_historyFresh 𝔇 β x hR hop hx hreg hn
        (fun j hj ↦ hnum j (Nat.lt_succ_of_le hj))
        (ih (Nat.le_of_succ_le hn) fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj))
        (S.one_mem_topReach 𝔇 β x hR hop hx hreg (Nat.le_of_succ_le hn)
          fun j hj ↦ hnum j (Nat.lt_succ_of_lt hj)))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean

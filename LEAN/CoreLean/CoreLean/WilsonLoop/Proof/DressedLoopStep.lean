module

public import CoreLean.WilsonLoop.Proof.DressedLoopStepInputs
public import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsGroups
public import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTwoRuns
public import CoreLean.WilsonLoop.Proof.InductiveStepData

/-!
# The inductive step of the dressed loops — [WL] `thm:inductive-step`, `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:inductive-class`)
carries the dressed loops of an ensemble from the step `n` to the step `n + 1` of the run
(`thm:inductive-step`), and by induction from the step `0` to every step
(`cor:dressed-every-step`).  The proof reads, at the step `n`, more than the clauses of
`def:dressed-loop` at that step (the production clauses of every earlier step, the holomorphy on
the domains of the production), and builds the dressed loop of a new term from those of the old
terms; the induction is therefore made in the strong class (`Proof/FullyDressedRun.lean`), one new
term at a time (`ChainRunSetting.InductiveStepData`), and the class of [WL] at every step follows by
forgetting.

The setting and the data of the step are in `Proof/InductiveStepData.lean`.

## Main statements

* `ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop`: **[WL]
  `thm:inductive-step`** in the strong class, at one new term, with the step factors of the
  construction recovered from the run (`sorry`).
* `ParameterConstants.TubeSetting.exists_isEnsembleFullyDressedAt`: the induction in the strong
  class: at every step there are fully dressed forms on the terms.
* `ParameterConstants.TubeSetting.exists_isEnsembleDressedAt`: **[WL] `cor:dressed-every-step`**,
  structural part, by forgetting.

## Implementation notes

* **The normalisation crosses the operation.**  The step factor `κ_{n+1}(C, χ)` of the
  construction has a part of the step and a part of the `𝐑`-operation of the step `n + 1`
  ([WL] `def:step-factor`, `prop:r-flat-part`; `StepCoefficients.stepMass`), while the factor which
  the operation carries is a mean of the factor of the step (`Density.rCoreMeanFactorOn`), so that
  it carries scalars through.  The dressed loops of `F_{n+1} T ϱ^h_n` before the operation have the
  normalisation of the step alone, which the step factors of a general RG construction do not
  determine; the bounds before the operation are
  `ParameterConstants.TubeSetting.runBoundsBeforeOperation`.
* **The normalisation is recovered.**  The inductive step is stated with the step factors
  recovered from the words of the run, for RG constructions whose step factors are those; see the
  docstring of `ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop`.

## References

* [WL] `thm:inductive-step`, `cor:dressed-every-step`, `eq:carried-step`, `def:step-factor`,
  `eq:recover-step`, `sec:normalisation`, `prop:r-flat-part`, `sec:large-field-step`,
  `sec:assembly`.
* Supplement `S-prop:ensemble-operation`, `S-prop:operation-groups`.
-/

@[expose] public section

open Finset Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ}

/-- **[WL] `thm:inductive-step`, in the strong class, at one new term** (`sorry`): for the
constants `C` of the construction chosen before `γ` whose exponents satisfy the conditions of
stage 0 of [WL] `app:constants` (`ConstructionExponents.IsStageZero`), and every `Λ_* ≥ 2` with
`L ≥ L₀(Λ_*)`, there are a positive nonincreasing bound `γ_♯(c)` on the coupling `γ_q` of the
stopping scale and constants of the class as a nondecreasing function of `c_𝒞`, such that for all
small `γ`, for every chain run `Z` of the constants `C` at `γ`, every level `q`, every ensemble `𝒞`
on `𝕋_q`, every step `n + 1 ≤ k` and all data of the inductive step at a new term
(`ChainRunSetting.InductiveStepData`: an RG construction in the setting of the inductive step whose
step factors are those recovered from the run, and forms of the step `n` in the strong class with
the carried loop as their values, whose regular groups are groups of such forms on terms without
large-field regions), the new term has a form in the strong class whose value is the loop carried
to it (`InductiveStepData.IsNewForm`; the loop is a dressed loop of the step `n + 1` in the strong
class, `IsNewForm.isFullyDressedLoop`), with the bounds of the run at every step and the
normalisation `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`: that of the step `n`, times the step factors
`κ_{n+1}(C_i, χ_i)` recovered from the words of the run
(`ParameterConstants.ChainRun.recoveredStepFactor`); and the regular groups of this form are
groups, with the same data, of such a form of the same step at a term without large-field regions
(`InductiveStepData.HasNewFlatRegularPart`, [WL] `prop:old-regions`(ii) at the step `n + 1`).
For the construction `D.rg` this is its normalisation `κ^{(n+1)}` at the step `n + 1`
(`ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`), and the induction is
`exists_isEnsembleFullyDressedAt`; the class of [WL] at every step follows by forgetting
(`exists_isEnsembleDressedAt`), whose docstring discusses the quantifiers and the hypotheses.

**The proof in [WL]** (`sec:inductive-class`), for a term of `𝐑 F_{n+1} T ϱ^h_n`:
1. the conditions on the constants for small `γ`, `γ_q` (`app:conditions`;
   `eventually_stepConditions`: `eq:expansion-condition` and
   `eq:count-conditions`, for large `κ₁` and then small `γ`; the conditions which read numbers of
   the Core not yet in Lean are listed in `Proof/InductiveStepConditions.lean`);
2. the step identity (`prop:step-identity`: the new factor is `⟨F⟩`) and its dependence on the
   outer variables through `σ_n` (`lem:outer-conditional`);
3. the expansion of the words (`lem:word-expansion`) and of the marked polymers
   (`prop:marked-polymers`), `eq:pre-grouping`;
4. the regrouping (`def:groups-of-step`, `prop:regrouping`), convergent by `thm:size-bound` on the
   term without large-field regions, by `prop:collar-size`, `prop:collar-count` at a new region,
   and by `prop:old-regions`(i) at the earlier regions;
5. the bound of the old sum `𝖤_n` (`lem:cross-wrapping`(iii)); it reads
   `‖Y_W‖_{(n)} ≤ ‖Y_W‖_{(j)} ≤ S_W`, a supremum over the whole space of the step, while the
   strong class bounds `S_W` by the supremum over `𝒟_W` only
   (`FullDressedLoopForm.IsFullyDressed.productionSup_add_le`): the space of the step has to be
   defined (restrictions of the points of the constructions of the term) and the clause joined
   before this lemma;
6. the split at the reference data and the resummation of the hard core into `Q_{n+1}`, `𝓔_{n+1}`
   and the step factor ([WL] §6: the exact factorisation, `thm:flat-part`): the new form;
7. the clauses of `def:dressed-loop` at the step `n + 1`, and those of the strong class: (i) from
   `lem:group-covering`, `lem:coarse-cubes`, `lem:root-bound`; (ii) from `prop:carried-real`,
   `prop:new-deviation`, `lem:cross-wrapping`, `prop:region-attached`, `prop:collar-groups`,
   `prop:old-regions`; (iii) from `lem:new-insertions`, `lem:space-inclusion`; (vii) from
   `lem:group-covering`, `cor:production-bound`, `prop:carried-sup`;
8. on a term with large-field regions the regular groups are groups of the term without them
   (`prop:interior-groups`, `prop:old-regions`(ii)).  [WL] proves `prop:old-regions`(ii) by
   induction on the step, reading it at the step `n`: the hypothesis gives each old form a flat
   witness, a fully dressed form on a term without large-field regions which contains its regular
   groups with the same insertions, flat values, coefficients `b_W` and sizes `S_W`
   (`InductiveStepData.hasEnsembleFlatRegularParts_oldForm`), and the conclusion asks the same of
   the new form at the step `n + 1`, the witness being a new form of the same step at a flat term
   (`InductiveStepData.withNewIndex`, which exists by `InductiveStepData.exists_noLargeFields`):
   the new form at the flat child of the old witness, by the steps 2–7 on that term;
9. at an `𝐑`-step the operation (Supplement `S-lem:letter-pieces`, `S-prop:ensemble-operation`,
   `S-lem:marked-seeds`, `S-prop:operation-groups`);
10. the normalisation: the step factor of 6 is the recovered one
   (`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).

**The outer variables.**  The real configurations carry the outer variables of the term, and the
decrease of the real configurations of the new form (on the term without large-field regions) asks
the real points of the new term among those of the old forms.  The terms of the run as formed now
have no outer variables (`RunData.outerVariables_run_eq_zero`, debt #920), so that this is the
decrease of the backgrounds (`lem:background-averages`).  Once the outer variables of the Core are
formed, it needs the insertions of the regular groups to be independent of the outer fields ([WL]
`prop:old-regions`(iii): "these insertions do not depend on the outer fields"), a clause still to
be added to the strong class with the attached masses.

**The hypotheses against [WL].**  [WL] assumes the ensemble dressed at the step `n`; its proof reads
the production clauses of every step `j ≤ n` (`prop:carried-sup`, `prop:old-regions`,
`lem:cross-wrapping`(ii)), the holomorphy of the insertions on the domains `𝒟_W` of their
production and the vanishing of the deviation species at the reference data, which are the strong
class (`FullDressedLoopForm.IsFullyDressed`), and `prop:old-regions`(ii) at the step `n`, which is
the flat clause of step 8 (`TubeSetting.HasEnsembleFlatRegularParts`).

**The normalisation** ([WL] `def:step-factor`, `eq:recover-step`, `sec:normalisation`).
`def:step-factor` defines `κ_{n+1}(C, χ) = exp(Σ_v N_v(C) m_v + Σ_c z_{v_c,w_c})` with coefficients
per traversal and per corner which depend on neither the loop, the term nor the torus
(`StepCoefficients`), and the paragraph before `eq:recover-step` reads it off the words of the run
(`thm:flat-part`, `prop:r-flat-part`: the ratios of the words factorise with these coefficients,
`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).  The statement names the recovered
factor, a number which the run determines, and quantifies no coefficients; it is no weaker for
that.  The recovered factor is a limit (`limUnder`, through `LoopFunctional.recoveredStepFactor`),
so a proof includes [WL]'s recovery claim: the limit converges, to the step factor of
`def:step-factor` (were the limit not to exist the statement would no longer be [WL]'s, not that it
would be false).  The step factors of `D.rg` are the recovered ones at every step
(`hasRunRecoveredStepFactorsAt`), which the step `n` reads: for a foreign normalisation `E_const`
would absorb the logarithm of a ratio which no hypothesis bounds within the budget of the step.

**The order of `C_𝐑` and `C^𝐑_cr`.** [WL] `app:constants` chooses the production constant
`C_𝐑` first, then `C^𝐑_cr ≥ 2 C_𝐑` for the cross groups in `eq:cross-bound`
(`lem:cross-wrapping`(i), `DressedRunConstants.CRcr`), then the remainder constants
`C^R_E`, `c^R_E`, `C^{𝐑×}_E`. Supplement `S-prop:operation-groups`(iv) makes `C_𝐑` depend
only on the construction, `Λ_*` and the input bounds of the class. -/
theorem exists_isFullyDressedLoop_newLoop [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
        (h : n + 1 ≤ Z.k) (D : Z.InductiveStepData Λstar γs (c E.repConst) q E n h),
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  -- The dressed loop at a new term — [WL] `thm:inductive-step`.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_matched_decomposition
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_families_on_covers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_history_prefixes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_word_expansion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_localisation_radii
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_move_field_locality
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_tensor_members
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_tensor_radius
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_member_radius
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_polymers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_weight_rate
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_width
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_separated_regions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_interior_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_region_attachment
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_deviation_tail
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_reach
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regular_species
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_supremum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_species_production
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_norm
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_loop_distance
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cross_wrapping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_reduced_rates
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_space_inclusion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_radius
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_pairs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_bounds_before_operation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_old_forms
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_gauge
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_background_averages
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_new_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_outer_variables
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_polarisation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_history_coefficient
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_loop
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_torus_consistency
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_lifted_cutoffs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_trivial_marks
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_torus_margin
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_conditions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_term
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_witness
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_term_majorant
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_history_payment
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_attached_carry
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carried_supremum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_flat_history
  -- Groups of the step — [WL] `def:groups-of-step`, `prop:regrouping`.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_connected_sets
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_size_bound
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_new_insertions
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_merge_classes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_local_validity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_coarse_cubes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cube_set_sizes
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_step_loops
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_member_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_root_reduction
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_old_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_merging
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_occurrence_regrouping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_arcs
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_covering
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_polymer_vertices
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_group_weight
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_compatible_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regrouping
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_terms
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_marked_groups
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_term_factors
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_vacuum_occurrences
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_carriers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_pre_grouping_sum
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cluster_numbers
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_letter_pieces
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_piece_locality
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_operation_expansion
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_activity
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_collar_occurrences
  -- Comparison of two runs — Supplement `def:two-run-step`.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_run_calculus
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_curvature_term
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_moved_average
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_tensor_divergence
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_shell_reduction
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_block_kernels
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_cell_cancellation
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_scaled_activities
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_data_operators
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_local_data_operators
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_form_lift
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_scalar_defect_bounds
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_scalar_defect_gauge
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_chart_source
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_localised_artefact
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_scalar_defect_sources
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_holder_landau
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_run_linearising
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_parameter_fields
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_run_remainder
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_run_integrals
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_affine_counterterms
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_straight_lift
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_change_of_base
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_lattice_products
  sorry

/-- **[WL] `cor:dressed-every-step` in the strong class**: with the bound `γ_♯` and the constants
`c(c_𝒞)` of `exists_isFullyDressedLoop_newLoop`, for all small `γ`, every RG construction in the
setting of the inductive step whose step factors are those recovered from the run, and the Lie
input, there are at every step `n ≤ k` forms on the terms of `ϱ^h_n` which are fully dressed loops
of the ensemble (`IsEnsembleFullyDressedAt`), with the bounds of the run and the normalisation
`Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the construction.

The regular groups of the forms are groups, with the same data, of fully dressed forms on terms
without large-field regions (`HasEnsembleFlatRegularParts`, [WL] `prop:old-regions`(ii)).

The proof is the induction of [WL]: at the step `0` the forms without groups
(`isEnsembleFullyDressedAt_leading`), their own flat witnesses
(`hasEnsembleFlatRegularParts_leading`); at the step `n + 1`, on every new term, a form of
`exists_isFullyDressedLoop_newLoop` for fully dressed forms of the step `n` with flat witnesses,
with the normalisation of the construction
(`ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`).  The forms
are chosen at each step and on each term on its own (see the implementation notes of
`Proof/FullyDressedRun.lean`). -/
theorem exists_isEnsembleFullyDressedAt [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F, Z.setting.IsEnsembleFullyDressedAt rg
        Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n hn F ∧
        Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq (c E.repConst) q
          hZ.isLevel.le E hG n hn F := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isFullyDressedLoop_newLoop C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n
  induction n with
  | zero =>
    exact fun h ↦ ⟨_, Z.setting.isEnsembleFullyDressedAt_leading rg Z.run Z.setting_eq _ q _ E hG h,
      Z.setting.hasEnsembleFlatRegularParts_leading rg Z.run Z.setting_eq _ q _ E hG h⟩
  | succ n ih =>
    intro h
    obtain ⟨F, hF, hflat⟩ := ih (Nat.le_of_succ_le h)
    have hD p := hc hγ Z q E n h
      { rg, isInductiveStepSetting := hZ, hasRunRecoveredStepFactorsAt := hκ, lieInput := hG,
        oldForm := F, isEnsembleFullyDressedAt_oldForm := hF,
        hasEnsembleFlatRegularParts_oldForm := hflat, newIndex := p }
    refine ⟨fun p ↦ (hD p).choose, fun p ↦ ?_, fun p ↦ ?_⟩ <;> rw [hZ.ensembleStepFactor_succ hκ h]
    exacts [(hD p).choose_spec.1, (hD p).choose_spec.2.hasFlatRegularPart]

/-- **[WL] `cor:dressed-every-step`, dressed loops at every step, structural part**: for the
constants `C` of the construction chosen before `γ` (stage 0 of [WL] `app:constants`) and every
`Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`, there are a positive nonincreasing bound `γ_♯(c)` and constants of the
class as a nondecreasing function of `c_𝒞`, such that for all small `γ`, every RG construction and
every chain run in the setting of the inductive step (`ChainRunSetting.IsInductiveStepSetting`)
whose step factors are those of the construction recovered from the run, the ensemble is dressed at
every step `n ≤ k`, with the normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the step factors of the
construction and the bounds of the run.
The constants depend on `C`, `P`, `M_c`, `O`, `Hc`, `Λ_*` and `c_𝒞` only, and not on `γ`, the RG
construction, the tube, the cutoff, the run, the torus, the level, the number of loops or the
loops.  The proof is [WL]'s induction, made in the strong class
(`exists_isEnsembleFullyDressedAt`, with the inductive step `exists_isFullyDressedLoop_newLoop`),
and forgetting (`IsEnsembleFullyDressedAt.isEnsembleDressedAt`).

**The standing hypotheses of `thm:main`.**  Of the hypotheses `Odd L`, `G.IsSimple`,
`[ConnectedSpace G.carrier]` and `HasDensities` of the main theorem, the statement takes only the
connectedness of `G` separately.  `Odd L` is a field of the setting `P` of the zero coupling
(`ZeroCouplingSetting.odd_L`, Core `def:lattices`).  The simplicity of `𝔤` enters only the
flow of the couplings (`b₀ > 0`), which the statement receives as the history of the tube
(`ChainRunSetting.isHistory`) and the bound on `γ_q`.  The content of `HasDensities` used by
the step (the densities of the run and the hypotheses of Core `prop:history-regular`,
`thm:r-operation` and `thm:minimiser` at the numbers of the run) is in the fields of the
chain-run setting `Z` (`ChainRunSetting`).
[WL] (`sec:lattice-theory`) and the Core (`sec:group`) take `G` compact and connected
throughout, and the expansion of the words at the configuration of integration attached to the
inductive step (`StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`,
through `movedPair_memComplexified`) uses it, so the statement assumes
`[ConnectedSpace G.carrier]`, as the statements resting on it do.

**The order of the choices** ([WL] `app:constants`, `sec:cauchy-proof`).  The constants of the class
and `γ_♯` depend on the constants of the construction and on `Λ_*` only (group (b) of the derived
constants; "`γ_♯(c)` … depends only on the constants of the construction and on `Λ_*`"), and the
coupling `γ` is chosen last, "small in terms of everything before it": the requirements of the
first kind, upper bounds on `ḡ`, are met by `ḡ ≤ γ` (`eq:tube-class`, `Tube.gbar_le_gamma`), so
that the threshold `γ₀` of [WL] `thm:main` is the eventuality in `γ`.  The constants of the
construction are here `C` (stages 0 to 6 before `γ`), the setting `P` of the zero coupling, the
block size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and the numbers `Hc` of
`prop:history-regular`(ii) (stage 3 and the numbers of the Core), which the run data of the
construction record (`ZeroCouplingSetting.WLConstruction.hasPreCouplingNumbers`,
`ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).

**The chain runs are those of the construction.**  The chain run carries these numbers with the
hypotheses of the Core on them (`ParameterConstants.ChainRunSetting`:
`RunData.HasPreCouplingNumbers`, `TubeSetting.HasRegularHistories`,
`TubeSetting.IsOperationNumbers`, `TubeSetting.HasPlaquetteHistories`), as the run data of the
construction do (`RunFamily.IsWLRun`, `ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).
The estimates of the backgrounds which the step uses (the plaquettes, `K_b ≥ B₃`, and the
criticality, `δ̄_n ≤ a^v_1`) depend on these numbers, so a
statement over chain runs with free numbers of `thm:minimiser`, `O` and `Hc` is not available.

**The torus and the stopping index.**  As in [WL], `q` is a level of the torus (`sec:results`:
`m_𝕋 + q ≥ 1`, `TubeSetting.IsLevel`), and the stopping index `j_q` of the construction is that of
[WL] `def:stopping-index` for the tube (for the construction of the target,
`RGConstruction.IsWLConstruction.stoppingIndex_eq`).  The torus of the run admits the step `k`
(`ChainRunSetting.admits`), as [WL] forms the densities on such tori only (`def:construction`);
for the torus of the run of a level `q` and `k ≤ K - j_q` this follows from these two conditions
(`TubeSetting.admits_of_add_stoppingIndex_le`, [WL] `lem:infinite-volume`: "`𝕋` admits the steps
up to `K'`").

**Wiring.**  `ZeroCouplingSetting.ExistsWLConstruction` chooses the constants `C`, the numbers
`M_c`, `O` and `Hc` of the run data and then the bound `γ_♯` of the level threshold before `γ`, as
here, so that the construction can take the bound given here for its level threshold
(`ZeroCouplingSetting.WLConstruction.γsharp`), and this statement applies to its run
(`ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting`). -/
theorem exists_isEnsembleDressedAt [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n
          hn := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleFullyDressedAt C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n hn
  exact (hc hγ rg Z q E hZ hκ hG n hn).choose_spec.1.isEnsembleDressedAt

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean

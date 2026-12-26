module

public import CoreLean.WilsonLoop.Core.CriticalCurrent
public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist
public import CoreLean.WilsonLoop.Proof.RunBackgroundCritical
public import CoreLean.WilsonLoop.Proof.StepNeighbourhood

/-!
# The background of the run with its current lies in `𝒮_n(U_n)` — [WL] `sec:carried-complex`(b)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:carried-complex`(b), its
last sentence) uses that "for `γ` small the pair of `U_{k+1}` and its current `J_{k+1}` is a point
of `𝒮_{k+1}(U_{k+1})`", on the term without large-field regions.  With the sets `𝒮_n(U)` of
`eq:space-of-step` (`stepNbhd`) the pair lies there as soon as the plaquettes of the background are
less than `c_F 𝖺_n L^{-2n}` and its current, multiplied by `a_n³`, is less than `𝖺_n`
(`ofCurrent_mem_stepNbhd`, the case `α = 0`, `K = 0`, `ψ = 0`).  [WL] obtains the two bounds from
the Core: `|U_n(∂p) - 1| ≤ 2 B₃ ε_n L^{-2n}` (Core `lem:old-tests`(ii)) and
`a_n³ |J_n| ≤ C_J K_b ε̄_n` (Core `lem:critical-current`, as in `prop:chain-membership`), and both
are small against the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` for small couplings.

This file states the bound of the plaquettes and the criticality of the background along the run
of a tube as named theorems, derives the bound of the current from them with `lem:critical-current`
(`exists_criticalCurrentBound`, upstream's proof read on our fields), and proves the leaf
`exists_ofCurrent_mem_stepNbhd`.  The statements quantify over a chain run on a tube setting
(`ParameterConstants.ChainRunSetting`) and a field of a term of its density `ϱ^h_n`
(`ChainRunSetting.TermField`).

## Main statements

* `ParameterConstants.ChainRunSetting.exists_plaq_backgroundConfig_le` (`sorry`): the plaquettes
  of the backgrounds of the run on the terms without large-field regions are at most
  `B ε̄_n (a₀/a_n)²`.
* `ParameterConstants.ChainRunSetting.exists_isStationary_background`: the backgrounds of the run
  are stationary (Core `thm:minimiser`, `prop:history-regular`(i)), proved in
  `Proof/RunBackgroundCritical.lean`.
* `ParameterConstants.ChainRunSetting.exists_current_backgroundConfig_le`: the current of these
  backgrounds satisfies `a_n³ |J_n(b)| ≤ C ε̄_n` at every bond (Core `lem:critical-current`).
* `ParameterConstants.ChainRunSetting.exists_ofCurrent_mem_stepNbhd`: **[WL]
  `sec:carried-complex`(b)**, the pair of the background with its current lies in `𝒮_n(U_n)` for
  small `ḡ`.
* `ParameterConstants.p₀_add_cascadeExponent_add_one_lt_q₀`: [WL]'s `p₀ + 3r < q₀`
  (`app:constants`) gives the Core's `p₀ + r_F + 1 < q₀` (`prop:chain-membership`(i)).

## Implementation notes

* **The bound of the plaquettes** is stated with `ε̄_n = (log ĝ_n⁻²) δ̄_n`
  (`AdmissibleConstants.cascadeBackgroundThreshold`), the bound `K_b ε̄_n` of Core
  `prop:history-regular`(ii) (`eq:layer-plaquettes-all`, on the term without large-field regions
  every plaquette lies in the layer `n`), and not with the smaller `ε_n` of [WL]'s sentence
  (Core `lem:old-tests`(ii)).  The bound with `ε̄_n` follows from either, and also from
  `lem:critical-regular` with the regularity of the data with a history
  (`prop:history-regular`(i), the constant `δ̄_n ≤ ε̄_n`); it is what the leaf needs.
* **The constants** `B` and `C` of the two bounds are chosen by the theorems (`∃`), for the
  constants `PC`, the setting `P` of the zero coupling, the block size `M_c` and the numbers `O` of
  `lem:old-tests`, which the chain runs carry (`ParameterConstants.ChainRunSetting`); the Core's
  constants depend on these numbers.  The statements are on the tori which admit the step `k`
  (`TubeSetting.Admits`), on which [WL] forms the densities; in `thm:inductive-step` this follows
  from the level `q` and `k ≤ K - j_q` (`TubeSetting.admits_of_add_stoppingIndex_le`).  On a
  smaller torus the Core's operation, and with it the history set of a term, is not available
  (`RunFamily.IsWLRun.isOperationNumbers`).  `B` and `C` absorb the norms: Lean
  measures the plaquettes in the Hilbert–Schmidt norm and the current in the operator norm, [WL]
  both in the operator norm, and `hs X ≤ √N ‖X‖`.
* **Small couplings.**  The two bounds and the leaf hold for tubes with `ḡ ≤ γ₀`; the reference
  couplings of such a tube are at most `ḡ` (`Tube.ref_le_gbar`).
* **The terms with large-field regions.**  [WL] states (b) on the term without large-field regions
  only, and there it is what puts the pair of the background in the space of the step.  On the
  other terms [WL] (`sec:old-regions`, "The points of the constructions") reads the space of the
  step as the pairs of the points of the constructions, the inner attached space formed with the
  sets `𝔈_n(Y; ρ^♯)` of Core `def:evaluation-pairs`, and the background at a point of the support,
  with its current and its outer fields, is such a point by Core `prop:chain-membership`(i): its
  plaquettes in a layer `l < n` are only bounded by `K_b ε̄_l (a₀/a_l)²`, which is not below
  `c_F 𝖺_n (a₀/a_n)²`, so that the pair need not lie in `𝒮_n(U_n)` on the whole torus there.
  The class (`DressedLoopForm.IsDressed.ofCurrent_mem_stepSpace`) asks the pair to lie in the
  space of the step, which is data of the dressed loop; the leaf here serves the terms without
  large-field regions only.
* **Every history.**  The bounds and the leaf hold for every history of the tube with the step
  numbers of the run, not only along a flow, as in the Core: the factor of the flow changes neither
  the support of the integrand nor the backgrounds.

## References

* [WL] `sec:carried-complex`(b), `eq:space-of-step`, `eq:step-radius`, `app:constants`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:old-tests`(ii), `lem:critical-current`,
  `prop:history-regular`, `prop:chain-membership`(i), `prop:membership-background`,
  `lem:cascade-factor`.
-/

@[expose] public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The exponents -/

/-- **[WL]'s exponent condition gives the Core's** for the bound `ε̄_n` of the backgrounds: at
stage 0 of [WL] `app:constants`, `p₀ + 3r < q₀` (`ConstructionExponents.IsStageZero`), so that
`p₀ + r_F + 1 < q₀` with `r_F = r log 4 / log L < 2r` for `L ≥ 3`: the condition of the proof of
Core `prop:chain-membership`(i), under which `ε̄_n / α_{0,n} → 0` (`prop:membership-background`). -/
theorem ParameterConstants.p₀_add_cascadeExponent_add_one_lt_q₀ {L : ℕ} (PC : ParameterConstants L)
    (hPC : PC.toConstructionExponents.IsStageZero) :
    PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1 < PC.q₀ := by
  have hF := PC.admissibleConstants.cascadeExponent_lt_two_mul PC.three_le_L
  have hr : (2 : ℝ) ≤ PC.r := by exact_mod_cast PC.two_le_r
  have := hPC.p₀_add_three_mul_r_lt
  change _ < 2 * (PC.r : ℝ) at hF
  linarith

namespace ParameterConstants.ChainRunSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

/-! ### The bounds of the backgrounds of the run -/

/-- **The plaquettes of the backgrounds of the run** (`sorry`; Core `prop:history-regular`(ii),
`eq:layer-plaquettes-all`, and `lem:old-tests`(ii); [WL] `sec:carried-complex`(b)): for the
constants `PC`, the setting `P` of the zero coupling, the block size `M_c = L^{eMc}` and the numbers
`O` of `lem:old-tests`, there are a number `B ≥ 0` and a bound `γ₁ > 0` such that on every chain
run of the construction with these numbers on a tube setting with `ḡ ≤ γ₁` which admits the step
`k`, at every field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`,
without large-field regions, the plaquettes of the background satisfy

`|U_n(∂p) - 1| ≤ B ε̄_n (a₀/a_n)²`,

with `ε̄_n = (log ĝ_n⁻²) δ̄_n` (`AdmissibleConstants.cascadeBackgroundThreshold`).  The Core's bound
is `K_b ε̄_j (a₀/a_j)²` in the layer `j` (`prop:history-regular`(ii); without large-field regions
`Ω_j` is the torus for `j ≤ n`, so every plaquette lies in the layer `n`); [WL] quotes the smaller
`2 B₃ ε_n L^{-2n}` of `lem:old-tests`(ii).  The Core's statement holds for every history, not only
along a flow.

**The planned proof** is `prop:history-regular`(ii) as
`MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants` (`A_j(U) ≤ B₃ ε̄_j +
(5 C₃₄ + 5) ε_j ≤ K_b ε̄_j`, in the same norm and units, branch
`wl/history-plaquette-constants`), with a bridge from a field of a term of the run to an instance
of `HistoryNumbers.ForallHistories`, and `NoLargeFields`, under which every site is of the scale
`n`.

The constants are chosen after `P`, `M_c` and `O`, and the chain run carries these numbers
(`ParameterConstants.ChainRunSetting`): `K_b = 3 B₃ + 5 C₃₄ + 5` depends on `B₃` of `P` and on the
numbers of `prop:history-regular`(ii) chosen for `M_c` and `O`, so no bound uniform in run data with
free numbers is available.  The torus admits the step `k` (`TubeSetting.Admits`), as for
`exists_isStationary_background`. -/
theorem exists_plaq_backgroundConfig_le [NeZero L] (PC : ParameterConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants) :
    ∃ B γ₁ : ℝ, 0 ≤ B ∧ 0 < γ₁ ∧
      ∀ Z : PC.ChainRunSetting G P eMc O, Z.gbar ≤ γ₁ → Z.setting.Admits →
      ∀ z : Z.TermField, z.term.label.NoLargeFields →
      ∀ x μ ν, μ ≠ ν →
        hs (((plaq z.backgroundConfig μ ν x : GLN) : Mat) - 1) ≤
          B * PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n *
            (Z.setting.cubeSystem.toScales.spacing 0 /
              Z.setting.cubeSystem.toScales.spacing z.n) ^ 2 := by
  sorry

/-- **The backgrounds of the run are stationary** (Core `def:density`(i), `thm:minimiser`(ii),
`prop:history-regular`(i), as in `prop:chain-membership`(i); [WL] `sec:carried-complex`(b)): for
the constants `PC`, the setting `P` of the zero coupling, the block size `M_c = L^{eMc}` and the
numbers `O` of `lem:old-tests`, there is a bound `γ > 0` such that on every chain run of the
construction with these numbers on a tube setting with `ḡ ≤ γ` which admits the step `k`, at every
field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, the background `U_n` on `W⁺` is stationary
for the sequence of the domains of the label (`IsStationary`): `⟨δA, J(U_n)⟩ = 0` for every `δA`
with values in `𝔤` and `Q(U_n) δA = 0` at the bonds of the layers.

The proof: the background is critical as soon as `δ̄_n ≤ a^v_1`
(`ChainRunSetting.TermField.isStationary_background`), and `δ̄_n ≤ a^v_1` for `ḡ` small, `a^v_1`
being that of `P`.  At the orders `n < k` no smallness is needed
(`ChainRunSetting.TermField.isStationary_background_of_lt`).

The constants are chosen after `P`, `M_c` and `O`, and the chain run carries these numbers
(`ParameterConstants.ChainRunSetting`): on a chain run with free numbers of `thm:minimiser` no
bound uniform in them is available.  The torus admits the step `k` (`TubeSetting.Admits`): [WL]
forms the densities on such tori only, and the hypotheses of the operation, by which the integrand
of a term vanishes off its history set, are those of the construction there. -/
theorem exists_isStationary_background [NeZero L] (PC : ParameterConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ Z : PC.ChainRunSetting G P eMc O, Z.gbar ≤ γ → Z.setting.Admits →
      ∀ (z : Z.TermField) (hG : G.LieInput),
        IsStationary z.term.label.toDomainSeq z.term.label.supportPlus hG
          (z.term.background z.y) := by
  set a := PC.admissibleConstants.cascadeCoeff L * PC.A₀
  set p := PC.p₀ + PC.admissibleConstants.cascadeExponent L
  obtain ⟨γ, hγ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((tendsto_couplingThreshold a p).eventually (gt_mem_nhds P.K.a₁v_pos))
  refine ⟨γ, hγ, fun Z hg hA z _ ↦ z.isStationary_background hA ?_⟩
  have h0 := Z.setting.ref_pos z.n
  have h1 := Z.setting.ref_lt_one z.n
  rw [Z.isRunData.δ_eq, AdmissibleConstants.cascadeThreshold_eq_couplingThreshold h0 h1, Z.a₁v_eq]
  exact (hsmall ⟨h0, (Z.setting.tube.ref_le_gbar _).trans hg⟩).le

/-- **The current of the backgrounds of the run** (Core `lem:critical-current`, as in
`prop:chain-membership`; [WL] `sec:carried-complex`(b)): for the constants `PC`, the setting `P`,
the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`, there are a number `C ≥ 0`
and a bound `γ₂ > 0` such that on every chain run of the construction with these numbers on a tube
setting with `ḡ ≤ γ₂` which admits the step `k`, at every
field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, without large-field regions, the current
of the background at the fine spacing `a₀` satisfies

`a_n³ |J_n(b)| ≤ C ε̄_n`

at every bond `b` of the torus.  [WL] writes `C_J K_b ε̄_n`.

**The proof**: the background is stationary on the torus (`exists_isStationary_background`), its
plaquettes are at most `ε_p (a₀/a_n)²` with `ε_p = B ε̄_n` (`exists_plaq_backgroundConfig_le`),
hence at most `ε_p (a₀/a_j)²` in every layer `j ≤ n` (the other `Ω_j` are empty), and
`ε_p ≤ c_b` for small couplings (`tendsto_couplingThreshold`); `lem:critical-current`
(`exists_criticalCurrentBound`, upstream's `retained_critical_current`) on the torus, which has
upstream's collar (`DomainSeq.supportCollar_univ`), gives `|J(b)| ≤ C_J ε_p a_n^{-3}` at the
layer `n`, which contains every bond. -/
theorem exists_current_backgroundConfig_le [NeZero L] (PC : ParameterConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants) :
    ∃ C γ₂ : ℝ, 0 ≤ C ∧ 0 < γ₂ ∧
      ∀ Z : PC.ChainRunSetting G P eMc O, Z.gbar ≤ γ₂ → Z.setting.Admits →
      ∀ z : Z.TermField, z.term.label.NoLargeFields →
      ∀ (hG : G.LieInput) (b : Fin 4 × Site Z.setting.cubeSystem.size),
        Z.setting.cubeSystem.toScales.spacing z.n ^ 3 *
            ‖current (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) hG z.backgroundConfig
              b.1 b.2‖ ≤
          C * PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨0, 1, le_rfl, one_pos, fun _ _ _ _ _ hG' ↦ absurd hG' hG⟩
  obtain ⟨B, γ₁, hB, hγ₁, hplaq⟩ := exists_plaq_backgroundConfig_le PC P eMc O
  obtain ⟨γ₃, hγ₃, hstat⟩ := exists_isStationary_background PC P eMc O
  obtain ⟨c, CJ, hc, hCJ, hJ⟩ := exists_criticalCurrentBound hG PC.three_le_L
  -- for small couplings `ε_p = B ε̄_n ≤ c_b`
  set a := PC.admissibleConstants.cascadeCoeff L * PC.A₀
  set p := PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1
  obtain ⟨γ₄, hγ₄, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (((tendsto_couplingThreshold a p).const_mul B).eventually
      (ge_mem_nhds (by rwa [mul_zero])))
  refine ⟨CJ * B, min γ₁ (min γ₃ γ₄), mul_nonneg hCJ hB, lt_min hγ₁ (lt_min hγ₃ hγ₄),
    fun Z hg hA z hz hG' b ↦ ?_⟩
  have hg₁ : Z.setting.tube.gbar ≤ γ₁ := hg.trans (min_le_left _ _)
  have hg₃ : Z.setting.tube.gbar ≤ γ₃ := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₄ : Z.setting.tube.gbar ≤ γ₄ := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  set ε := PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n
  have hε : 0 ≤ ε := (PC.admissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) PC.three_le_L) (Z.setting.ref_pos z.n)
    (Z.setting.ref_lt_one z.n)).le
  have hεc : B * ε ≤ c := by
    have h := hsmall ⟨Z.setting.ref_pos z.n, (Z.setting.tube.ref_le_gbar _).trans hg₄⟩
    have e : ε = couplingThreshold a p (Z.setting.ref z.n) :=
      AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos z.n)
        (Z.setting.ref_lt_one z.n)
    rw [e]
    exact h
  -- the data of the term on the torus
  set t := z.term
  set D := t.label.toDomainSeq
  let Sc := Z.setting.cubeSystem.toScales
  have hW : t.label.supportPlus = univ := hz.supportPlus_eq_univ
  have hcol : RetainedVariational.SupportCollar D.toSeqDom
      (Site.cast D.size_eq_N0 '' (t.label.supportPlus : Set (Site Sc.size))) := by
    rw [hW]
    exact D.supportCollar_univ
  have hRM : 4 * Sc.L ≤ 27 * Sc.L ^ Z.setting.cubeSystem.eM := by
    have hL : Sc.L ≤ Sc.L ^ Z.setting.cubeSystem.eM :=
      Nat.le_self_pow (by have := Z.setting.cubeSystem.eM₂_add_two_le; omega) _
    omega
  -- the background is its continuation by `1`
  have hext : (t.background z.y).extend 1 = t.backgroundField z.y := by
    refine SupportField.extend_congr_background (fun b' hb' ↦ absurd ?_ hb') _
    rw [hW, bondsIn_univ]
    exact mem_univ b'
  have hP : ∀ j ≤ Sc.k, ∀ q ∈ plaquettesIn (t.label.supportPlus ∩ D.Ω j),
      (plaqDev ((t.background z.y).extend 1) q : ℝ) ≤
        B * ε * (Sc.spacing 0 / Sc.spacing j) ^ 2 := by
    intro j _ q hq
    rcases le_or_gt j z.n with hjn | hjn
    · rw [hext, coe_plaqDev]
      refine (hplaq Z hg₁ hA z hz q.1 q.2.1 q.2.2 (mem_plaquettesIn.1 hq).1.ne).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB hε))
      exact pow_le_pow_left₀ (div_nonneg (Sc.spacing_pos 0).le (Sc.spacing_pos _).le)
        (div_le_div_of_nonneg_left (Sc.spacing_pos 0).le (Sc.spacing_pos j)
          (Sc.spacing_monotone hjn)) 2
    · have hΩ : D.Ω j = ∅ := t.label.Ω_of_lt j hjn
      rw [hΩ, inter_empty, plaquettesIn_empty] at hq
      exact absurd hq (notMem_empty q)
  have hb : b ∈ innerBondsIn t.label.supportPlus := hW ▸ mem_innerBondsIn_univ b
  have hbn : b ∈ bondsIn (D.Ω z.n) := by
    change b ∈ bondsIn (t.label.Ω z.n)
    rw [hz.Ω_eq_univ le_rfl, bondsIn_univ]
    exact mem_univ b
  have h := hJ D rfl hRM t.label.supportPlus hcol (t.background z.y)
    (hstat Z hg₃ hA z hG) (B * ε) (mul_nonneg hB hε) hεc hP z.n z.n_le b hb hbn
  rw [hext, le_div_iff₀ (pow_pos (Scales.spacing_pos _ z.n) 3)] at h
  rw [z.backgroundConfig_eq, mul_comm, mul_assoc]
  exact h

/-! ### The background pair in its own set -/

/-- **The background with its current lies in its own set `𝒮_n(U_n)`** ([WL]
`sec:carried-complex`(b), its last sentence: "for `γ` small the pair of `U_{k+1}` and its current
`J_{k+1}` is a point of `𝒮_{k+1}(U_{k+1})`"): for the constants `PC`, the setting `P`, the block
size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests`, the constants `c_𝖿, c_F > 0` of the
radius `𝖺_n` and of the plaquettes, and every Hölder exponent `β_d`, there is a bound `γ₀ > 0` such
that on every chain run of the construction with these numbers on a tube setting with `ḡ ≤ γ₀`
which admits the step `k`, at every field
of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, without large-field regions, the pair of the
background `U_n` with its current lies in `𝒮_n(U_n)` on the whole torus, with the radius
`𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})`.

The current is taken at the fine spacing `a₀` of the scales of the run, the units in which
`stepNbhd` measures the second entry and in which the dressed loops of the run evaluate their
insertions (`IsEnsembleDressedAt`): with `CoreTerm.ofCurrent_mem_stepNbhdPoints` it puts the pair
of the clause `ofCurrent_mem_stepSpace` of `DressedLoopForm.IsDressed` among the pairs of
`stepNbhdPoints`, on the terms without large-field regions.  [WL] works on the term without
large-field regions (`sec:carried-complex`).

The proof: the plaquettes are at most `B ε̄_n (a₀/a_n)²` (`exists_plaq_backgroundConfig_le`) and
`a_n³ |J_n| ≤ C ε̄_n` (`exists_current_backgroundConfig_le`), and `ε̄_n` is small against `𝖺_n`
for small couplings (`eventually_couplingThreshold_lt_stepRadius`); then `ofCurrent_mem_stepNbhd`
(with `α = 0`, `K = 0`, `ψ = 0`).  The constants are those of [WL] `app:constants`, with the
conditions of its stage 0 on the exponents (`ConstructionExponents.IsStageZero`).  Among them is
[WL]'s `p₀ + 3r < q₀`, which implies the Core's `q₀ > p₀ + r_F + 1`, `r_F = r log 4 / log L` (the
proof of `prop:chain-membership`(i), applying `prop:membership-background`;
`p₀_add_cascadeExponent_add_one_lt_q₀`), under which `ε̄_n / α_{0,n} → 0`: the bounds are in terms
of `ε̄_n = (log ĝ_n⁻²) δ̄_n`, the threshold `ĝ_n (log ĝ_n⁻²)^{p₀ + r_F + 1}` up to a constant, and
not of `ε_n` only. -/
theorem exists_ofCurrent_mem_stepNbhd [NeZero L] (PC : ParameterConstants L)
    (hPC : PC.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) {cf cF : ℝ} (hcf : 0 < cf) (hcF : 0 < cF)
    (βd : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ Z : PC.ChainRunSetting G P eMc O, Z.gbar ≤ γ₀ → Z.setting.Admits →
      ∀ z : Z.TermField, z.term.label.NoLargeFields → ∀ hG : G.LieInput,
        PairOn.ofCurrent (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) hG univ z.backgroundConfig ∈
          stepNbhd G Z.setting.cubeSystem.toScales βd cF z.n
            (stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
              ((Z.setting.parameterSystem Z.run.x).α₁ z.n))
            z.backgroundConfig univ := by
  obtain ⟨B, γ₁, -, hγ₁, hplaq⟩ := exists_plaq_backgroundConfig_le PC P eMc O
  obtain ⟨C, γ₂, hC, hγ₂, hcur⟩ := exists_current_backgroundConfig_le PC P eMc O
  -- the exponents: `p₀ + r_F + 1 < q₀ ≤ q₁`
  have hq₀ := PC.p₀_add_cascadeExponent_add_one_lt_q₀ hPC
  have hq₁ := hq₀.trans_le hPC.q₀_le_q₁
  -- for small couplings `B ε̄ < c_F 𝖺` and `C ε̄ < 𝖺`
  set c := PC.admissibleConstants.cascadeCoeff L * PC.A₀
  obtain ⟨γ₃, hγ₃, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_couplingThreshold_lt_stepRadius (B * c) (mul_pos hcF hcf) PC.Cα₀_pos PC.Cα₁_pos
      hq₀ hq₁).and
      (eventually_couplingThreshold_lt_stepRadius (C * c) hcf PC.Cα₀_pos PC.Cα₁_pos hq₀ hq₁))
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun Z hg hA z hz hG ↦ ?_⟩
  have hg₁ : Z.setting.tube.gbar ≤ γ₁ := hg.trans (min_le_left _ _)
  have hg₂ : Z.setting.tube.gbar ≤ γ₂ := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ : Z.setting.tube.gbar ≤ γ₃ := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hP, hJ⟩ := hsmall ⟨Z.setting.ref_pos z.n, (Z.setting.tube.ref_le_gbar _).trans hg₃⟩
  set ε := PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n
  have hεc : ε = couplingThreshold c (PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1)
      (Z.setting.ref z.n) :=
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos z.n)
      (Z.setting.ref_lt_one z.n)
  rw [← mul_couplingThreshold, ← hεc] at hP hJ
  set Sc := Z.setting.cubeSystem.toScales
  set α₀ := (Z.setting.parameterSystem Z.run.x).α₀ z.n
  set α₁ := (Z.setting.parameterSystem Z.run.x).α₁ z.n
  change B * ε < stepRadius (cF * cf) α₀ α₁ at hP
  change C * ε < stepRadius cf α₀ α₁ at hJ
  rw [← mul_stepRadius] at hP
  have hr : 0 < (Sc.spacing 0 / Sc.spacing z.n) ^ 2 :=
    pow_pos (div_pos (Sc.spacing_pos 0) (Sc.spacing_pos z.n)) 2
  have hε : 0 ≤ ε := (PC.admissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) PC.three_le_L) (Z.setting.ref_pos z.n)
    (Z.setting.ref_lt_one z.n)).le
  refine ofCurrent_mem_stepNbhd (by simp) hG z.isGField_backgroundConfig
    (stepRadius_pos hcf ((Z.setting.parameterSystem Z.run.x).α₀_pos z.n z.n_le)
      ((Z.setting.parameterSystem Z.run.x).α₁_pos z.n z.n_le))
    (fun x μ ν hμν _ ↦ (hplaq Z hg₁ hA z hz x μ ν hμν).trans_lt (mul_lt_mul_of_pos_right hP hr))
    (mul_nonneg hC hε) hJ (fun b _ ↦ hcur Z hg₂ hA z hz hG b)

end ParameterConstants.ChainRunSetting

end WilsonLoop

end CoreLean

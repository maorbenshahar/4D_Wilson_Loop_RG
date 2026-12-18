import CoreLean.WilsonLoop.Core.LevelMinimiserData
import CoreLean.WilsonLoop.Core.TorusRegularLevel

/-!
# The regular configurations of the levels of the tori of the chain

The fluctuation integral of the step `n + 1` on a torus `𝕋_m` of the chain (Core
`thm:small-field-step`(iii), `Continuum Limit Drafts/BALABAN_CORE.tex`) reads the old action at
the moved minimisers `U_n(A)` of the fluctuations.  Its bounds come from a chain of configurations
(`IsOldActionChain`), that of the regular configurations of the levels (`torusRegularLevel`, the
Lean form of `def:pair-space` at the critical configurations).  This file gives these
configurations and the moved minimisers on the tori of the chain, and proves that the moves of
the fluctuations keep the configurations regular and that the minimal configuration of the data
`e^{iB}`, `B` near `0`, is regular.

## Main definitions

* `ZeroCouplingSetting.chainRegularLevel`: the regular configurations of a level of `𝕋_m`.
* `ZeroCouplingSetting.chainAverageMinimiser`: the minimal configuration `U_j(M^j U)` of the
  averages of a configuration.
* `ZeroCouplingSetting.chainMovedMinimiser`: the moved minimiser `U_j(A)` of the step
  `j → j + 1` at a configuration.

## Main statements

* `ZeroCouplingSetting.eventually_mem_chainRegularLevel_expChart` (`thm:minimiser`(i),
  `def:minimal`): `U_{j+1}(e^{iB})` is a regular configuration of its level, with the data
  `e^{iB}`, for `B` near `0`.
* `ZeroCouplingSetting.eventually_mapsTo_chainRegularLevel` (Core `lem:restriction`,
  `prop:space-stability`(ii)): the moves keep the configurations regular, from the margin `L⁻²`
  of the critical configurations and the move of the minimiser.
* Sorried: `ZeroCouplingSetting.eventually_chainMovedMinimiser_mem_chainRegularLevel` (Core
  `thm:background-field`(iii), `lem:support-moved-minimiser`): the moved minimiser stays within
  `O(t)` of the minimal configuration of the averages.

## References

* Core `def:pair-space`(iv), `def:regular-fields`, `def:minimal`, `thm:minimiser`(i),
  `thm:background-field`(iii), `lem:support-moved-minimiser`, `lem:critical-membership`,
  `lem:restriction`, `prop:comparison`(i), `prop:space-stability`(ii).
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The regular configurations of the level `j`** of the torus `𝕋_m` of the chain, with the
constant `α` (`torusRegularLevel`). -/
abbrev chainRegularLevel (n m : ℕ) (α : ℝ) (j : ℕ) (hj : j ≤ (P.chainScales n m).k) :
    Set (GField G (P.chainScales n m).size) :=
  torusRegularLevel P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v α j hj

/-- **The minimal configuration `U_j(M^j U)` of the averages** of a configuration `U` of the
torus `𝕋_m` of the chain, at the level `j` (`torusAverageMinimiser`). -/
abbrev chainAverageMinimiser (n m j : ℕ) (hj : j ≤ (P.chainScales n m).k)
    (U : GField G (P.chainScales n m).size) : GField G (P.chainScales n m).size :=
  torusAverageMinimiser P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj U

/-- **The moved minimiser `U_j(A)` of the step `j → j + 1`** on the torus `𝕋_m` of the chain, at a
configuration `U` (its data `M^{j+1} U`), the coupling `g` and the fluctuation `A`: the minimal
configuration of the torus sequence of the order `j` for the field `e^{iB'(gA)} V^{(j)}`
(`torusMovedField`).  At `j = n` and `U = U_{n+1}(e^{iB})` it is `stepMovedMinimiser`. -/
abbrev chainMovedMinimiser (n m j : ℕ) (hj : j + 1 ≤ (P.chainScales n m).k) (g : ℝ)
    (U : GField G (P.chainScales n m).size)
    (A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain
      P.R j hj) : GField G (P.chainScales n m).size :=
  torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.le_of_succ_le hj)
    (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A)

/-- **The moved minimiser stays near the minimal configuration of the averages** (Core,
`thm:background-field`(iii), `lem:support-moved-minimiser`, `thm:fluctuation-coordinates`(i);
`prop:space-stability`(ii) with `ρ = O(t)`), in the regime: there are numbers `C > 0` and `c > 0`
such that on every torus of the chain which admits the step `n + 1`, at every level
`j + 1 ≤ n + 1`, for every regular configuration `U` of the level `j + 1` with the constant `c`
whose minimal configuration `U_j(M^j U)` of the order `j` lies in `𝔘(α)`, `0 ≤ α ≤ c`, the moved
minimiser `U_j(A)` of every fluctuation with `g ‖A(b)‖ ≤ t`, `0 ≤ t ≤ c`, is a regular
configuration of the level `j` with the constant `α + C t`.

**Open.**  The moved minimiser is the minimal configuration `U_j(e^{iB'} M^j U)` of the moved data,
`B' = B'(gA)` the coordinate of the fluctuation at the reference field `V^{(j)} = M^j(U)`, of size
`O(t)` (`thm:fluctuation-coordinates`(i)).  By `lem:support-moved-minimiser` it is
`(e^{i a₀ 𝒜_{B'}} U_j(M^j U))^{u_{B'}}` with `‖𝒜_{B'}‖_{∞,*} ≤ C_mm ‖B'‖_∞`, so that its
plaquettes and its current differ from those of `U_j(M^j U)` by `O(t)` in the units of
`def:regular-fields` (the plaquettes and the norm of the current being gauge invariant); it is the
minimal configuration of its own averages, which are its data `e^{iB'} M^j U`, regular for `t`
and `α` small (`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`, `def:minimal`). -/
theorem eventually_chainMovedMinimiser_mem_chainRegularLevel :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t α : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c → 0 ≤ α →
      α ≤ c → ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      SupportField.restrict Finset.univ (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U) ∈
        regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
          (Nat.le_of_succ_le hj)) Finset.univ G.lieInput_of_compactSpace α →
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m (α + C * t) j (Nat.le_of_succ_le hj) :=
  sorry

/-- **The moves of the fluctuations keep the configurations regular** (Core,
`thm:background-field`, `lem:support-moved-minimiser`, `lem:critical-membership`,
`lem:restriction`, `prop:space-stability`(ii), `def:pair-space`(iv); the Lean form at the critical
configurations of the tori of the chain): in the regime there is a number `α₀ > 0` such that for
every regular constant `0 < α ≤ α₀` there is a threshold `ε > 0` for which, on every torus of the
chain which admits the step `n + 1`, at every level `j + 1 ≤ n + 1`, the moved minimiser `U_j(A)`
of a regular configuration `U` of the level `j + 1` is a regular configuration of the level `j`,
for every fluctuation with `g ‖A(b)‖ ≤ t ≤ ε`.

The route is an `L⁻²` margin at the critical configurations and the Lipschitz dependence of the
minimiser on its data:
* *the margin*: the minimal configuration `U_j(M^j U)` of the averages of `U` is a gauge transform
  of `U` (`eventually_torusBackground_fieldAverage_mem_orbit`, `prop:comparison`(i), the averages
  of `U` being regular data, `DomainSeq.isRegularData_torus_ofLayer_fieldAverage`), so it lies in
  `𝔘(α/L²)` of the level `j` (`mem_regularFields_torus_of_mem_orbit`, `lem:restriction`); at the
  level `0` it is `U` itself;
* *the move*: `U_j(A)` is a regular configuration of the level `j` with the constant
  `α/L² + C t` (`eventually_chainMovedMinimiser_mem_chainRegularLevel`), which is at most `α` for
  `t ≤ α/(2C)`, since `L ≥ 2`.
No restoring step is needed (`lem:critical-regular` would not give one: its bound `B_lc ε₁`
at data regular with `ε₁ ≈ 2 L⁻² α` is below `α` only if `B_lc ≤ L²/2`). -/
theorem eventually_mapsTo_chainRegularLevel :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → t ≤ ε →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m α j (Nat.le_of_succ_le hj) := by
  filter_upwards [eventually_torusBackground_fieldAverage_mem_orbit,
    eventually_chainMovedMinimiser_mem_chainRegularLevel]
    with P ⟨εo, hεo, horbit⟩ ⟨C, hC, c, hc, hmove⟩
  set c₁ := regAvgSmallConst G P.r L
  have hc₁ : 0 < c₁ := regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast P.three_le_L
    nlinarith
  refine ⟨min c (min c₁ (εo / 2)), lt_min hc (lt_min hc₁ (half_pos hεo)),
    fun α hα hαα₀ ↦ ⟨min c (α / (2 * C)), lt_min hc (div_pos hα (by positivity)),
      fun n m hm j hj g t hg ht U hU A hA ↦ ?_⟩⟩
  have hαc : α ≤ c := hαα₀.trans (min_le_left _ _)
  have hαc₁ : α ≤ c₁ := hαα₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαo : 2 * α ≤ εo := by
    have := hαα₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hαL : α / (L : ℝ) ^ 2 ≤ α / 4 := div_le_div_of_nonneg_left hα.le (by norm_num) hL2
  -- the margin: `U_j(M^j U)` lies in `𝔘(α/L²)` of the level `j`
  have hbase : SupportField.restrict Finset.univ
      (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U) ∈
      regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
        (Nat.le_of_succ_le hj)) Finset.univ G.lieInput_of_compactSpace (α / (L : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp only [torusBackground_zero_fieldAverage]
      exact regularFields_torus_succ_subset hj hα.le hU.2
    · have hdata := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hj
        hα.le hαc₁ hU.2
      have ho := horbit n m hm (j + 1) hj j (Nat.le_succ j) hj1 _ (hdata.mono hαo)
      simp only [hU.1] at ho
      exact mem_regularFields_torus_of_mem_orbit hj hα.le hU.2 ho
  -- the move
  have h := hmove n m hm j hj g (max t 0) (α / (L : ℝ) ^ 2) hg (le_max_right _ _)
    (max_le (ht.trans (min_le_left _ _)) hc.le) (by positivity)
    (hαL.trans (by linarith)) U (torusRegularLevel_mono hαc _ hU) hbase A
    (fluctDomain_mono (le_max_left _ _) hA)
  refine torusRegularLevel_mono ?_ _ h
  have htα : C * max t 0 ≤ α / 2 := by
    have : max t 0 ≤ α / (2 * C) :=
      max_le (ht.trans (min_le_right _ _)) (div_pos hα (by positivity)).le
    calc C * max t 0 ≤ C * (α / (2 * C)) := mul_le_mul_of_nonneg_left this hC.le
      _ = α / 2 := by field_simp
  linarith

/-- **`U_{j+1}(e^{iB})` is the minimal configuration of the torus at the field `e^{iB}`**: the
moved minimiser of the level `j + 1` (`levelMinimiserField`) is `U_{j+1}(W)` (`torusBackground`)
at `W = e^{iB}` (`GField.expChart`), the data `e^{iB}` of the layer `j + 1` being those of the
field (`Data.expLayer_eq_ofLayer`). -/
theorem levelMinimiserField_eq_torusBackground (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelMinimiserField n m j hj B =
      torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ hj)
        (GField.expChart B) := by
  rw [levelMinimiserField, Data.expLayer_eq_ofLayer]
  exact (torusBackground_of_ne_zero _ _ _ _ _ _ _ _ _ j.succ_ne_zero _).symm

/-- **The minimal configuration of the data `e^{iB}` is a regular configuration of its level,
for `B` near `0`** (Core, `thm:minimiser`(i), `def:minimal`, `def:regular-fields`,
`lem:critical-membership`): on a torus of the chain which admits the step `n + 1`, at every level
`j + 1 ≤ n + 1`, for every regular constant `α > 0` and `B` near `0`, `U_{j+1}(e^{iB})` has the
data `e^{iB}`, `M^{j+1} U_{j+1}(e^{iB}) = e^{iB}` (`eventually_fieldAverage_levelMinimiserField`),
so that it is the minimal configuration of its data, and it lies in `𝔘(α)` of the level `j + 1`
(`eventually_mem_regularFields_levelMinimiserField`). -/
theorem eventually_mem_chainRegularLevel_expChart {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace in 𝓝 0,
      torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ hj)
          (GField.expChart B) ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj) ∧
        fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj)
          (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ hj)
            (GField.expChart B)) = GField.expChart B := by
  filter_upwards [P.eventually_fieldAverage_levelMinimiserField hm hj,
    P.eventually_mem_regularFields_levelMinimiserField hm hj hα] with B hW hreg
  rw [← P.levelMinimiserField_eq_torusBackground n m j hj]
  have hW' : fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj)
      (P.levelMinimiserField n m j hj B) = GField.expChart B :=
    funext fun μ ↦ funext fun x ↦ hW μ x
  refine ⟨⟨?_, hreg⟩, hW'⟩
  dsimp only [torusAverageMinimiser]
  rw [hW', ← P.levelMinimiserField_eq_torusBackground n m j hj]

end ZeroCouplingSetting

end CoreLean.WilsonLoop

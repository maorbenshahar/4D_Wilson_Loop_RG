import CoreLean.WilsonLoop.Core.MultiscaleBridge
import CoreLean.WilsonLoop.Core.UnitConfigAnalytic

/-!
# The averages `M^j` along analytic families

The lifts of Supplement `S-lem:level-lift`, `B_j = (1/i) log M^j(·)`, are analytic because the
averages `M^j` are holomorphic in the configuration near the trivial one (Core
`prop:relative-average-order`(i), `lem:average-domain`(ii)) and the logarithm is holomorphic near
`1` (Core `lem:logarithm`, `GaugeGroup.LieSpace.analyticAt_logChart_comp`).  This file states the
first along real analytic families of gauge fields through `1`, the form in which the analyticity
of the moved minimisers is stated (`ZeroCouplingSetting.analyticAt_levelMinimiser`).

## Main definitions

* `GField.AvgLoopsInBall S r j V`: the loops of the averages of `V` up to the level `j` lie in the
  open ball of radius `r`.

## Main statements

* `analyticAt_fieldAverage_apply_of_avgLoopsInBall`: along a family `V(p)` of gauge fields of the
  fine lattice whose values are real analytic at `p₀`, with the loops of the averages of `V(p₀)` in
  the ball, the values of the averages `M^j(V(p))` (`fieldAverage`) are real analytic at `p₀`;
  `GField.AnalyticFamilyAt.fieldAverage`: the same for analytic families.
* `analyticAt_fieldAverage_apply`: the case `V(p₀) = 1` (`GField.avgLoopsInBall_one`).

## Implementation notes

The averages are upstream's holomorphic `Mpow` with the domain and the logarithm of the Core
(`toConfig_fieldAverage_cast`), holomorphic along complex families through the trivial
configuration (`MultiscaleAverages.analyticAt_Mpow_inBall_apply`); the real statement follows by
`Config.analyticAt_comp_of_forall_analyticAt`.

## References

* Core `def:average`, `lem:average-domain`(ii), `prop:relative-average-order`(i).
* Supplement `S-lem:level-lift`(i).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open MultiscaleAverages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p₀ : E}

/-- **The loops of the averages of a gauge field lie in the open ball of radius `r`** up to the
level `j` (Core `def:average`, `lem:average-domain`): at every level `i < j`, `i < k`, the loops of
every bond of the average `M^i V` (upstream's `Mpow` with the domain `‖W - 1‖ < r` and the
logarithm of the Core) lie in the open ball of radius `r` about `1`, so that `M^{i+1} V` takes the
first branch of `eq:average` and is holomorphic in the field there. -/
def GField.AvgLoopsInBall (S : Scales) (r : ℝ) (j : ℕ) (V : GField G S.size) : Prop :=
  ∀ i, i < j → ∀ (hi : i < S.k) (κ : Fin 4) (y : Site (nn S.blockRadius S.mT S.k (i + 1))),
    ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
      (V.cast S.size_eq_nn).toConfig i).cast (nn_succ _ _ _ i hi)).AvgLoopsLtAt r
        (2 * S.blockRadius + 1) κ y

omit [CompactSpace G.carrier] in
/-- The loops up to a level lie in the ball up to every lower level. -/
theorem GField.AvgLoopsInBall.mono {S : Scales} {j j' : ℕ} {V : GField G S.size}
    (h : V.AvgLoopsInBall S r j) (hj : j' ≤ j) : V.AvgLoopsInBall S r j' :=
  fun i hi ↦ h i (hi.trans_le hj)

omit [CompactSpace G.carrier] in
/-- **The loops of the averages of the trivial field are trivial**: they lie in every open ball
about `1` (`Mpow_inBall_one`, `Config.avgLoopsLtAt_one`). -/
theorem GField.avgLoopsInBall_one (S : Scales) (hr : 0 < r) (j : ℕ) :
    (1 : GField G S.size).AvgLoopsInBall S r j := fun i _ hi κ y ↦ by
  rw [GField.cast_one, GField.toConfig_one, Mpow_inBall_one (by omega), Config.cast_one]
  exact Config.avgLoopsLtAt_one hr

/-- **The averages are analytic along the analytic families through a field whose averages have
their loops in the ball** (Core `lem:average-domain`(ii), `prop:relative-average-order`(i)): if
the values of the gauge fields `V(p)` of the fine lattice are real analytic at `p₀` and the loops of
the averages of `V(p₀)` up to the level `j` lie in the open ball of radius `r`, then the values of
`M^j(V(p))` (`fieldAverage`), `j ≤ k`, are real analytic at `p₀`.  The averages are upstream's
holomorphic `Mpow` with the domain and the logarithm of the Core (`toConfig_fieldAverage_cast`),
holomorphic along complex families through such a field
(`MultiscaleAverages.analyticAt_Mpow_inBall_apply`); the real statement follows by
`Config.analyticAt_comp_of_forall_analyticAt`. -/
theorem analyticAt_fieldAverage_apply_of_avgLoopsInBall (S : Scales) (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    {j : ℕ} (h₀ : (V p₀).AvgLoopsInBall S r j) (hj : j ≤ S.k) (μ : Fin 4)
    (y : Site (S.cellNum j)) :
    AnalyticAt ℝ (fun p ↦ ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat)) p₀ := by
  have e (p : E) : ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat) =
      ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
        ((V p).cast S.size_eq_nn).toConfig j μ (y.cast (Scales.cellNum_eq_nn hj)) : GLN) :
          Mat) := by
    rw [← toConfig_fieldAverage_cast hr S hj]
    simp only [GField.toConfig, GField.cast_apply_cast]
  simp only [e]
  refine Config.analyticAt_comp_of_forall_analyticAt
    (U := fun p ↦ ((V p).cast S.size_eq_nn).toConfig)
    (F := fun U ↦ ((Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU U j μ
      (y.cast (Scales.cellNum_eq_nn hj)) : GLN) : Mat)) (fun U X₀ hU hU₀ ↦ ?_) fun σ w ↦ ?_
  · refine analyticAt_Mpow_inBall_apply hr.lt_one.le hU j hj (fun i hi κ z ↦ ?_) μ _
    rw [hU₀]
    exact h₀ i hi (by omega) κ z
  · simp only [GField.toConfig, GField.cast_apply_eq]
    exact hV σ _

/-- **The averages are analytic along analytic families through `1`** (Core
`lem:average-domain`(ii), `prop:relative-average-order`(i), at the trivial field): if the values
of the gauge fields `V(p)` of the fine lattice are real analytic at `p₀` and `V(p₀) = 1`, then the
values of `M^j(V(p))` (`fieldAverage`), `j ≤ k`, are real analytic at `p₀`: the case
`GField.avgLoopsInBall_one` of `analyticAt_fieldAverage_apply_of_avgLoopsInBall`. -/
theorem analyticAt_fieldAverage_apply (S : Scales) (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (h1 : V p₀ = 1) {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (y : Site (S.cellNum j)) :
    AnalyticAt ℝ (fun p ↦ ((fieldAverage S hr j hj (V p) μ y : GLN) : Mat)) p₀ :=
  analyticAt_fieldAverage_apply_of_avgLoopsInBall S hr hV
    (by rw [h1]; exact GField.avgLoopsInBall_one S hr.pos j) hj μ y

/-- **The averages of an analytic family of gauge fields through a field whose averages have their
loops in the ball form an analytic family** (`analyticAt_fieldAverage_apply_of_avgLoopsInBall`). -/
theorem GField.AnalyticFamilyAt.fieldAverage {S : Scales} (hr : G.IsLogRadius r)
    {V : E → GField G S.size} (hV : GField.AnalyticFamilyAt V p₀) {j : ℕ}
    (h₀ : (V p₀).AvgLoopsInBall S r j) (hj : j ≤ S.k) :
    GField.AnalyticFamilyAt (fun p ↦ _root_.CoreLean.WilsonLoop.fieldAverage S hr j hj (V p)) p₀ :=
  fun μ y ↦ analyticAt_fieldAverage_apply_of_avgLoopsInBall S hr hV h₀ hj μ y

end WilsonLoop

end CoreLean

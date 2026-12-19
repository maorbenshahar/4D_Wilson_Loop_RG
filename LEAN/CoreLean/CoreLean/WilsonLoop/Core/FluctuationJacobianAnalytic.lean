import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The Jacobian of the coordinates of the fluctuation is analytic

The Jacobian of the coordinates of the fluctuation (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:jacobian`),

`𝒥(W, B̃) = ∏_{c ∈ 𝖼'} (σ₀ |det(L q_c)|)⁻¹ ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h_W ∂D̃_W/∂B (C_W B̃))`

(`fluctJacobian`), is built from objects holomorphic in the reference field and in the fluctuation:
the maps `L q_c` (`lem:unit-average-bond`(i)), invertible on a setting of the coordinates, the
density `σ` of the Haar measure on the ball of the chart (`lem:haar-density`), the coordinates
`B'_W(B̃)` (`thm:fluctuation-coordinates`) and the derivative of the holomorphic map `D̃_W`
(`prop:unit-linearising`(ii)).  So `𝒥` is jointly real analytic in the reference field, along real
analytic families of settings of the coordinates, and in the fluctuation on the ball
`‖B̃‖_∞ < a_8`, on which it is positive (`IsCoordinateSetting.fluctJacobian_pos`).  The
logarithm of the ratio `𝒥(gA)/𝒥(0)` in the remainder of the fluctuation (`eq:fluctuation-weight`)
is read through it (`ZeroCouplingSetting.eventually_analyticAt_log_stepJacobianRatio`).

## Main statements

* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticAt_fluctJacobian`: **the Jacobian is jointly
  real analytic** in the reference field and the fluctuation.

## Implementation notes

* **The settings.**  The reference fields `V(p)` form a setting of the coordinates for every `p`
  near `p₀`: the maps `L q_c` are invertible there and `D̃_{V(p)}` is defined on the ball of the
  radius `a_7` (`unitFixedRadius`), as `eventually_isCoordinateSetting_chainStepReference` gives it
  for the reference field of a step.
* **The proof** is owed: the factors are the determinants of the analytic families `L q_c`
  (`AnalyticAt.linearMap_det`, `analyticAt_unitQcLie_levelUnitData` at the trivial base), the
  density along the analytic coordinates (`analyticAt_unitProj_comp`, `analyticAt_unitH_comp`,
  `analyticOnNhd_unitD_apply_comp`), and the determinant of the derivative of the jointly analytic
  map `(p, B) ↦ h D̃(B)` (`AnalyticAt.fderiv_curry_right`).

## References

* Core `eq:jacobian`, `thm:fluctuation-coordinates`(iii), `lem:jacobian-factor`,
  `lem:unit-average-bond`(i), `prop:unit-linearising`(ii), `lem:haar-density`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ}
  {r : ℝ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}

/-- **The Jacobian of the coordinates of the fluctuation is jointly real analytic** (Core,
`eq:jacobian`, `thm:fluctuation-coordinates`(iii), `lem:unit-average-bond`(i),
`prop:unit-linearising`(ii), `lem:haar-density`): along a real analytic family `V` of gauge fields
which form a setting of the coordinates near `p₀`, for `a_8` with `(2 + 4L³C_ul) a_8 ≤ a_7`
(`eq:coordinates-constant`) and a fluctuation `B̃₀` with `‖B̃₀‖_∞ < a_8`, the Jacobian
`(p, B̃) ↦ 𝒥(V(p), B̃)` is real analytic at `(p₀, B̃₀)`.  It is positive there
(`IsCoordinateSetting.fluctJacobian_pos`). -/
theorem IsCoordinateSetting.analyticAt_fluctJacobian (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → GField G (L * m)}
    {p₀ : E} (hV : GField.AnalyticFamilyAt V p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r S (V p).toConfig (V p).toConfig) {a₈ : ℝ}
    (ha₈ : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B₀ : S.starBonds → LieSpace hG} (hB₀ : ‖lieForm hG S.starBonds B₀‖ < a₈) :
    AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      fluctJacobian hG r L S (V q.1).toConfig q.2) (p₀, B₀) := by
  sorry

end CoreLean.WilsonLoop

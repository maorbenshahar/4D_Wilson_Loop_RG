import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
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

* `CoreLean.Config.AnalyticFamilyAt.moveC`: a real analytic move of a real analytic family is a
  real analytic family.
* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticAt_linearisedForm`: the coordinates
  `B'_W(B̃)` are jointly real analytic in the reference field and the fluctuation.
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

/-- **A real analytic move of a real analytic family is a real analytic family**: the values of
`e^{iB(p)} U(p)` (`AverageHolo.moveC`) are real analytic at `p₀` where those of `U(p)` and the form
`B(p)` are, the moved values being holomorphic in the matrix coordinates of the configuration and
in the form (`AverageHolo.analyticAt_moveC_apply`). -/
theorem _root_.CoreLean.Config.AnalyticFamilyAt.moveC {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N n} {B : E → Form1 N n} {p₀ : E}
    (hU : Config.AnalyticFamilyAt U p₀) (hB : AnalyticAt ℝ B p₀) :
    Config.AnalyticFamilyAt (fun p ↦ AverageHolo.moveC (U p) (B p)) p₀ := fun σ w ↦ by
  have h := AverageHolo.analyticAt_moveC_apply (U := fun q : Form1 N n × Form1 N n ↦
    Config.ofForm q.1) (B := Prod.snd) (p₀ := (Config.toForm (U p₀), B p₀))
    (fun σ w ↦ (Config.analyticAt_ofForm_apply_toForm (U p₀) σ w).comp_of_eq analyticAt_fst rfl)
    analyticAt_snd σ w
  have h' := (h.restrictScalars (𝕜 := ℝ)).comp_of_eq
    ((Config.analyticAt_toForm_comp hU).prod hB) rfl
  simpa only [Function.comp_def, Config.ofForm_toForm] using h'

/-- **The coordinates `B'_W(B̃)` of the fluctuation are jointly real analytic** (derived; not
stated in the Core; from Core `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`,
`lem:unit-average-bond`(i), `prop:unit-linearising`(ii)): along a real analytic family `V` of gauge
fields which form a setting of the coordinates near `p₀`, for `a_8` with
`(2 + 4L³C_ul) a_8 ≤ a_7` and a fluctuation `B̃₀` with `‖B̃₀‖_∞ < a_8`,
`(p, B̃) ↦ B'_{V(p)}(B̃) = C B̃ - h D̃(C B̃)` (`linearisedForm`) is real analytic at `(p₀, B̃₀)`.

Planned proof: in the matrix coordinates `X` of the configurations (`Config.ofForm`), `C` and `h`
are holomorphic at the base (`analyticAt_unitProj_comp`, `analyticAt_unitH_comp`), and `D̃` is
holomorphic on the open set where the hypothesis of `lem:unit-average-bond` holds
(`analyticOnNhd_unitD_apply_comp`; near `1` this set is open by
`eventually_isNearTrivialWith_ofForm`); the real family is read through
`Config.analyticAt_comp_of_analyticAt_ofForm`. -/
theorem IsCoordinateSetting.analyticAt_linearisedForm (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → GField G (L * m)}
    {p₀ : E} (hV : GField.AnalyticFamilyAt V p₀)
    (hS : ∀ᶠ p in 𝓝 p₀, IsCoordinateSetting G r S (V p).toConfig (V p).toConfig) {a₈ : ℝ}
    (ha₈ : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B₀ : S.starBonds → LieSpace hG} (hB₀ : ‖lieForm hG S.starBonds B₀‖ < a₈) :
    AnalyticAt ℝ (fun q : E × (S.starBonds → LieSpace hG) ↦
      linearisedForm hG r L S (V q.1).toConfig q.2) (p₀, B₀) := by
  sorry

/-- **The Jacobian of the coordinates of the fluctuation is jointly real analytic** (derived; not
stated in the Core; from Core `eq:jacobian`, `thm:fluctuation-coordinates`(iii),
`lem:unit-average-bond`(i), `prop:unit-linearising`(ii), `lem:haar-density`): along a real
analytic family `V` of gauge fields which form a setting of the coordinates near `p₀`, for `a_8`
with `(2 + 4L³C_ul) a_8 ≤ a_7` (`eq:coordinates-constant`) and a fluctuation `B̃₀` with
`‖B̃₀‖_∞ < a_8`, the Jacobian `(p, B̃) ↦ 𝒥(V(p), B̃)` is real analytic at `(p₀, B̃₀)`.  It is
positive there (`IsCoordinateSetting.fluctJacobian_pos`).  The density factor reads the coordinates
`B'_{V(p)}(B̃)`, analytic by `IsCoordinateSetting.analyticAt_linearisedForm`. -/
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

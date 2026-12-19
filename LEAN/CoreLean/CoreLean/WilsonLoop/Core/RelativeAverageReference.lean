import CoreLean.RelativeAverageUniform
import CoreLean.SFAnalytic
import CoreLean.WilsonLoop.Core.UnitAverageTrivial
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.RightInverse

/-!
# The linear part of the relative average is a function of the box data

Core `prop:relative-average`(viii) ("one function for all positions and all tori"), (i): the
relative average `𝓜_V(B)(c)` at the bond `c` from `y` is the relative average on the reference
torus of size `4h + 2` at the base point `0` of the data of `V` and `B` on the box of `c`
(`RelativeAverage.relAvg_reference`).  On a torus which holds the box, `4h + 2 ≤ n`, the box
data `B ↦ refForm h B y` of the forms is onto, with the right inverse `refFormSection h y`
(`refFormL_refFormSection`), so the derivative in `B` passes through it with no condition on the
configuration (`ContinuousLinearMap.fderiv_comp_of_rightInverse`): the linear part `Q(V)` at `y`
is `Q` of the reference torus at the box data of `V`, composed with the box data
(`Qlin_eq_reference`).  This is the form of `RelativeAverage.Qlin_reference` (stated there for
`V = e^{iX}`, `X` small) for every configuration.

Along complex families of configurations through `1` the linear part is holomorphic
(`analyticAt_Qlin_apply_of_eq_one`, from `SFAnalytic.Qlin_family_analyticAt`).

## Main definitions

* `RelativeAverage.refFormSection h y`: a right inverse of the box data of the forms.

## Main statements

* `RelativeAverage.refFormL_refFormSection`: it is a right inverse on the tori with `4h + 2 ≤ n`.
* `RelativeAverage.relLog_eq_reference`, `RelativeAverage.Qlin_eq_reference`: `log 𝓜` and `Q` are
  those of the reference torus at the box data.
* `RelativeAverage.analyticAt_Qlin_apply_of_eq_one`: `Q(V)B` is holomorphic along complex families
  through `1`.

## References

* Core `prop:relative-average`(i), (viii), `eq:linear-part`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RelativeAverage

open AxialReference LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

variable (h) in
/-- **A right inverse of the box data of the forms**: the form on the torus whose value at the
bond `(ν, x)` is the value of `B` at the point of the reference torus of the offset `x - y`
(`AxialReference.rep`). -/
def refFormSection (y : Site n) :
    (Fin 4 → Site (4 * h + 2) → Mat) →L[ℂ] (Fin 4 → Site n → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ν x ↦ B ν fun σ ↦ ((rep y h x σ : ℤ) : ZMod (4 * h + 2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- **The box data are onto on a torus which holds the box**: for `4h + 2 ≤ n`, the box data of
`refFormSection h y B` are `B` (`AxialReference.rep_ofs`). -/
theorem refFormL_refFormSection (hn : 4 * h + 2 ≤ n) (y : Site n)
    (B : Fin 4 → Site (4 * h + 2) → Mat) : refFormL h y (refFormSection h y B) = B := by
  funext ν z
  have hr : rep y h (ofs y (rep (0 : Site (4 * h + 2)) h z)) = rep 0 h z :=
    rep_ofs y h fun σ ↦ by
      have := rep_range (0 : Site (4 * h + 2)) h z σ
      push_cast at this ⊢
      constructor <;> omega
  simp only [refFormL_apply, refForm, refFormSection, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, hr]
  congr 1
  funext σ
  rw [rep_cast, Pi.zero_apply, sub_zero]

/-- **`log 𝓜` is that of the reference torus at the box data** (Core `prop:relative-average`
(viii); `relAvg_reference`). -/
theorem relLog_eq_reference (V : Config N n) (B : Fin 4 → Site n → Mat) (y : Site n)
    (μ : Fin 4) : relLog V B y μ h = relLog (refConfig h V y) (refForm h B y) 0 μ h := by
  simp only [relLog, relAvg_reference h V B y μ]

/-- **The linear part of the relative average is that of the reference torus at the box data**
(Core `prop:relative-average`(viii), `eq:linear-part`): on a torus which holds the box,
`4h + 2 ≤ n`, `Q(V)` at `y` is `Q(V_ref)` at `0` composed with the box data, for every
configuration `V`: the box data are onto (`refFormL_refFormSection`), so the derivative passes
through them (`ContinuousLinearMap.fderiv_comp_of_rightInverse`). -/
theorem Qlin_eq_reference (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4) :
    Qlin V y μ h = (Qlin (refConfig h V y) 0 μ h).comp (refFormL h y) := by
  have e : (fun B ↦ relLog V B y μ h) =
      (fun B' ↦ relLog (refConfig h V y) B' 0 μ h) ∘ refFormL h y :=
    funext fun B ↦ relLog_eq_reference V B y μ
  rw [Qlin, Qlin, e, ContinuousLinearMap.fderiv_comp_of_rightInverse
    (refFormL_refFormSection (N := N) hn y), map_zero, ContinuousLinearMap.smul_comp]

/-- **The linear part of the relative average is holomorphic along complex families through `1`**
(Core `prop:relative-average`(i)): along every family `W` of configurations with holomorphic
values at `X₀` and `W(X₀) = 1`, `X ↦ Q(W(X))B` is holomorphic at `X₀`
(`SFAnalytic.Qlin_family_analyticAt`; the transports at `1` are holomorphic and covariant and its
loops lie in the domain of `Log`). -/
theorem analyticAt_Qlin_apply_of_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {W : X → Config N n} {X₀ : X} (hW : ∀ σ w, AnalyticAt ℂ (fun X ↦ ((W X σ w : GLN) : Mat)) X₀)
    (h1 : W X₀ = 1) (y : Site n) (μ : Fin 4) (B : Fin 4 → Site n → Mat) :
    AnalyticAt ℂ (fun X ↦ Qlin (W X) y μ h B) X₀ := by
  have h1' : W X₀ = oneC := by rw [h1, oneC_eq_one]
  refine (SFAnalytic.Qlin_family_analyticAt _ hW ?_ ?_ ?_).clm_apply analyticAt_const <;>
    rw [h1']
  exacts [goodAt_oneC _ _, goodAt_oneC _ _, loopsGood_oneC _ _ _]

end CoreLean.RelativeAverage

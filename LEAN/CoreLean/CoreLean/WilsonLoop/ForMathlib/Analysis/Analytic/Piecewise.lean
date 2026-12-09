import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Data.Finset.Piecewise

/-!
# Analyticity of a piecewise family of points of a finite product

For analytic families `u`, `v : D → ι → F` of points of a finite product and a finite set `t`
of coordinates, the family `p ↦ t.piecewise (u p) (v p)`, which takes the coordinates of `u p`
on `t` and those of `v p` elsewhere, is analytic: each of its coordinates is a coordinate of
`u` or of `v`.

## Main statements

* `AnalyticAt.finsetPiecewise`.

## Implementation notes

This is the analyticity used by the Core's coefficients `ParamExp.coeff` of functions of the
parameters `s(Δ)` (`lem:parameter-expansion`), when some of the parameters are frozen at the
base point: `p ↦ t.piecewise p s` is analytic.
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : D}

/-- **A piecewise family of points is analytic**: for analytic families `u`, `v` of points of a
finite product, `p ↦ t.piecewise (u p) (v p)`, the values of `u p` on `t` and of `v p` elsewhere,
is analytic. -/
theorem AnalyticAt.finsetPiecewise {ι : Type*} [Fintype ι] {t : Finset ι}
    [∀ i, Decidable (i ∈ t)] {u v : D → ι → F} (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) :
    AnalyticAt 𝕜 (fun p ↦ t.piecewise (u p) (v p)) x := by
  refine AnalyticAt.pi fun i ↦ ?_
  have hi := (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ F) i).analyticAt
  by_cases h : i ∈ t
  · simp only [Finset.piecewise_eq_of_mem _ _ _ h]
    exact (hi _).comp hu
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact (hi _).comp hv

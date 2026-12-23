import CoreLean.WilsonLoop.Core.PolarisationComp

/-!
# The polarisation of a function of a field and an independent variable

A function `H(B, c)` of a field `B` and of an independent variable `c` has the two mixed second
derivatives and the second derivative in `c` at the origin.  This file reads the first two along an
orbit, when `c = 0` is stationary at the origin.

## Main statements

* `polarisation_eq_zero_of_transport`: the mixed derivative vanishes in the directions of an orbit
  along which the second variable is transported linearly, if the second variable is stationary at
  the origin.

## References

* Supplement `S-prop:current-terms` (c), (e), `S-eq:theta-trace`.
-/

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The mixed derivative vanishes along an orbit** (`S-prop:current-terms` (c), (e)): suppose that
near the origin the restriction of `H` to each line `ℝ c` above `g(p)` is its restriction to some
line `ℝ d` above the origin, and that `∂₂H(0, 0) = 0`.  Then `∂₂H(g(p), 0) = 0` near the origin,
so that `D²H(0)[Dg(0) v, c] = 0`.  Only the existence of `d` is needed, at each `p` and `c`. -/
theorem polarisation_eq_zero_of_transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : E × F → W} {g : X → E} (hH : ContDiffAt ℝ 2 H 0) (h0 : ∀ c, fderiv ℝ H 0 (0, c) = 0)
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0)
    (ht : ∀ᶠ p in 𝓝 0, ∀ c : F, ∃ d : F, ∀ t : ℝ, H (g p, t • c) = H (0, t • d))
    (v : X) (c : F) : polarisation H (fderiv ℝ g 0 v, 0) (0, c) = 0 := by
  have he (a : E) (ha : DifferentiableAt ℝ H (a, 0)) (d : F) :
      HasDerivAt (fun t : ℝ ↦ H (a, t • d)) (fderiv ℝ H (a, 0) (0, d)) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ (a, t • d)) (0, d) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) a).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const d)
    exact ha.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp)
  let k := fun p ↦ (g p, (0 : F))
  have hk := hg.hasFDerivAt.prodMk (hasFDerivAt_const (0 : F) (0 : X) (𝕜 := ℝ))
  have hk0 : k 0 = 0 := Prod.ext hg0 rfl
  have hz : (fun p ↦ fderiv ℝ H (k p) (0, c)) =ᶠ[𝓝 0] (fun _ ↦ (0 : W)) := by
    have hT : Tendsto k (𝓝 0) (𝓝 0) := by
      exact hk0 ▸ (show Tendsto k (𝓝 0) (𝓝 (k 0)) from hk.continuousAt)
    filter_upwards [ht, hT.eventually (hH.eventually_differentiableAt (by norm_num))]
      with p hp hd
    obtain ⟨d, hd'⟩ := hp c
    have ha := he (g p) hd c
    rw [funext hd'] at ha
    exact (ha.unique (he 0 (hH.differentiableAt (by norm_num)) d)).trans (h0 d)
  have hh : HasFDerivAt (fderiv ℝ H) (polarisation H) (k 0) := by
    rw [hk0]
    exact (hH.differentiableAt_fderiv le_rfl).hasFDerivAt
  have h := (hh.comp 0 hk).clm_apply
    (hasFDerivAt_const (0, c) (0 : X) (𝕜 := ℝ))
  have h' := h.fderiv.symm.trans (hz.fderiv_eq.trans (fderiv_const_apply _))
  simpa [polarisation] using DFunLike.congr_fun h' v

end CoreLean.WilsonLoop

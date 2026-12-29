module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.RealPoints
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealForm
public import Mathlib.Analysis.Convex.Star

/-!
# The identity theorem from the real points of a star-shaped set

Let `P` be a set in a complex normed space which is star-shaped about a point `p₀`, and `T` a set
such that every point of `P` is `p₀ + x + iy` with `p₀ + ax + by ∈ T` for all small real `a`, `b`.
An analytic map on `P` which vanishes on `T` vanishes on `P`: near `p₀` on the complex line through
a point `p` this is the case of two variables (`AnalyticOnNhd.eventuallyEq_zero_of_real`), and it
extends along the segment from `p₀` to `p`.  The set `P` need not be open: it may be a closed
polydisc, or lie in a complex subspace.

## Main statements

* `AnalyticOnNhd.eq_zero_of_starConvex_of_real`: the general form.
* `RealForm.eq_zero_of_starConvex`: for the points of a real form `e : RealForm V E` near `p₀`.
-/

@[expose] public section

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- **The identity theorem from the real points of a star-shaped set**: let `P` be star-shaped about
`p₀`, and let every `p ∈ P` be `p₀ + x + iy` with `x`, `y` such that `p₀ + ax + by ∈ T` for all
small real `a`, `b`.  A map analytic on `P` which vanishes on `T` vanishes on `P`. -/
theorem AnalyticOnNhd.eq_zero_of_starConvex_of_real {f : E → F} {P T : Set E} {p₀ : E}
    (hf : AnalyticOnNhd ℂ f P) (hP : StarConvex ℝ p₀ P)
    (hT : ∀ p ∈ P, ∃ x y : E, p = p₀ + (x + Complex.I • y) ∧
      ∀ᶠ c : Fin 2 → ℝ in 𝓝 0, p₀ + ((c 0 : ℂ) • x + (c 1 : ℂ) • y) ∈ T)
    (h0 : ∀ p ∈ T, f p = 0) : ∀ p ∈ P, f p = 0 := by
  intro p hp
  obtain ⟨x, y, hpxy, hev⟩ := hT p hp
  have hp₀ : p₀ ∈ P := by
    simpa using hP hp zero_le_one le_rfl (add_zero (1 : ℝ))
  -- near `p₀` the map vanishes on the complex plane through `x` and `y`
  set Φ : (Fin 2 → ℂ) → E := fun c ↦ p₀ + (c 0 • x + c 1 • y) with hΦ
  have hΦa (c) : AnalyticAt ℂ Φ c :=
    analyticAt_const.add ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
      0).analyticAt c).smul analyticAt_const).add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ)
          1).analyticAt c).smul analyticAt_const))
  have hΦ0 : Φ 0 = p₀ := by simp [hΦ]
  have han : AnalyticAt ℂ (fun c ↦ f (Φ c)) 0 :=
    AnalyticAt.comp (g := f) (hΦ0.symm ▸ hf p₀ hp₀) (hΦa 0)
  have hre : Tendsto (fun c : Fin 2 → ℂ ↦ fun i ↦ (c i).re) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun c : Fin 2 → ℂ ↦ fun i ↦ (c i).re).tendsto' 0 0 (by ext; simp)
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 (han.eventually_analyticAt.and
    (hre.eventually hev))
  have hzero := AnalyticOnNhd.eventuallyEq_zero_of_real (fun c hc ↦ (hU c hc).1) hUo
    (fun c hc hcr ↦ h0 _ <| by
      have hi (i) : ((c i).re : ℂ) = c i := Complex.conj_eq_iff_re.1 (congrFun hcr i)
      simpa only [hΦ, hi] using (hU c hc).2) h0U (star_zero _)
  -- the complex line from `p₀` to `p`
  set γ : ℂ → E := fun s ↦ p₀ + s • (x + Complex.I • y) with hγ
  have hγa (s) : AnalyticAt ℂ γ s :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ0 : (fun s ↦ f (γ s)) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun s : ℂ ↦ (![s, s * Complex.I] : Fin 2 → ℂ)) (𝓝 0) (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i ↦ ?_
      fin_cases i
      · exact tendsto_id
      · exact (continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)
    filter_upwards [ht.eventually hzero] with s hs
    simpa [hΦ, hγ, smul_add, smul_smul] using hs
  have hmem : ∀ s ∈ ((↑) : ℝ → ℂ) '' Icc 0 1, γ s ∈ P := by
    rintro _ ⟨s, hs, rfl⟩
    have h := hP hp (sub_nonneg.2 hs.2) hs.1 (by ring)
    have e : (1 - s) • p₀ + s • p = γ s := by
      change _ = p₀ + (s : ℂ) • (x + Complex.I • y)
      rw [hpxy, Complex.coe_smul, smul_add s, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    exact e ▸ h
  have hcon : IsPreconnected (((↑) : ℝ → ℂ) '' Icc 0 1) :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have key := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s ↦ f (γ s)) (fun s hs ↦ (hf _ (hmem s hs)).comp (hγa s)) hcon
    (z₀ := 0) ⟨0, by simp, by simp⟩ hγ0 ⟨1, by simp, Complex.ofReal_one⟩
  simpa [hγ, ← hpxy] using key

/-- **The identity theorem from the points of a real form** `e : V ⊕ iV ≃ E`: an analytic map on a
set `P`, star-shaped about `p₀`, which vanishes on a set `T` that contains the points `p₀ + a` with
`a ∈ V` near `p₀`, vanishes on `P`. -/
theorem RealForm.eq_zero_of_starConvex {V : Type*} [AddCommGroup V] [Module ℝ V] (e : RealForm V E)
    {f : E → F} {P T : Set E} {p₀ : E} (hf : AnalyticOnNhd ℂ f P) (hP : StarConvex ℝ p₀ P)
    (hT : ∀ᶠ p in 𝓝 p₀, ∀ a : V, p = p₀ + e.incl a → p ∈ T) (h0 : ∀ p ∈ T, f p = 0) :
    ∀ p ∈ P, f p = 0 := by
  refine hf.eq_zero_of_starConvex_of_real hP (fun p _ ↦ ?_) h0
  set v := e.equiv.symm (p - p₀) with hv
  refine ⟨e.incl v.1, e.incl v.2, ?_, ?_⟩
  · rw [← e.equiv_apply, hv, e.equiv.apply_symm_apply, add_sub_cancel]
  · have hc : Tendsto (fun c : Fin 2 → ℝ ↦
        p₀ + ((c 0 : ℂ) • e.incl v.1 + (c 1 : ℂ) • e.incl v.2)) (𝓝 0) (𝓝 p₀) :=
      (by fun_prop : Continuous _).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually hT] with c h
    refine h (c 0 • v.1 + c 1 • v.2) ?_
    rw [map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]

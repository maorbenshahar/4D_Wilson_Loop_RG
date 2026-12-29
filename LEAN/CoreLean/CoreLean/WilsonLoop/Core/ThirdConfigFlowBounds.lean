module

public import CoreLean.WilsonLoop.Core.LinkSource

/-!
# Enlarging the constants of the collar flow

Before restricting the collar for `prop:third-configuration`, arrange the
lower bounds on the constants of `lem:collar-flow` used in the estimates
at the real centre. The maps themselves stay fixed.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LocalisedSetting LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {ν : FlowNumbers} {ϑ Cfl cg : ℝ} {Cβ : ℝ → ℝ}

private theorem enlarge_flow [CompactSpace G.carrier] {S : Scales} {e R e' R' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
    {𝔖 : LocalisedSetting he R he' R'} (h : 𝔖.HasCollarFlow hr hG ν ϑ Cfl cg Cβ)
    {F g : ℝ} {B : ℝ → ℝ} (hf : Cfl ≤ F) (hg : cg ≤ g) (hb : ∀ β, Cβ β ≤ B β) :
    𝔖.HasCollarFlow hr hG ν ϑ F g B := by
  intro t ht U hu Z hz
  obtain ⟨y, k, H⟩ := h t ht U hu Z hz
  refine ⟨y, k, fun τ I hi ↦ ?_, H.holomorphic, H.real⟩
  have hI := H.isCollarFlow τ I hi
  have hn (x) := add_nonneg (weightedUnitNorm_nonneg (𝔖 := 𝔖) (δ := ν.rate)
    (U := (U.extend 1).toConfig) (c := I.move) (x := x))
    (dataNorm_nonneg (E := I.exponent) (δ := ν.rate) (𝔖 := 𝔖) (x := x))
  refine { hI with
    isFormBoundAt := ?_, norm_gauge_sub_one_le := ?_, exists_form := ?_
    current_le := ?_, unitNorm_sub_le := ?_, unitHolder_le := ?_ }
  · exact fun x hx ↦ (hI.isFormBoundAt x hx).mono (mul_le_mul_of_nonneg_right hf (hn x))
  · intro x hx m hm
    exact (hI.norm_gauge_sub_one_le x hx m hm).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg (div_nonneg (𝔖.D'.spacingAt_pos _).le
        (𝔖.D.spacingAt_pos _).le)) ((hn x).trans (hm x hx rfl)))
  · obtain ⟨A, ha, he, hs, hl⟩ := hI.exists_form
    refine ⟨A, ha, he, fun s hsrc x hx ↦ (hs s hsrc x hx).mono ?_,
      fun x hx u hu' hloc ↦ (hl x hx u hu' hloc).mono ?_⟩
    · have := (hn x).trans (hsrc x hx)
      have := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans
        (hi.isFlowBase.isBaseRep.unitNorm_le x hx)
      gcongr
    · have := hn x
      have := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (hloc x hx (by simp [d1_self])).1
      gcongr
  · intro s hsrc u hu' hform x hx
    exact (hI.current_le s hsrc u hu' hform x hx).trans (mul_le_mul_of_nonneg_right hf
      (add_nonneg (add_nonneg (hu.unitGauge x hx).nonneg
        ((unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (hform x (𝔖.Y_subset_plusSites hx))))
        ((hn x).trans (hsrc x hx))))
  · intro β hβ hβ' x hx
    exact (hI.unitNorm_sub_le β hβ hβ' x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb β) (Real.rpow_nonneg
        (div_nonneg (𝔖.D'.spacingAt_pos x).le (𝔖.D.spacingAt_pos x).le) β))
      (add_nonneg holderUnitNorm_nonneg dataNorm_nonneg))
  · intro β hβ hβ' x hx m hm
    exact (hI.unitHolder_le β hβ hβ' x hx m hm).trans (mul_le_mul_of_nonneg_right (hb β)
      ((add_nonneg holderUnitNorm_nonneg dataNorm_nonneg).trans (hm x hx (by simp [d1_self]))))

/-- The numerical bounds for the real centre of `prop:third-configuration`
can be imposed before restricting the radius for `lem:chain-link`. -/
theorem MinimiserConstants.IsCollarFlowConstants.exists_third_flow [CompactSpace G.carrier]
    {L eMc : ℕ} {K : MinimiserConstants G r L}
    (h : K.IsCollarFlowConstants hr hG eMc ν ϑ Cfl cg Cβ) :
    ∃ (F g : ℝ) (B : ℝ → ℝ), Real.exp (8 * L * ν.rate) ≤ F ∧ 0 ≤ g ∧ (∀ β, 0 ≤ B β) ∧
      K.IsCollarFlowConstants hr hG eMc ν ϑ F g B := by
  refine ⟨max Cfl (Real.exp (8 * L * ν.rate)), max cg 0, fun β ↦ max (Cβ β) 0,
    le_max_right _ _, le_max_right _ _, fun _ ↦ le_max_right _ _,
    h.pos, h.nonneg.trans (le_max_left _ _), ?_, ?_⟩
  · intro S hS f R hf D he hef hR n hn hn' hD eg heg he' hg Y hY
    exact enlarge_flow (h.localised hS D he hef hR n hn hn' hD eg heg he' hg Y hY)
      (le_max_left _ _) (le_max_left _ _) (fun _ ↦ le_max_left _ _)
  · intro S hS f R hf he 𝔖 hef hR n hn hn' eg heg he' Y hy hw
    exact enlarge_flow (h.refinement hS 𝔖 hef hR n hn hn' eg heg he' Y hy hw)
      (le_max_left _ _) (le_max_left _ _) (fun _ ↦ le_max_left _ _)

end CoreLean.WilsonLoop

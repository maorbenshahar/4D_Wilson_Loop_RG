import CoreLean.WilsonLoop.Core.BoundaryChangeExistence
import CoreLean.WilsonLoop.Core.OldTestsExistence
import CoreLean.WilsonLoop.Core.StepReferenceFamily
import CoreLean.WilsonLoop.Core.WLRegime

/-!
# The numbers of a step of the Core — `lem:old-tests`, `prop:boundary-change`

The results of the Core on a step hold with numbers which depend on the numbers of `thm:minimiser`
and on the block size `M_c = L^{eMc}` of the minimal sequences only: `c₈`, `C₁₂` and `δ₂` of
`lem:old-tests`, `c_bc` and `C₁₃` of `prop:boundary-change`, and the bound on `ε'` of the case of a
step of `thm:fluctuation-coordinates`.  [WL] `app:constants` takes them from the Core at stage 2,
before the block sizes `M₂`, `M`, the constants `A₀`, `A₁` of the thresholds and `γ`.  This file
gathers them, with the properties which the choice of the later constants reads, and proves that
they exist.

All small numbers are numbers of `lem:old-tests` (`IsMinimalOrbit.eventually_isOldTestsConstants`),
so `C₁₂` is chosen beyond `1` there; the numbers of `prop:boundary-change` exist for such numbers
with a lower rate `δ₂` (`IsOldTestsConstants.exists_isBoundaryChangeConstants`), which keeps `C₁₂`.

## Main definitions

* `StepConstants`: the numbers of the three results, with `C₁₂ > 0`.
* `MinimiserConstants.IsStepConstants`: they are numbers of the three results for the numbers `K` of
  `thm:minimiser` and the block size `M_c`, for which `M_c ≥ L (R₂ + 1) M₁`.

## Main statements

* `MinimiserConstants.of_sigma_eq`: transport of a property along an equality of the log radius and
  the numbers of `thm:minimiser`.
* `MinimiserConstants.IsMinimalOrbit.eventually_exists_isStepConstants`: they exist for every large
  block size `M_c`, "large" in terms of the numbers of `thm:minimiser`.  This rests on the open
  steps of `lem:old-tests` (`MinimiserConstants.IsMinimalOrbit.eventually_isOldTestsConstants`).

## References

* Core, `thm:minimiser`, `eq:layer-condition`, `lem:old-tests`, `prop:boundary-change`,
  `thm:fluctuation-coordinates`.
* [WL] `app:constants`, stage 2.
-/

open Filter

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The numbers of the results of the Core on a step** (Core `lem:old-tests`,
`prop:boundary-change`, `thm:fluctuation-coordinates`): the numbers `c₈`, `C₁₂`, `δ₂` of
`lem:old-tests`, with `C₁₂ > 0`, the numbers `c_bc`, `C₁₃` of `prop:boundary-change`, and the bound
on `ε' = 2 L² (1 + κ_s) ε̂` of the reference families.  Their property is
`MinimiserConstants.IsStepConstants`. -/
structure StepConstants where
  /-- The numbers of `lem:old-tests`. -/
  O : OldTestsConstants
  /-- The numbers of `prop:boundary-change`. -/
  B : BoundaryChangeConstants
  /-- The bound on `ε'` for the reference families of `thm:fluctuation-coordinates`. -/
  cRef : ℝ
  /-- `C₁₂ > 0`, so that the hypothesis `ϑ_n ≤ (π/2) C₁₂ ε_n` of `lem:step-term` can be met by a
  small ratio `A₁ / A₀`. -/
  C₁₂_pos : 0 < O.C₁₂
  /-- `c_ref > 0`, so that `ε' ≤ c_ref` can be met by a small `γ`. -/
  cRef_pos : 0 < cRef

/-- `min {c₈, (π/2) C₁₂} > 0`: the conditions `A₁ ≤ c₈ A₀` and `A₁ ≤ (π/2) C₁₂ A₀` can be met by a
small ratio `A₁ / A₀`. -/
theorem StepConstants.min_c₈_C₁₂_pos (Q : StepConstants) :
    0 < min Q.O.c₈ (Real.pi / 2 * Q.O.C₁₂) :=
  lt_min Q.O.c₈_pos (mul_pos Real.pi_div_two_pos Q.C₁₂_pos)

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **A property of the log radius and the numbers of `thm:minimiser` holds at equal pairs.**  The
type of the numbers depends on the log radius, so run data share them with a setting by an equality
of pairs `(r_G, K)`. -/
theorem of_sigma_eq {p : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop} {r r' : ℝ}
    {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L}
    (e : (⟨r, K⟩ : Σ r, MinimiserConstants G r L) = ⟨r', K'⟩) {hr' : G.IsLogRadius r'}
    (h : p r' hr' K') (hr : G.IsLogRadius r) : p r hr K := by
  cases e
  exact h

/-- **The numbers `Q` are those of the results of the Core on a step** for the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}`: `thm:minimiser` holds at `K`,
`M_c ≥ L (R₂ + 1) M₁`, and `Q` has the properties of the numbers of `lem:old-tests`,
`prop:boundary-change` and the case of a step of `thm:fluctuation-coordinates`. -/
structure IsStepConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (Q : StepConstants) : Prop where
  /-- `thm:minimiser` holds at the numbers `K`. -/
  isMinimalOrbit : K.IsMinimalOrbit hr hG
  /-- `M_c ≥ L (R₂ + 1) M₁` (Core, the first condition of `eq:layer-condition`). -/
  L_mul_R₂_add_one_mul_M₁_le : L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc
  /-- `c₈`, `C₁₂`, `δ₂` are numbers of `lem:old-tests` for `K` and `M_c`. -/
  isOldTestsConstants : K.IsOldTestsConstants hr hG eMc Q.O
  /-- `c_bc`, `C₁₃` are numbers of `prop:boundary-change` for `K`, `M_c` and these numbers. -/
  isBoundaryChangeConstants : K.IsBoundaryChangeConstants hr hG eMc Q.O Q.B
  /-- `c_ref` is a number of the case of a step of `thm:fluctuation-coordinates` for `K`. -/
  isStepReferenceConstant : K.IsStepReferenceConstant hr hG Q.cRef

/-- **The numbers of the results of the Core on a step exist** (Core `lem:old-tests`,
`prop:boundary-change`, `thm:fluctuation-coordinates`): for a compact connected group and numbers
`K` at which `thm:minimiser` holds, there are such numbers for every large block size
`M_c = L^{eMc}`, with `M_c ≥ L (R₂ + 1) M₁`; how large it has to be depends on `K`.  The proof is
complete apart from the open steps of `lem:old-tests` on which `eventually_isOldTestsConstants`
rests. -/
theorem IsMinimalOrbit.eventually_exists_isStepConstants [ConnectedSpace G.carrier]
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∃ Q : StepConstants, K.IsStepConstants hr hG eMc Q := by
  obtain ⟨c, hc, href⟩ := HistoryTests.exists_isStepReferenceFamily K hr hG
  filter_upwards [hK.eventually_isOldTestsConstants,
    eventually_ge_atTop (L * (K.R₂ + 1) * K.M₁)] with eMc hO heMc
  -- `C₁₂ ≥ 1`, which the change of the rate for `prop:boundary-change` keeps
  obtain ⟨O, hO, hC₁₂⟩ := (hO.and (OldTestsConstants.eventually_le_C₁₂ 1)).exists
  obtain ⟨δ, hδ, hle, B, hB⟩ := hO.exists_isBoundaryChangeConstants
  exact ⟨⟨O.withδ₂ δ hδ, B, c, one_pos.trans_le hC₁₂, hc⟩, hK,
    heMc.trans (Nat.lt_pow_self K.one_lt_L).le, hO.mono (OldTestsConstants.withδ₂_le hle), hB, href⟩

end MinimiserConstants

end WilsonLoop

end CoreLean

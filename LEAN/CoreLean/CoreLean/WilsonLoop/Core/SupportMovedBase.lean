module

public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

/-!
# The moved minimiser on a support without a continuation

`lem:support-moved-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a
minimal configuration `U₀` on a support `W` with its data: the moved configurations
`(e^{ia₀𝒜_B}U₀)^{u_B}` need no continuation of `U₀` beyond `W` with the bounds `eq:base-setting`,
as `thm:background-field` on a support does (`HasSupportBackgroundField`).  This file states it as
one theorem at fixed numbers.

## Main definitions

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser K hr hG Kd`: `lem:support-moved-minimiser` at the
  numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field`, a named hypothesis.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.hasSupportBackgroundField`: it gives
  `HasSupportBackgroundField` at the same numbers.

## References

* Core, `lem:support-moved-minimiser`, `thm:background-field`(ii), (iii), `thm:support`,
  `thm:critical`(ii), `lem:nested-dirichlet`, `lem:continuation-independence`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The moved minimiser on a support without a continuation** (Core,
`lem:support-moved-minimiser`), at the numbers `K` of `thm:minimiser` and `Kd` of
`thm:background-field`: for every sequence and support of the numbers `K`, data `V₀` regular on the
support `W` with a constant `ε` such that `C'_d ε ≤ a^v_1`, and a minimal configuration `U₀` on `W`
for `V₀`, every gauge field `U` which is `U₀` on the bonds of `W` is a base of the background field
on `W`, on the polydisc of the radius `C_d ε` (`DomainSeq.IsSupportBackgroundBase`).  Nothing is
asked of `U` beyond `W`; this is `HasSupportBackgroundField` without the neighbourhood of `W` and
the bounds of `U` there.

The form `𝒜_B` of the Core is the Landau family of the base, with the Dirichlet domain `W`, and
`Kd.B₆` is here the constant `C_mm ≥ B₆` of `eq:support-moved-bounds`.  The gauge condition
`RD*𝒜_B = 0` of the lemma is that of the domain `W`: the gauge functions which define `R` vanish at
the points of `Γ₀`, so that `R` is the same for `W` and for its inner domain `W°` (upstream's
`WalkLocal.retained_nested_scalar_remainder`, where the operators of both are invertible).

*A named hypothesis, not proved here.*  As `HasSupportBackgroundField`, it is the Core's claim at
the Core's numbers only ("with a smaller number `a^v_1` in `thm:minimiser` if necessary"): it is to
be discharged as `∃ K Kd` with the numbers the Core chooses, never for every `K` with
`MinimiserConstants.IsMinimalOrbit`.

*Two clauses are not in the Core's lemma.*  Their arguments, on paper only, are these.
* **The uniqueness at real rows** (`IsSupportBackgroundBase.isLandauUniqueOn`).  The bonds of `W`
  which are not bonds of `W°` belong to `Γ₀`, where the relative average of a form is the form; so
  the constraint fixes the form there.  The rest is a critical form of `W°` about the configuration
  moved on these bonds, and it is unique in the ball by `thm:critical`(ii).
* **Every continuation `U`.**  The conditions on the form read `U` on the bonds of `W` only.  For
  `R` this is upstream's `WalkLocal.retained_continuation_scalar_operators`, which holds for any two
  configurations equal on the bonds of `W`.  The norms read `U` off `W` only through isometries, at
  points of `Γ₀`, so that the triangle inequality at the spacing `a₀` bounds these terms by the
  values of the form, with a larger `C_mm`.  The gauge transformation `u_B` is `1` off `Ω₁ ⊂ W`, and
  on a block of the determining set in `Ω₁` it reads the configurations on the bonds of the block
  only (upstream's `RetainedGauge.admissibleTransformationWith_congr_on_determining_block`).

Upstream has the existence of the moved minimiser on its own sequences
(`RetainedVariational.RetainedSupportMovedMinimiserAt`, with
`RetainedSupportMovedMinimiserUniformTheoremWith`), for `U₀` continued in one particular way, and
with the Landau gauge of the inner domain.  To discharge this hypothesis from it one needs the
transfer to the sequences `DomainSeq`, to every continuation, and from `W°` to `W`, and the
uniqueness. -/
def HasSupportMovedMinimiser (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) : Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun {S} {e} {_} {R} _ D W ↦
    L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
    ∀ (V₀ : Data G S) (U₀ : SupportField G W) (ε : ℝ),
      0 ≤ ε → Kd.Cd' * ε ≤ K.a₁v → IsRegularData hr D W V₀ ε →
      IsMinimal hr D W hG K.a₀v V₀ U₀ →
      ∀ U : GField G S.size, SupportField.restrict W U = U₀ →
        D.IsSupportBackgroundBase hG W K.a₀v V₀ U (Kd.Cd * ε) Kd.B₆

/-- **The moved minimiser gives the background field on the supports** (Core,
`lem:support-moved-minimiser`: "the configuration `eq:moved-minimiser` … at every continuation of
`U₀` at which that theorem holds"): `HasSupportMovedMinimiser` gives `HasSupportBackgroundField` at
the same numbers, whatever the numbers of `thm:propagators`. -/
theorem HasSupportMovedMinimiser.hasSupportBackgroundField {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
    (h : HasSupportMovedMinimiser K hr hG Kd) (Pn : PropagatorNumbers L K.R₂) :
    HasSupportBackgroundField K hr hG Pn Kd :=
  fun _ _ _ _ _ D hD heM₁ W hM hR V₀ U₀ ε hε hε' hV₀ hU₀ U _ hU _ _ ↦
    h D hD heM₁ W hM hR V₀ U₀ ε hε hε' hV₀ hU₀ U hU

end CoreLean.WilsonLoop

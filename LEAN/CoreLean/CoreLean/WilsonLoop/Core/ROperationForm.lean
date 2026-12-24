module

public import CoreLean.WilsonLoop.Core.CarriedStep
public import CoreLean.WilsonLoop.Core.ROperationMean

/-!
# The component forms of the terms of `𝐑ϱ` — `def:density`(iv), `thm:r-operation`(i), (v)

Core `def:density`(iv) (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks that the fields of a term
split into the Haar distributed field and fields attached to the components of its region of large
fields (`DensityTerm.ComponentForm`), and the step reads its state off the Haar block as a function
of the latter only (`DensityTerm.ComponentForm.StateLocal`).  This file names the property that the
operation `𝐑` keeps such forms of a term, and derives the forms of the terms of `𝐑ϱ` from it.

## Main definitions

* `CoreTerm.RKeepsStateLocal`: the operation `𝐑` keeps the component forms of a term whose state is
  local on the fibres.

## Main statements

* `Density.exists_stateLocal_rOperationMean`: the terms of `𝐑ϱ` have component forms whose state is
  local on the fibres if those of `ϱ` have and `𝐑` keeps them.

## References

* Core, `def:density`(iv), `def:r-operation`(iv), `thm:r-operation`(i), (v).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

/-- **The operation `𝐑` keeps the component forms of a term** (Core, `def:density`(iv) for the terms
of `𝐑ϱ`, `thm:r-operation`(i), (v)): if the term `t` has a component form whose state off the Haar
block reads the fields of the components only (`DensityTerm.ComponentForm.StateLocal`), so has every
part of `𝐑` on it (`CoreTerm.rOperationCoreTerm`), at every choice `r` of the orientations and `ρ`
of the treated components and of those of the first class. -/
def CoreTerm.RKeepsStateLocal (t : CoreTerm C G n) (P : ROperationParams) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) :
    Prop :=
  ∀ f : t.ComponentForm, f.StateLocal →
    ∀ (r : t.label.Orientations P.toOperationParams)
      (ρ : t.label.SmallOldChoice P.toOperationParams),
      ∃ g : (t.rOperationCoreTerm P hL 𝔫 r.extend s c 𝔱 ρ.choice).ComponentForm, g.StateLocal

/-- **The terms of `𝐑ϱ` have component forms whose state is local on the fibres** (Core,
`def:density`(iv), `thm:r-operation`(i), (v)) if the terms of `ϱ` have and the operation keeps them
(`CoreTerm.RKeepsStateLocal`): the weights of the mean over the orientations keep them
(`DensityTerm.ComponentForm.StateLocal.mulIntegrand`). -/
theorem Density.exists_stateLocal_rOperationMean {ϱ : Density C G n} {P : ROperationParams}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G}
    {𝔱 : TransportRule G C.toScales} (hϱ : ∀ i, ∃ f : (ϱ.term i).ComponentForm, f.StateLocal)
    (h : ∀ i, (ϱ.term i).RKeepsStateLocal P hL 𝔫 s c 𝔱)
    (p : (ϱ.rOperationMean P hL 𝔫 s c 𝔱).Index) :
    ∃ f : ((ϱ.rOperationMean P hL 𝔫 s c 𝔱).term p).ComponentForm, f.StateLocal := by
  obtain ⟨f, hf⟩ := hϱ p.1
  obtain ⟨g, hg⟩ := h p.1 f hf p.2.1 p.2.2
  exact ⟨_, hg.mulIntegrand _ measurable_const⟩

end WilsonLoop

end CoreLean

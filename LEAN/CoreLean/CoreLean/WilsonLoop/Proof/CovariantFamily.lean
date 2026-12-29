module

public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientChain

/-!
# The covariance of a family under the isometries of the torus — Core `def:regular-terms`(iv)

The clause (iv) of Core `def:regular-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`): the total
of a family of regular terms at the minimal configurations of the torus is invariant under the
isometries of the lattice.  `RegularFamily.IsRegular` does not contain it (ledger #85); Core
`lem:cell-energy` needs it, through the coefficients of `prop:polarisation`(ii), (iv).

## Main definitions

* `DensityConstants.IsCovariantFamily`: the total of a family at the minimal configurations of the
  torus is invariant, near `0`, under the isometries of `T^{(j+1)}`.

## Main statements

* `Density.IsStepFamilies.isCovariantFamily`: the first family of a step has the covariance if the
  step functional has it (Core `eq:step-torus-identity`).

## References

* Core `def:regular-terms`(iv), `eq:step-torus-identity`, `lem:cell-energy`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The covariance of the sum of a family under the isometries of the torus** (Core
`def:regular-terms`(iv)): the total `B ↦ ∑_z 𝐄(𝕋, U_{j+1}(e^{iB}), z)` of a family of the scale
`j + 1` at the minimal configurations of the torus sequence (`familyTotal`) is invariant, for `B`
near `0`, under the isometries of the lattice `T^{(j+1)}` (`LatticeSymm`), which act on the unit
fields by `LatticeSymm.fieldEquiv`. -/
def DensityConstants.IsCovariantFamily {C : CubeSystem} (c : DensityConstants C G) {j : ℕ}
    (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) : Prop :=
  ∀ h : LatticeSymm (C.cellNum (j + 1)),
    c.familyTotal hj E ∘ h.fieldEquiv (GaugeGroup.LieSpace c.hG) =ᶠ[𝓝 0] c.familyTotal hj E

/-- **The first family of a step is covariant if the step functional is** (Core
`eq:step-torus-identity`): the total of the family is the step functional up to a constant. -/
theorem Density.IsStepFamilies.isCovariantFamily {C : CubeSystem} {c : DensityConstants C G}
    {n : ℕ} {ϱ : Density C G n} {D₀ : DensityCouplings N C} {hk : n < C.k}
    {E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    (h : ϱ.IsStepFamilies c D₀ hk E Ec)
    (hstep : ∀ g : LatticeSymm (C.cellNum (n + 1)),
      c.stepFunctional D₀.coupling D₀.β n hk ∘ g.fieldEquiv (GaugeGroup.LieSpace c.hG) =ᶠ[𝓝 0]
        c.stepFunctional D₀.coupling D₀.β n hk) :
    c.IsCovariantFamily hk E := fun g ↦ by
  obtain ⟨a, ha⟩ := h.exists_familyTotal_first_eq
  have hcont : Tendsto (g.fieldEquiv (GaugeGroup.LieSpace c.hG)) (𝓝 0) (𝓝 0) := by
    simpa using (g.fieldEquiv (GaugeGroup.LieSpace c.hG)).continuous.tendsto 0
  filter_upwards [ha, hcont.eventually ha, hstep g] with B h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

end WilsonLoop

end CoreLean

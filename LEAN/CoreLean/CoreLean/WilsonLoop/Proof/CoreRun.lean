module

public import CoreLean.OldTermsAdd
public import CoreLean.WilsonLoop.Core.TrivialTerm
public import CoreLean.WilsonLoop.Proof.CoreRunBridges
public import CoreLean.WilsonLoop.Proof.CoreRunMass

/-!
# The densities of a tube history on a single torus

## Main definitions

* `ParameterConstants.TubeSetting.HistoryRun` records a run of the Core and two sequences of
  coefficients. `HistoryRun.IsWL` relates them to a history of the tube.
* `HistoryRun.labelValue` and `HistoryRun.topWord` read the part with label `ℓ₀` and the
  conditional word for a supplied numerator.

## Main statements

* `HistoryRun.IsWL.isCoefficient` reads both reference coefficients from the constructed
  densities. `IsWL.isRefCoeff` gives the fine-lattice version under the block-size bound.
* `HistoryRun.isPositive` and `totalMass_ne_top` hold for every run. On a flow,
  `IsWL.totalMass_of_isFlow` uses Core `lem:r-integrals` for conservation of mass.

## Implementation notes

The entries `β j` and `βc j` belong to step `j + 1`, as in [WL] `eq:history-factor` and
`TubeSetting.historyCoeff`. A run need not follow the flow. The identification of these numbers
with infinite-volume limits and the choice of constants uniform in the torus are separate
questions. All densities are read using the specifications of `StepFrame.Run`.

## References

[WL] `def:construction`, `thm:densities`, `lem:infinite-volume`(i), `eq:flat-value-ratio`.
Core `thm:inductive`, `thm:step-density`, `thm:r-operation`, `def:reference-coefficient`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

variable {C : CubeSystem} (Φ : StepFrame C G)

/-- The constant of Core `eq:reference-coefficient` for a family of bound one, in the
normalised trace convention. It is common to the two families of this frame. -/
def refCoeff : ℝ :=
  N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 *
    Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ 1 C.M)

/-- The error prefactor is linear in the bound of the family (Core `eq:reference-coefficient`). -/
theorem refCoeff_mul (E : ℝ) :
    Φ.refCoeff * E = N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 *
      Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ E C.M) := by
  obtain ⟨a, ha⟩ := RetainedUnit.refBound_linear Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct
    Φ.ref.Cs Φ.c.ᾱ₀ Φ.c.ᾱ₁ C.M 1
  simp only [mul_one] at ha
  rw [refCoeff, ha 1, ha E, one_mul, mul_assoc, mul_comm a]

variable {Φ}

/-- Convert a frame coefficient to fine-lattice units (Core `def:reference-coefficient`).
Its witness supplies the old family. Only this conversion uses the inequality of
`def:block-size` which selects the rate `1/(4M)`. -/
theorem IsCoefficient.isRefCoeff
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    {j : ℕ} {hj : j + 1 ≤ C.k} {E₀ β : ℝ} (h : Φ.IsCoefficient E E₀ β (j + 1) hj)
    (𝒲 : StepWorld Φ) (hE : 0 < E₀) (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆) :
    Φ.c.IsRefCoeff Φ.refCoeff ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β := by
  exact (DensityConstants.isRefCoeff_iff_isCoefficient 𝒲 hE hδ h.choose h.choose_spec.1
    (Φ.refCoeff_mul E₀) β).2 h

end StepFrame

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- Data for [WL] `def:construction` along the history `x` up to the order of `S`.
The relation to the parameters and coefficients of `x` is `HistoryRun.IsWL`. -/
structure HistoryRun (S : PC.TubeSetting) (x : ℕ → ℝ) where
  /-- Frame of the Core on the torus of the tube. -/
  Φ : StepFrame S.cubeSystem G
  /-- Parameters of the operations by order. -/
  op : ℕ → ROperationParams
  hL : 28 ≤ S.cubeSystem.L
  /-- Smallness parameter of the boxes. -/
  s₀ : ℝ
  /-- Constants of the steps. -/
  K : StepConsts G
  /-- Both the fresh and the resulting densities, with the step and operation identities. -/
  run : Φ.Run op hL s₀ K S.k le_rfl
  /-- First coefficient of step `j + 1` at index `j`. -/
  β : ℕ → ℝ
  /-- Second coefficient of step `j + 1` at index `j`. -/
  βc : ℕ → ℝ

namespace HistoryRun

variable {S : PC.TubeSetting} {x : ℕ → ℝ} (R : S.HistoryRun (G := G) x)

/-- The density `ϱʰ_n` after the operation ([WL] `thm:densities`). -/
def density (n : ℕ) (hn : n ≤ S.k) : IndexedDensity S.cubeSystem G n hn :=
  R.run.after n hn

/-- The initial density is the bare density at the frame couplings ([WL] `thm:densities`). -/
@[simp] theorem density_zero (h : 0 ≤ S.k) :
    (R.density 0 h).density = Density.initial R.Φ.s.g :=
  R.run.zero

/-- The properties of a density of the construction (Core `thm:inductive`(ii)). -/
theorem isConstructed (n : ℕ) (hn : n ≤ S.k) :
    R.Φ.IsConstructed (StepFrame.operationWidth R.op n) (R.density n hn) :=
  R.run.after_isConstructed n hn

/-- Positivity term by term ([WL] `thm:densities`(i)). -/
theorem isPositive (n : ℕ) (hn : n ≤ S.k) :
    (R.density n hn).density.toDensityExpansion.IsPositive :=
  (R.isConstructed n hn).isPositive

/-- The total mass at every order is finite ([WL] `thm:densities`(i)). -/
theorem totalMass_ne_top (n : ℕ) (hn : n ≤ S.k) : (R.density n hn).density.totalMass ≠ ∞ :=
  (R.isConstructed n hn).totalMass_ne_top

/-- The denominator with label `ℓ₀` at a block field ([WL] `eq:flat-value-ratio`).
As for `Density.labelValue`, identifying its value requires `Density.HasLabelValue`. -/
def labelValue (n : ℕ) (hn : n ≤ S.k) (V : GField G (S.cubeSystem.cellNum n)) : ℂ :=
  (R.density n hn).density.labelValue (Label.top S.cubeSystem n hn) V

/-- The denominator at the trivial field starts at one ([WL] `eq:flat-value-ratio`). -/
@[simp] theorem labelValue_zero (h : 0 ≤ S.k) : R.labelValue 0 h 1 = 1 := by
  rw [labelValue, density_zero]
  exact (Density.hasLabelValue_initial _ _).labelValue_eq

/-- The conditional word for a given numerator density at the trivial field and the top label
([WL] `eq:flat-value-ratio`). Constructing the numerator for an observable is separate. -/
def topWord (n : ℕ) (hn : n ≤ S.k) (num : Density S.cubeSystem G n) : ℂ :=
  num.labelValue (Label.top S.cubeSystem n hn) 1 / R.labelValue n hn 1

/-- At order zero the conditional word reads the numerator itself at the trivial field. -/
@[simp] theorem topWord_zero (h : 0 ≤ S.k) (num : Density S.cubeSystem G 0) :
    R.topWord 0 h num = num.labelValue (Label.top S.cubeSystem 0 h) 1 := by
  rw [topWord, labelValue_zero, div_one]

/-- A run uses the numbers, coefficients and operations of [WL] `thm:densities` on this history.
The two coefficients are identified separately. The reference coefficient property then
follows from the construction (`IsWL.isCoefficient`). -/
structure IsWL (K : DensityConstructionConstants) : Prop where
  isFor : R.Φ.IsFor ((S.parameterSystem x).stepNumbers S.ref) K.κ K.terms.κ₀ K.terms.Ec₀ K.cθ K.ch
  /-- Half the side, in units of the last scale ([WL] `lem:infinite-volume`(i)). -/
  refLength_eq : R.Φ.ℓr = ellT L S.mT / 2
  β_eq : ∀ j (hj : j < S.k), (R.run.fresh j hj).density.couplings.β (j + 1) = R.β j
  βc_eq : ∀ j (hj : j < S.k), (R.run.fresh j hj).density.couplings.βc (j + 1) = R.βc j
  /-- The exponent coefficient of [WL] `eq:history-factor`. -/
  coeff_eq : ∀ j (hj : j < S.k),
    R.Φ.stepFactor (R.run.fresh j hj) = x j - x (j + 1) - (R.β j + R.βc j)
  /-- Core `thm:r-operation` with one positive component constant for all steps. -/
  hasOperation : ∃ cstar : ℝ, 0 < cstar ∧ ∀ j (hj : j < S.k),
    R.Φ.HasOperation R.hL R.s₀ (R.op (j + 1)) cstar (2 * PC.p₁ - 14 * PC.r)
      (R.run.fresh j hj) (R.density (j + 1) hj)

namespace IsWL

variable {R} {K : DensityConstructionConstants} (h : R.IsWL K)
include h

/-- The frame numbers are admissible with any common upper bound of the reference couplings
([WL] `prop:construction-admissible`). -/
theorem isAdmissible (hx : S.tube.IsHistory S.K S.k x) {γ : ℝ} (hγ : 0 < γ)
    (hle : ∀ j ≤ S.k, S.ref j ≤ γ) :
    R.Φ.s.IsAdmissible { PC.admissibleConstants.thresholdData with γ := γ, γ_pos := hγ }
      S.cubeSystem := by
  rw [h.isFor.s_eq]
  exact isAdmissible_stepNumbers_of_le hx hγ hle

/-- The couplings of every density are those of the history on the scales of the frame
([WL] `def:construction`). -/
theorem coupling_eq (n : ℕ) (hn : n ≤ S.k) (j : ℕ) (hj : j ≤ S.k) :
    (R.density n hn).density.couplings.coupling j = (S.parameterSystem x).coupling j := by
  rw [(R.isConstructed n hn).isStepDensity.coupling_eq j hj, h.isFor.s_eq,
    ParameterSystem.stepNumbers_g]

/-- The two coefficients belong to the new families even after the operation
([WL] `lem:infinite-volume`(i), Core `thm:r-operation`(ii)). -/
theorem isCoefficient {j : ℕ} (hj : j < S.k) :
    R.Φ.IsCoefficient (R.density (j + 1) hj).density.couplings.E R.Φ.c.E₀ (R.β j) (j + 1) hj ∧
    R.Φ.IsCoefficient (R.density (j + 1) hj).density.couplings.Ec (R.Φ.c.Ec (j + 1))
      (R.βc j) (j + 1) hj := by
  have hs := (R.run.fresh_isConstructed j hj).isStepDensity
  rw [density, (R.run.isOperationOf j hj).couplings_eq, ← h.β_eq j hj, ← h.βc_eq j hj]
  exact ⟨hs.coefficient _ le_rfl (Nat.le_add_left 1 j),
    hs.coefficientC _ le_rfl (Nat.le_add_left 1 j)⟩

/-- The frame reference length in units of the fine lattice ([WL] `lem:infinite-volume`(i)). -/
theorem refLength_mul : (L : ℝ) ^ S.k * R.Φ.ℓr = S.cubeSystem.size / 2 := by
  rw [h.refLength_eq, S.cast_size, mul_div_assoc]

/-- The lower bound of Core `thm:step-density` in fine-lattice units on an admitting torus. -/
theorem le_refLength_mul (ha : S.Admits) :
    32 * (S.cubeSystem.M : ℝ) * (L : ℝ) ^ S.k ≤ (L : ℝ) ^ S.k * R.Φ.ℓr :=
  ha.thirtyTwo_mul_le_half_size.trans_eq h.refLength_mul.symm

/-- Both reference coefficients in fine-lattice units ([WL] `lem:infinite-volume`(i)).
Use the world on the step sequence supplied by Core `exists_stepWorld_tori`.
The rate comparison of `def:block-size` is explicit since the world does not supply it. -/
theorem isRefCoeff {j : ℕ} (hj : j < S.k)
    (hD : R.Φ.SeqAgree (R.Φ.atStep hj).D₀) (𝒲 : StepWorld (R.Φ.atStep hj))
    (hδ : (S.cubeSystem.M : ℝ)⁻¹ ≤ R.Φ.ref.δ₆) :
    R.Φ.c.IsRefCoeff R.Φ.refCoeff (S.cubeSystem.size / 2) hj
        ((R.density (j + 1) hj).density.couplings.E (j + 1) hj) R.Φ.c.E₀ (R.β j) ∧
    R.Φ.c.IsRefCoeff R.Φ.refCoeff (S.cubeSystem.size / 2) hj
        ((R.density (j + 1) hj).density.couplings.Ec (j + 1) hj) (R.Φ.c.Ec (j + 1)) (R.βc j) := by
  rw [← h.refLength_mul]
  obtain ⟨hb, hc⟩ := h.isCoefficient hj
  exact ⟨(hb.withSeq hD).isRefCoeff 𝒲 𝒲.E₀_pos hδ,
    (hc.withSeq hD).isRefCoeff 𝒲 (𝒲.Ec_pos _ hj (Nat.le_add_left 1 j)) hδ⟩

/-- The mass on a flow is the bare mass under Core `lem:r-integrals`
([WL] `thm:densities`(i), `sec:two-integrals`). -/
theorem totalMass_of_isFlow [ConnectedSpace G.carrier] {n : ℕ} (hn : n ≤ S.k)
    (hr : R.run.HasRIntegralsSteps n hn)
    (hf : ∀ j < n, x (j + 1) = x j - (R.β j + R.βc j)) :
    (R.density n hn).density.totalMass =
      (Density.initial (C := S.cubeSystem) (G := G) (S.parameterSystem x).coupling).totalMass := by
  rw [density, R.run.totalMass_eq_initial hn hr, h.isFor.s_eq,
    funext (ParameterSystem.stepNumbers_g _ _)]
  intro j hj
  rw [h.coeff_eq, hf j hj]
  ring

end IsWL

end HistoryRun

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop

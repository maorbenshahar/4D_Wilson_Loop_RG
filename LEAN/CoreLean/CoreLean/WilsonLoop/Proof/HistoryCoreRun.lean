module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Proof.HistoryRunExtension
public import CoreLean.WilsonLoop.Proof.HistoryRunMajorants
public import CoreLean.WilsonLoop.Proof.MatchedRun
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# Densities of a history on a run of the Core

## Main definitions

* `CoreRunNumbers` collects the numbers fixed before the choice of `γ`.
* `TubeSetting.IsHistoryCoreRun` specifies a witness for one history in [WL] `thm:densities`.
  `WLConstruction.IsCoreRun` supplies the two coefficient functions of [WL] `def:construction`.
* `TubeSetting.HasJointLaws` compares the measures of this witness and the concrete history.

## Main statements

* `IsHistoryCoreRun.isDensity` and `IsHistoryCoreRun.hasHistory` give Core `def:density`
  with the frame's constants and histories for the tests of the run data.
* `HistoryRun.IsWL.sameJointLaw_zero` starts the comparison at the bare density.
* `isHistoryCoreRun_ofRun` packages a completed run with the prescribed coefficients.

## Implementation notes

The terms of Core `thm:inductive` belong to the selected run. The concrete history keeps
separate summands of Core `eq:r-exponentiation`. We compare their sums at each label and
set of marks. Agreement at positive orders is a condition on the choice of run.
The rotation and boundary radii in Core `def:density`(v) depend on the history's couplings,
so only the common numbers are identified with the run data.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- Numbers fixed before `γ` for the pair spaces, lumped terms and component estimates
(Core `thm:inductive`, `eq:theorem-two`, `def:left-behind`, `prop:summed-factors`).
The box smallness in `ν` is replaced by that of the run data. -/
structure CoreRunNumbers (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) where
  /-- Constants for derived configurations in the spaces of pairs. -/
  P₀ : DerivedConstants G.lieInput_of_compactSpace L
  good : P₀.Good
  /-- Exponent for regular pairs. -/
  βd : ℝ
  βd_le : βd ≤ P₀.βb
  /-- The number `B_r` of the pair spaces. -/
  Br : ℝ
  /-- Numbers for the lumped terms of the operation. -/
  ν : LumpedNumbers
  /-- Bound used for the regular sums in the component estimates. -/
  E₁ : ℝ
  /-- Exponent used for these regular sums. -/
  β' : ℝ
  /-- Constant of the gain of a treated component. -/
  cstar : ℝ
  cstar_pos : 0 < cstar
  /-- Constant of the cost of a step. -/
  CS : ℝ
  one_le_CS : 1 ≤ CS

/-- Constants for Core `thm:r-operation` with the cascade parameter of [WL] `app:constants`,
the cutoff and regularity constant read at order zero, and the box smallness of `𝔇`. -/
def RunData.rOperationConstants {C : CubeSystem} {L : ℕ} (𝔇 : RunData C G)
    (F : CoreRunNumbers G L) : ROperationConstants where
  β := wlCascadeBeta
  M₀ := (𝔇.c.op 0).M₀
  aStar := (𝔇.c.op 0).aStar
  s₀ := { F.ν with smallness := 𝔇.c.boxSmallness }
  cstar := F.cstar
  cstar_pos := F.cstar_pos

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- Agreement on the data for Core `def:history`, the constants of `thm:minimiser` and
the factor in the second threshold of `def:step-regions`(vi). The coupling-dependent radii
of Core `thm:step-density` remain those of the frame. -/
structure HistoryRun.HasNumbersOf (R : S.HistoryRun G) (𝔇 : RunData S.cubeSystem G) : Prop where
  historyNumbers_eq : R.Φ.c.historyNumbers = 𝔇.c.historyNumbers
  minimiser_eq : (⟨R.Φ.c.r, R.Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.cubeSystem.L) =
    ⟨𝔇.c.r, 𝔇.c.minimiser⟩
  ofReal_K₁_mul_Km : ENNReal.ofReal R.Φ.K₁ * 𝔇.Km = 1

variable (S) in
/-- The joint laws of the block field and background agree at every order, summed by
label and retained marks (Core `thm:r-operation`(i), `eq:r-exponentiation`). This condition
leaves the recorded outer fluctuations out of the comparison. -/
def HasJointLaws (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (R : S.HistoryRun G) : Prop :=
  ∀ n (hn : n ≤ S.k), (S.markedHistory 𝔇 β x n hn).SameJointLaw (fun _ _ ↦ 1)
    (R.density n hn).toMarkedDensity fun _ _ ↦ 1

/-- Forget the recorded fluctuations in a matching of the runs of [WL] `thm:densities`. -/
theorem IsMatchedRun.hasJointLaws {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.IsMatchedRun 𝔇 β x R) :
    S.HasJointLaws 𝔇 β x R :=
  fun n hn ↦ (h n hn).sameJointLaw

namespace HistoryRun.IsWL

variable {R : S.HistoryRun G} {x : ℕ → ℝ} {K : DensityConstructionConstants}
  {O : ROperationConstants}

/-- Both runs start with the bare density of [WL] `thm:densities`. -/
theorem sameJointLaw_zero (h : R.IsWL x K O) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) :
    (S.markedHistory 𝔇 β x 0 (Nat.zero_le _)).SameJointLaw (fun _ _ ↦ 1)
      (R.density 0 (Nat.zero_le _)).toMarkedDensity fun _ _ ↦ 1 :=
  (h.sameRecordedLaw_zero 𝔇 β).sameJointLaw

/-- At horizon zero the initial law supplies the full comparison in [WL] `thm:densities`. -/
theorem hasJointLaws_of_k_eq_zero (h : R.IsWL x K O) (hk : S.k = 0)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) :
    S.HasJointLaws 𝔇 β x R := by
  intro n hn
  obtain rfl := Nat.eq_zero_of_le_zero (hn.trans_eq hk)
  exact h.sameJointLaw_zero 𝔇 β

end HistoryRun.IsWL

variable (S) in
/-- A run carrying the densities of one history in [WL] `thm:densities` (Core
`thm:inductive`). The shared numbers, the estimates for the components and the reference
coefficients are required here, as in [WL] `prop:construction-admissible`,
`prop:large-field-weight` and `lem:infinite-volume`(i). The joint laws impose a further
comparison with the concrete measures. -/
structure IsHistoryCoreRun (𝔇 : RunData S.cubeSystem G) (K : DensityConstructionConstants)
    (F : CoreRunNumbers G L) (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (R : S.HistoryRun G) :
    Prop where
  /-- The frame, operations and fresh coefficients belong to the history. -/
  isWL : R.IsWL x K (𝔇.rOperationConstants F)
  /-- Assume shared tests, minimiser and threshold (Core `def:history`, `def:step-regions`,
  `thm:minimiser`). -/
  hasNumbersOf : R.HasNumbersOf 𝔇
  /-- Assume the frame has the construction constants of Core `thm:inductive`. -/
  isConstructionConstants : R.Φ.c.IsConstructionConstants K S.ref
  /-- Assume the relic counts of Core `def:other-terms`(iii) (used in `def:density`) for the
  reference couplings. -/
  relicNumber_eq : ∀ r, R.Φ.Sp.relicNumber r = relicCount S.cubeSystem S.ref r.1
  /-- Assume the layer parameter is `3/80` as in [WL] `app:constants`. -/
  cascade_eq : R.Φ.Pd.β = wlCascadeBeta
  /-- Assume the numbers of Core `def:pair-space` with the same `M_c` as the tests. -/
  hasNumbers : R.Φ.Pd.HasNumbers F.P₀ F.βd F.Br 𝔇.c.eMc
  /-- Conditions for summing component factors (Core `prop:summed-factors`). -/
  exists_isSummedSystem : ∃ heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k,
    R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ F.E₁ F.β' (PC.wlCreditData F.cstar F.CS)
  /-- The first coefficient is prescribed by the history ([WL] `eq:beta-definition`). -/
  β_eq : ∀ j < S.k, R.β j = β₁ j x
  /-- The collected coefficient is prescribed by the history ([WL] `eq:beta-definition`). -/
  βc_eq : ∀ j < S.k, R.βc j = βc j x
  /-- Reference length equal to half the side in fine lattice units. -/
  hasReferenceCoefficients : ∀ n (hn : n ≤ S.k),
    (R.density n hn).density.couplings.HasReferenceCoefficients R.Φ.c K.refCoeff
      (S.cubeSystem.size / 2) n
  /-- Assume equal joint laws at every order (Core `thm:step-density`, `thm:r-operation`(i),
  `eq:r-exponentiation`). This is not proved in Lean at any positive order. On paper it is argued
  at orders 1–3, and at orders ≥ 4 if the run satisfies the step and operation identities for
  functions of the retained state (the proof of Core `thm:r-operation`(iii), (iv)) and the
  operation drops no raw term. -/
  hasJointLaws : S.HasJointLaws 𝔇 (β₁ + βc) x R

namespace IsHistoryCoreRun

variable {𝔇 : RunData S.cubeSystem G} {K : DensityConstructionConstants}
  {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G}

/-- The pair spaces and relic counts of Core `def:density` with the frame's derived
pairs and relic families. -/
theorem spaces_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) :
    R.Φ.Sp = DensitySpaces.core R.Φ.Pd S.ref R.Φ.Sp.derivedOver R.Φ.Sp.relicFamilies := by
  have hp := h.isWL.isFor.pairs_eq
  have hl := h.isWL.isFor.layerPairs_eq
  have hr := h.relicNumber_eq
  generalize R.Φ.Sp = T at hp hl hr ⊢
  cases T
  simp only [DensitySpaces.core, DensitySpaces.mk.injEq, true_and]
  exact ⟨by funext j Y a b; exact hp .., by funext j Ω Y a b; exact hl .., funext hr⟩

/-- At every order the selected density satisfies Core `def:density` with its own
couplings and the constants of its frame ([WL] `thm:densities`(ii)). -/
theorem isDensity (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (n : ℕ) (hn : n ≤ S.k) :
    (R.density n hn).density.IsDensity R.Φ.c
      (DensitySpaces.core R.Φ.Pd S.ref R.Φ.Sp.derivedOver R.Φ.Sp.relicFamilies) :=
  h.spaces_eq ▸ (R.isConstructed n hn).isStepDensity.isDensity

/-- The step exponent of [WL] `eq:history-factor` uses the sum of the prescribed coefficients. -/
theorem coeff_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {j : ℕ} (hj : j < S.k) :
    R.coeff x j = historyCoeff (β₁ + βc) x j := by
  simp only [HistoryRun.coeff, historyCoeff, Pi.add_apply, h.β_eq j hj, h.βc_eq j hj]

/-- The operation parameters agree at every order (Core `def:history`(iii)). -/
theorem op_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) : R.op = 𝔇.c.op :=
  h.isWL.op_eq.symm.trans (congrArg HistoryNumbers.op h.hasNumbersOf.historyNumbers_eq)

/-- Each field in the history set of a term has a history for the numbers of the run data
(Core `def:density`(iv)). -/
theorem hasHistory (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {n : ℕ} (hn : n ≤ S.k)
    (i : (R.density n hn).density.Index) :
    ∀ y ∈ ((R.density n hn).density.term i).history,
      ((R.density n hn).density.term i).formation.HasHistory 𝔇.c.historyNumbers
        (((R.density n hn).density.term i).data y) := by
  rw [← h.hasNumbersOf.historyNumbers_eq]
  exact ((h.isDensity n hn).term i).hasHistories

/-- The operation preserves both coefficients of the fresh density at the new scale
(Core `thm:r-operation`(ii), [WL] `eq:beta-split`). -/
theorem density_β_succ (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) {j : ℕ} (hj : j < S.k) :
    (R.density (j + 1) hj).density.couplings.β (j + 1) = β₁ j x ∧
      (R.density (j + 1) hj).density.couplings.βc (j + 1) = βc j x := by
  rw [HistoryRun.density, (R.run.isOperationOf j hj).couplings_eq, h.isWL.β_eq j hj,
    h.isWL.βc_eq j hj]
  exact ⟨h.β_eq j hj, h.βc_eq j hj⟩

end IsHistoryCoreRun

/-- Package a completed run with the history's coefficients ([WL] `def:construction`,
`thm:densities`). The frame conditions, estimates, reference coefficients and comparison
of laws are assumed here. The two coefficient identifications hold by construction. -/
theorem isHistoryCoreRun_ofRun
    {Φ : StepFrame S.cubeSystem G} {op : ℕ → ROperationParams}
    {hL : 28 ≤ S.cubeSystem.L} {s₀ : LumpedNumbers} {K' : StepConsts G}
    {R : Φ.Run op hL s₀ K' S.k le_rfl} {𝔇 : RunData S.cubeSystem G}
    {K : DensityConstructionConstants} {F : CoreRunNumbers G L}
    {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    (hW : (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x).IsWL x K (𝔇.rOperationConstants F))
    (hn : (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x).HasNumbersOf 𝔇)
    (hc : Φ.c.IsConstructionConstants K S.ref)
    (hr : ∀ r, Φ.Sp.relicNumber r = relicCount S.cubeSystem S.ref r.1)
    (hβ : Φ.Pd.β = wlCascadeBeta) (hp : Φ.Pd.HasNumbers F.P₀ F.βd F.Br 𝔇.c.eMc)
    (hs : ∃ heM₁ : Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k,
      Φ.IsSummedSystem op hL s₀ K' heM₁ F.E₁ F.β' (PC.wlCreditData F.cstar F.CS))
    (href : ∀ n (hn : n ≤ S.k), (R.after n hn).density.couplings.HasReferenceCoefficients Φ.c
      K.refCoeff (S.cubeSystem.size / 2) n)
    (hm : S.HasJointLaws 𝔇 (β₁ + βc) x (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x)) :
    S.IsHistoryCoreRun 𝔇 K F β₁ βc x (HistoryRun.ofRun R (fun j ↦ β₁ j x) fun j ↦ βc j x) :=
  { isWL := hW
    hasNumbersOf := hn
    isConstructionConstants := hc
    relicNumber_eq := hr
    cascade_eq := hβ
    hasNumbers := hp
    exists_isSummedSystem := hs
    β_eq := fun _ _ ↦ rfl
    βc_eq := fun _ _ ↦ rfl
    hasReferenceCoefficients := href
    hasJointLaws := hm }

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

open ConstructionConstants

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- The run of [WL] `thm:densities` at a given history, with the run data and both
coefficient functions of [WL] `def:construction`, `eq:beta-definition`. -/
def IsCoreRun (w : P.WLConstruction T) (K : DensityConstructionConstants) (F : CoreRunNumbers G L)
    (S : w.PC.TubeSetting) (x : ℕ → ℝ) (R : S.HistoryRun G) : Prop :=
  S.IsHistoryCoreRun (w.runFamily.runData S) K F
    (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x R

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop

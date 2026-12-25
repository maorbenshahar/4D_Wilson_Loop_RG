module

public import CoreLean.WilsonLoop.Core.FirstStepRegular
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.LabelBackground
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.OldTestsNewData
public import CoreLean.WilsonLoop.Core.StepSupport

/-!
# Data with a history are regular in the layers: the induction — `prop:history-regular`(i)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:history-regular`) proves that data with
a history (`def:history`) of a label of an order `m ≥ 1`, at which `χ_m(Ω_m)` does not vanish, are
regular in every layer `j` with the constant `δ̄_j`.  The proof is an induction on the steps and the
operations of the formation of the label.  This file sets up that induction for the part (i) and
proves its cases of the steps.

The part (i) does not use the bounds of the backgrounds (the part (ii), `eq:history-induction`):
the plaquettes of the data of the new layer of a step are bounded by the plaquette tests of the step
("The first step", "A step from an order `n ≥ 1`"), the layers below by the hypothesis of the
induction, and the plaquettes of the data of an operation by the hypothesis of the induction, the
test `χ_n` of the new label and `prop:box-background`(i) ("An operation of an order `n`: the
data").  So `lem:step-plaquettes` and `lem:join-plaquettes`, which bound the plaquettes of the
backgrounds along the steps and the operations, enter (ii) only.

## Main definitions

* `CoreLean.WilsonLoop.Label.Formation.HistoryRegularAt H δ f`: the part (i) at a formed label:
  the data with a history at which `χ_m(Ω_m)` does not vanish are regular in the layers on `W⁺`
  with the constants `δ j` (`IsLayerRegularData`).
* `CoreLean.WilsonLoop.HistoryTests.NewLayerBound H n δ`: the numbers with which the plaquette
  tests of a step from the order `n` bound the plaquettes of the data of the layer `n + 1` by
  `δ (n + 1)`.

## Main statements

* `HistoryNumbers.historyRegular_iff_forall_historyRegularAt`: `prop:history-regular`(i)
  (`HistoryNumbers.HistoryRegular`) holds iff it holds at every formed label of an order `m ≥ 1`.
* `HistoryNumbers.historyRegular_of_forall_step_of_forall_operation`: **the induction**: the part
  (i) holds if every step and every operation of an order `n ≥ 1` keep it, and the first step
  gives it.
* `Label.Formation.historyRegularAt_step_of_isLayerRegularData`: a step gives (i) if the data of
  the old label with `V_n` are regular in the layers on the new `W⁺`, and the tests of the step
  bound the new layer (`NewLayerBound`).
* `Label.Formation.HistoryRegularAt.step`: **a step from an order `n ≥ 1` keeps (i)**.
* `Label.Formation.historyRegularAt_step_zero`: **the first step gives (i)**, by
  `lem:old-tests`(i) at `n = 0`.
* `HistoryNumbers.historyRegular_of_forall_operation`: (i) holds at numbers which bound the first
  layer and the new layers of the steps, if every operation of an order `n ≥ 1` keeps it.

## Implementation notes

* **The new layer of a step.**  The Core bounds the plaquettes of the data of the layer `n + 1` by
  the test `χ_{n+1}(Ω_{n+1})` of the new label ("The top layer": "the average of the order `n` of
  `U_{n,□}(V_n)` is the field `V_n` of `T^{(n)}` which the data determines, on a bond with no end
  in `Ω_n` the average of the data of the layer `n - 1`").  The test of a label reads the field
  `V_m` itself, also on the bonds with no end in `Ω_m` (ledger #130), where the data of the layer
  read the average of the layer below.  The plaquette tests of the step, a factor of the history
  (`def:history`(ii)(c)), read the average `M(V_n)`, which the data of the layer `n + 1` are on
  every bond of a plaquette of that layer (`Data.dataPlaqField_afterStep_succ`).  So the new layer
  is bounded here by the tests of the step, as in the proof of `lem:old-tests`(ii), "The data",
  with the same bound `2 (1 + κ_s) ε_{n+1}`.
* **The orders.**  `Label.Formation` admits operations at every order, also `0`.  The data of a
  label of the order `0` are not asked to be regular (`m ≥ 1`), and the first step reads the
  datum `V₀` through the tests of the step only, whatever the formation of the old label.

## References

* Core, `prop:history-regular` and its proof, `def:history`, `def:regular-data`,
  `lem:old-tests`(i), (ii), `lem:cascade-factor`.
-/

@[expose] public section

open Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The regularity in the layers reads the data of the layers -/

/-- **Data which agree on the bonds of all the layers are regular in the layers together** (Core,
`def:regular-data`), if `2L ≤ RM`: the counterpart of `Data.EqOnLayers.isRegularData_iff_of_univ`
(`Data.EqOnLayers.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks`). -/
theorem Data.EqOnLayers.isLayerRegularData_iff_of_univ {r : ℝ} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {V V' : Data G S} (h : V.EqOnLayers D univ V')
    (hRM : 2 * S.L ≤ R * S.L ^ e) {δ : ℕ → ℝ} :
    IsLayerRegularData hr D W V δ ↔ IsLayerRegularData hr D W V' δ :=
  isLayerRegularData_congr_on fun _ hj _ hp _ ↦
    h.eqOnBondsIn_dataPlaqField_of_containsPlaquetteBlocks hRM
      (DomainSeq.hasCollar_univ.containsPlaquetteBlocks hRM) hj hp (subset_univ _)

variable {C : CubeSystem}

/-- **A step from an order `n ≥ 1` keeps the support `W⁺`**: it keeps `Ω₁`. -/
theorem Label.supportPlus_step_of_one_le {n : ℕ} (ℓ : Label C n) (hn : 1 ≤ n) {hk : n < C.k}
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).supportPlus = ℓ.supportPlus := by
  rw [supportPlus_of_one_le _ (by omega), supportPlus_of_one_le _ hn, step_Ω_of_ne _ _ (by omega)]

/-! ### The numbers of the new layer of a step -/

namespace HistoryTests

variable [NeZero N] (H : HistoryTests C G)

/-- **The numbers with which the plaquette tests of a step bound the new layer by `δ (n + 1)`**
(Core, the proof of `lem:old-tests`(i), (ii), and of `prop:history-regular`(i), "The top layer"):
the block size `M_c` lies between `M₁` and `M₂`, `R_{n+1} ≥ 7`, `κ_s > 0`, `0 < ε_{n+1} < ∞`, the
threshold `(1 + κ_s) ε_{n+1}` or the regularity constant `a^v_0` of the minimisers of the cubes is
at most the number `c₂` of `prop:regular-averages`(ii), and `2 (1 + κ_s) ε_{n+1} ≤ δ (n + 1)`. -/
structure NewLayerBound (n : ℕ) (δ : ℕ → ℝ) : Prop where
  /-- `M₁ ≤ M_c`. -/
  M₁_le : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc
  /-- `M_c ≤ M₂`. -/
  eMc_le_eM₂ : H.cubeTest.eMc ≤ C.eM₂
  /-- `R_{n+1} ≥ 7`. -/
  seven_le_R : 7 ≤ C.R (n + 1)
  /-- `κ_s > 0`. -/
  κs_pos : 0 < H.κs
  /-- `ε_{n+1} > 0`. -/
  ε_ne_zero : H.ε (n + 1) ≠ 0
  /-- `ε_{n+1} < ∞`. -/
  ε_ne_top : H.ε (n + 1) ≠ ⊤
  /-- The threshold of the tests, or the regularity constant of the minimisers, is at most `c₂`. -/
  small : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ regAvgSmallConst G H.cubeTest.r C.L ∨
    0 ≤ H.cubeTest.a₀v ∧ H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L
  /-- `2 (1 + κ_s) ε_{n+1} ≤ δ (n + 1)`. -/
  le_δ : 2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) ≤ δ (n + 1)

variable {H}

/-- **The tests of a step bound the plaquettes of the data of the new layer by `δ (n + 1)`**
(`plaqDev_stepAverage_le_of_mem_layerPlaquettes`). -/
theorem NewLayerBound.plaqDev_le {n : ℕ} {δ : ℕ → ℝ} (h : H.NewLayerBound n δ) {hk : n < C.k}
    {ℓ : Label C n} {hLR : 27 < 8 * C.L * C.R (n + 1)} (Ω : ℓ.newRegions hk)
    {Vn : GField G (C.cellNum n)}
    (htest : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) Vn ≠ 0)
    {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4}
    (hp : p ∈ (ℓ.stepSeq hLR Ω).layerPlaquettes (n + 1) hk) :
    (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤ δ (n + 1) :=
  (H.plaqDev_stepAverage_le_of_mem_layerPlaquettes h.M₁_le h.eMc_le_eM₂ h.seven_le_R h.κs_pos
    h.ε_ne_zero h.ε_ne_top h.small Ω htest hp).trans h.le_δ

end HistoryTests

/-! ### The part (i) at a formed label -/

namespace Label.Formation

variable (H : HistoryNumbers C G) (δ : ℕ → ℝ)

/-- **`prop:history-regular`(i) at a formed label** (Core): every datum `V` of the label which has
a history (`Label.Formation.HasHistory`) and at which `χ_m(Ω_m)` (`HistoryTests.labelTest`) does
not vanish is regular in the layers on `W⁺` with the constants `δ j` (`IsLayerRegularData`): the
plaquettes of the data of the layer `j` with their corners in `W⁺` are at most `δ j`. -/
def HistoryRegularAt {m : ℕ} {ℓ : Label C m} (f : ℓ.Formation) : Prop :=
  ∀ V : Data G C.toScales, f.HasHistory H V → H.labelTest ℓ (V m) ≠ 0 →
    IsLayerRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V δ

variable {H δ}

/-- **A step gives `prop:history-regular`(i)** if the data of the old label with the field `V_n`
of the history (`def:history`(ii)) are regular in its layers on the support `W⁺` of the new label,
and the plaquette tests of the step bound the plaquettes of its new layer
(`HistoryTests.NewLayerBound`).  The data after the step are then regular in the layers of the new
label (`Label.isLayerRegularData_stepSeq_afterStep`), and they agree with `V` on the bonds of its
layers (`hasHistory_step_iff_afterStep`), which are the data which the regularity reads
(`Data.EqOnLayers.isLayerRegularData_iff_of_univ`). -/
theorem historyRegularAt_step_of_isLayerRegularData [NeZero N] {n : ℕ} {ℓ : Label C n}
    (f : ℓ.Formation) (hk : n < C.k) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
    (hold : ∀ (V : Data G C.toScales) (Vn : GField G (C.cellNum n)),
      f.HasHistory H (Function.update V n Vn) → H.labelTest ℓ Vn ≠ 0 →
        H.StepTestsPass ℓ σ Vn →
          IsLayerRegularData H.cubeTest.hr ℓ.toDomainSeq (ℓ.step σ hLR).supportPlus
            (Function.update V n Vn) δ)
    (hnew : H.NewLayerBound n δ) :
    (f.step hk σ hLR).HistoryRegularAt H δ := by
  intro V hV _
  obtain ⟨Vn, hagree, hhist, hχ, hσ⟩ := (hasHistory_step_iff_afterStep f hk σ hLR V).1 hV
  have hstep : IsLayerRegularData H.cubeTest.hr (ℓ.stepSeq hLR σ.region) (ℓ.step σ hLR).supportPlus
      (Data.afterStep H.cubeTest.hr n hk V Vn) δ :=
    Label.isLayerRegularData_stepSeq_afterStep σ.region (hold V Vn hhist hχ hσ)
      fun p hp _ ↦ hnew.plaqDev_le σ.region hσ.1 hp
  have heq :
      (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers (ℓ.step σ hLR).toDomainSeq univ V :=
    ⟨fun j hj b hb _ _ ↦ hagree j hj b hb⟩
  rw [← Label.toDomainSeq_step] at hstep
  exact (heq.isLayerRegularData_iff_of_univ C.two_mul_L_le_mul_pow_eM).1 hstep

/-- **A step from an order `n ≥ 1` keeps `prop:history-regular`(i)** (Core, the proof of the
proposition, "A step from an order `n ≥ 1`"): the data of the old label with `V_n` have a history
and `χ_n(Ω_n)` does not vanish at them (`def:history`(ii)(b)), so that they are regular in the
layers by the hypothesis of the induction, on `W⁺`, which the step keeps; the new layer is bounded
by the tests of the step. -/
theorem HistoryRegularAt.step [NeZero N] {n : ℕ} {ℓ : Label C n} {f : ℓ.Formation}
    (hf : f.HistoryRegularAt H δ) (hn : 1 ≤ n) (hk : n < C.k) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (hnew : H.NewLayerBound n δ) :
    (f.step hk σ hLR).HistoryRegularAt H δ := by
  refine historyRegularAt_step_of_isLayerRegularData f hk σ hLR (fun V Vn hhist hχ _ ↦ ?_) hnew
  rw [ℓ.supportPlus_step_of_one_le hn σ hLR]
  exact hf _ hhist (by rwa [Function.update_self])

/-- **The first step gives `prop:history-regular`(i)** (Core, the proof of the proposition, "The
first step"): by `lem:old-tests`(i) at `n = 0` (`OldTestsConstants.PlaquetteTestsHold`) the
plaquettes of the field `V₀` of the history in `Ω₁^∼`, formed with the cubes of `𝗋₁`, are at most
`ε₀ ≤ δ 0`, and `Ω₁^∼` contains the support `W⁺` of the new label if `R₁ ≥ 2`
(`Label.supportPlus_step_subset_stepSupport`); the new layer is bounded by the tests of the step.
The formation of the label of the order `0` does not enter. -/
theorem historyRegularAt_step_zero [NeZero N] {O : OldTestsConstants}
    (hO : O.PlaquetteTestsHold H.toHistoryTests) {ℓ : Label C 0} (f : ℓ.Formation)
    (hk : 0 < C.k) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (0 + 1))
    (hnum : H.OldTestsNumbers O 0) (hε : H.ε 0 ≤ ENNReal.ofReal (δ 0)) (hR : 2 ≤ C.R (0 + 1))
    (hnew : H.NewLayerBound 0 δ) :
    (f.step hk σ hLR).HistoryRegularAt H δ := by
  refine historyRegularAt_step_of_isLayerRegularData f hk σ hLR (fun V Vn _ _ hσ ↦ ?_) hnew
  have hσ' : H.StepTestsPass ℓ σ (Function.update V 0 Vn 0) := by rwa [Function.update_self]
  refine ((hO.isRegularData_zero_of_le hnum hσ' hε).isLayerRegularData fun j _ hj ↦ ?_).mono_set
    ((ℓ.supportPlus_step_subset_stepSupport hR σ).trans (ℓ.stepSupport_zero σ.region).subset)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact le_rfl
  · obtain ⟨x, hx⟩ := hj
    exact absurd hx (by simp [Label.toDomainSeq, ℓ.Ω_of_lt j hj0])

end Label.Formation

/-! ### The induction -/

namespace HistoryNumbers

variable {H : HistoryNumbers C G} {δ : ℕ → ℝ}

/-- **`prop:history-regular`(i) is the part (i) at every formed label of an order `m ≥ 1`**: the
layers above `m` have no plaquettes. -/
theorem historyRegular_iff_forall_historyRegularAt :
    H.HistoryRegular δ ↔
      ∀ ⦃m : ℕ⦄ (ℓ : Label C m) (f : ℓ.Formation), 1 ≤ m → f.HistoryRegularAt H δ := by
  refine ⟨fun h m ℓ f hm V hV hχ j hj p hp hpW ↦ ?_, fun h m ℓ f V hm hV hχ j hj _ ↦
    h ℓ f hm V hV hχ j hj⟩
  rcases le_or_gt j m with hjm | hjm
  · exact h ℓ f V hm hV hχ j hj hjm p hp hpW
  · obtain ⟨x, -, hx⟩ := (ℓ.toDomainSeq.mem_layerPlaquettes.1 hp).2.1
    exact absurd hx (by simp [Label.toDomainSeq, ℓ.Ω_of_lt j hjm])

/-- **The induction of `prop:history-regular`(i)** (Core, the proof of the proposition: "an
induction on the number of the steps and the operations of the formation"): the part (i) holds at
every formed label of an order `m ≥ 1` if the first step gives it, whatever the formation of the
label of the order `0`, and every step and every operation from a label of an order `n ≥ 1` keep
it. -/
theorem historyRegular_of_forall_step_of_forall_operation
    (hfirst : ∀ (ℓ : Label C 0) (f : ℓ.Formation) (hk : 0 < C.k) (σ : ℓ.StepChoice hk)
      (hLR : 27 < 8 * C.L * C.R (0 + 1)), (f.step hk σ hLR).HistoryRegularAt H δ)
    (hstep : ∀ ⦃n : ℕ⦄ (ℓ : Label C n) (f : ℓ.Formation), 1 ≤ n → f.HistoryRegularAt H δ →
      ∀ (hk : n < C.k) (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)),
        (f.step hk σ hLR).HistoryRegularAt H δ)
    (hop : ∀ ⦃n : ℕ⦄ (ℓ : Label C n) (f : ℓ.Formation), 1 ≤ n → f.HistoryRegularAt H δ →
      ∀ (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n), (f.operation ρ hLR).HistoryRegularAt H δ) :
    H.HistoryRegular δ := by
  refine historyRegular_iff_forall_historyRegularAt.2 fun m ℓ f ↦ ?_
  induction f with
  | zero => exact fun h ↦ absurd h (by norm_num)
  | @step n ℓ f hk σ hLR ih =>
    refine fun _ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hfirst ℓ f hk σ hLR
    · exact hstep ℓ f hn (ih hn) hk σ hLR
  | @operation n ℓ f ρ hLR ih => exact fun hn ↦ hop ℓ f hn (ih hn) ρ hLR

/-- **`prop:history-regular`(i) from its case of the operations** (Core, the proof of the
proposition): at numbers with which `lem:old-tests`(i) holds at the first step
(`OldTestsConstants.PlaquetteTestsHold`, `HistoryTests.OldTestsNumbers` at `n = 0`), `ε₀ ≤ δ 0`,
`R₁ ≥ 2`, and the tests of every step bound its new layer (`HistoryTests.NewLayerBound`), the part
(i) holds if every operation of an order `n ≥ 1` keeps it. -/
theorem historyRegular_of_forall_operation [NeZero N] {O : OldTestsConstants}
    (hO : O.PlaquetteTestsHold H.toHistoryTests) (hnum : 0 < C.k → H.OldTestsNumbers O 0)
    (hε : H.ε 0 ≤ ENNReal.ofReal (δ 0)) (hR : 2 ≤ C.R 1)
    (hnew : ∀ n < C.k, H.NewLayerBound n δ)
    (hop : ∀ ⦃n : ℕ⦄ (ℓ : Label C n) (f : ℓ.Formation), 1 ≤ n → f.HistoryRegularAt H δ →
      ∀ (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n), (f.operation ρ hLR).HistoryRegularAt H δ) :
    H.HistoryRegular δ :=
  historyRegular_of_forall_step_of_forall_operation
    (fun _ f hk σ hLR ↦ Label.Formation.historyRegularAt_step_zero hO f hk σ hLR (hnum hk) hε hR
      (hnew 0 hk))
    (fun _ _ _ hn hf hk σ hLR ↦ hf.step hn hk σ hLR (hnew _ hk)) hop

end HistoryNumbers

end WilsonLoop

end CoreLean

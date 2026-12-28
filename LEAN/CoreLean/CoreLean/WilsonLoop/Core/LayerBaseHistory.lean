module

public import CoreLean.WilsonLoop.Core.LabelBackgroundCritical
public import CoreLean.WilsonLoop.Core.LayerConstantsBase

/-!
# The last statement of `lem:layer-base` for data with a history

`MinimiserConstants.IsLayerConstants.layer_base_of_history` (Core `lem:layer-base`, last statement)
supposes that the background of the label lies in `𝔘(a^v_0)`, is stationary and is in the axial
gauge.  The Core has the three properties from the definition of the background (`def:density`(i))
and from the regularity of data with a history, `prop:history-regular`(i).  Here they are proved.

## Main statements

* `HistoryNumbers.HistoryRegular.isCritical_backgroundField`,
  `HistoryNumbers.HistoryRegular.isAxialGauge_backgroundField`: the background of a label at data
  with a history is critical on `W⁺` and in the axial gauge, if `δ̄_j ≤ a^v_1` for `j ≤ m`.
* `MinimiserConstants.IsLayerConstants.layer_base_of_historyRegular`: the last statement of
  `lem:layer-base`, with the two parts of `prop:history-regular` as its only hypotheses on the
  background.

## References

Core `lem:layer-base`, `prop:history-regular`, `def:density`(i), `thm:minimiser`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### The background at data with a history -/

namespace HistoryNumbers.HistoryRegular

variable {H : HistoryNumbers C G} {δ : ℕ → ℝ} (hH : H.HistoryRegular δ) {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} (hO : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
  (hH𝔟 : H.cubeTest = 𝔟.toCubeTestParams) {m : ℕ} (hm : 1 ≤ m) (hδ : ∀ j ≤ m, δ j ≤ 𝔟.a₁v)
  {ℓ : Label C m} (T : ℓ.Formation) {V : Data G C.toScales} (hV : T.HasHistory H V)
  (hχ : H.labelTest ℓ (V m) ≠ 0)
include hH hH𝔟 hm hδ T hV hχ

omit [NeZero N] in
/-- Data with a history are regular on `W⁺` with the constant `a^v_1`, if `δ̄_j ≤ a^v_1` for `j ≤ m`
(Core, `prop:history-regular`(i)). -/
theorem isRegularData_a₁v :
    IsRegularData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V 𝔟.a₁v := by
  have h := (hH ℓ T V hm hV hχ).isRegularData (ε₁ := 𝔟.a₁v) fun j _ hΩ ↦
    hδ j <| not_lt.1 fun hjm ↦ hΩ.ne_empty (ℓ.Ω_of_lt j hjm)
  simpa only [hH𝔟] using h

include hO hK

/-- **The background of a label at data with a history is critical on `W⁺`** (Core,
`def:density`(i), `prop:history-regular`(i), `thm:minimiser`). -/
theorem isCritical_backgroundField :
    IsCritical 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG 𝔟.a₀v V
      (restrict ℓ.supportPlus (ℓ.backgroundField H.cubeTest H.𝔱 V)) := by
  rw [hH𝔟]
  exact hO.isCritical_backgroundField hK (Nat.one_le_iff_ne_zero.1 hm) H.𝔱
    (hH.isRegularData_a₁v hH𝔟 hm hδ T hV hχ)

/-- **The background of a label at data with a history is in the axial gauge** (Core,
`def:density`(i), `prop:history-regular`(i)). -/
theorem isAxialGauge_backgroundField :
    ℓ.toDomainSeq.IsAxialGauge H.𝔱 𝔟.hr (ℓ.backgroundField H.cubeTest H.𝔱 V) := by
  rw [hH𝔟]
  exact hO.isAxialGauge_backgroundField hK (Nat.one_le_iff_ne_zero.1 hm) H.𝔱
    (hH.isRegularData_a₁v hH𝔟 hm hδ T hV hχ)

end HistoryNumbers.HistoryRegular

/-! ### `lem:layer-base`, last statement -/

variable {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {U : GField G C.size} {cQ CQ CQ' KΛ Klr : ℝ}

local notation "π" => C.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 hL
local notation "cutData" => (Data.averages 𝔟.hr U)

/-- **Core `lem:layer-base`, last statement**, at the numbers of `IsLayerConstants` and as printed:
let `U` be the background of a label of an order `m ≥ n` at data which has a history and at which
`χ_m(Ω_m)` does not vanish.  Then `eq:layer-base` holds with `α = K_b ε̄_n`, and `U` and
`e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the constants `2L²K_b C_Q ε̄_n` and
`2L²K_b C'_Q ε̄_n`.  The hypotheses on the background are the two parts of `prop:history-regular`,
with `δ̄_j ≤ a^v_1` for `j ≤ m`: by the first, `U` is a critical field of `𝔘(a^v_0)` in the axial
gauge (`HistoryNumbers.HistoryRegular.isCritical_backgroundField`). -/
theorem MinimiserConstants.IsLayerConstants.layer_base_of_historyRegular
    (h : K.IsLayerConstants 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ CQ' KΛ Klr)
    {m : ℕ} {ℓ' : Label C m} {H : HistoryNumbers C G} {V : Data G C.toScales} {Kb β₀ : ℝ}
    {δ εbar : ℕ → ℝ} (hO : 𝔟.IsOfMinimiser K)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hm : n ≤ m) (hW : Y ⊆ ℓ'.supportPlus) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ ℓ'.Ω i)
    (hU : U = ℓ'.backgroundField H.cubeTest H.𝔱 V) (hH𝔟 : H.cubeTest = 𝔟.toCubeTestParams)
    (h𝔱 : H.UsesMeanTransports) (hδ : H.HistoryRegular δ) (hδa : ∀ j ≤ m, δ j ≤ K.a₁v)
    (hH : H.HistoryLayerPlaquettes fun j ↦ Kb * εbar j)
    (T : ℓ'.Formation) (hV : T.HasHistory H V) (hχ : H.labelTest ℓ' (V m) ≠ 0)
    (hb : 0 ≤ Kb) (ha : ∀ j ≤ m, 0 ≤ εbar j)
    (hg : ∀ i j, i < j → j ≤ C.k → εbar i ≤ εbar j ∧
      εbar j ≤ (1 + β₀) * Real.sqrt ((j : ℝ) - i) * εbar i)
    (hβ₀ : 1 + β₀ ≤ (C.L : ℝ) ^ 2)
    (hε : 2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M) :
    (ℓ'.toDomainSeq.truncate n).HasSmallPlaquettesOn ℓ'.supportPlus U (Kb * εbar n) ∧
      h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n))))) U
        ((ℓ'.toDomainSeq.truncate n).backgroundForm 𝔟.hG ℓ'.supportPlus cutData U
          (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * (Kb * εbar n)))) Kd.B₆) KΛ
        (2 * (C.L : ℝ) ^ 2 * Kb * CQ * εbar n) (2 * (C.L : ℝ) ^ 2 * Kb * CQ' * εbar n) := by
  have hm₁ : 1 ≤ m := by omega
  have hδ' : ∀ j ≤ m, δ j ≤ 𝔟.a₁v := fun j hj ↦ (hδa j hj).trans_eq hO.a₁v_eq.symm
  have hcrit := hδ.isCritical_backgroundField hO h.isMinimalOrbit hH𝔟 hm₁ hδ' T hV hχ
  have hax := hδ.isAxialGauge_backgroundField hO h.isMinimalOrbit hH𝔟 hm₁ hδ' T hV hχ
  rw [← hU] at hcrit hax
  have h𝔱' : H.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG := by
    simpa only [hH𝔟] using h𝔱.transport_eq
  exact h.layer_base_of_history hO hR h1 hn hY₁ hY₂ hY₃ hY hm hW hΩ
    (hO.a₀v_eq ▸ hcrit.1.1) (h𝔱' ▸ hax) hcrit.isStationary hU hH T hV hχ hb ha hg hβ₀ hε

end CoreLean.WilsonLoop

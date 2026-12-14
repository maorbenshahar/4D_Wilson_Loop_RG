import CoreLean.WilsonLoop.Core.BackgroundField

/-!
# The Landau-gauge background field at the trivial base — `thm:background-field`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`, `eq:moved-minimiser`)
writes the minimiser of the moved data `e^{iY}` near the trivial data as
`W(Y) = (e^{ia₀𝓗(𝔟_Y)})^{w_Y}`: the configuration `U(Y) = e^{ia₀𝓗(𝔟_Y)}` is in the Landau gauge
(`thm:background-field`(ii), `R D^* 𝓗 = 0`), critical, with the relative average `X(𝓗) = 𝔟_Y`, the
constraint of the data; and `w_Y` takes its values in `G` for real `Y`.  The Supplement reads its
polarisations at `U(τ) = e^{ia₀𝓗_k(τB)}` (`S-sec:symbols`, the paragraph before `S-lem:top-taylor`),
which, unlike the minimiser in the axial gauge, commutes with the translations of the lattice
(`S-lem:top-taylor`(i)).

This file specialises the background field at a regular base (`Core/BackgroundField.lean`) to the
trivial base `V₀ = 1`, `U₀ = 1`, which is a base for every constant (`isBackgroundBase_one`).

## Main definitions

* `CoreLean.RetainedVariational.IsTrivialLandauFamily S hG φ`: a Landau family at the trivial
  base: `φ` is holomorphic at `0`, `φ(0) = 0`, and `φ(Y)` is a Landau critical field of the data
  `e^{iY}` for the real rows `Y` near `0`.
* `CoreLean.RetainedVariational.trivialLandauField S hG`: the background field at the trivial base
  (`backgroundField`); `trivialLandauConfig S hG Y = e^{ia₀ 𝓗(Y)}` its configuration.

## Main statements

* `CoreLean.RetainedVariational.exists_trivialLandauField`: **the Landau-gauge background field at
  the trivial base**: holomorphic, a Landau critical field of the data `e^{iY}` for real `Y`, the
  only one near `0`, and `e^{ia₀φ(Y)}` is a `G`-valued gauge transform of the unique regular
  critical configuration of the data `e^{iY}` in the axial gauge.
* `CoreLean.RetainedVariational.exists_trivialLandauField_spec`: the chosen family
  `trivialLandauField` has these properties near `0`, and every trivial Landau family agrees with it
  near `0` on the real rows: **the definition does not depend on the choice**.

## Implementation notes

* **The choice.**  `trivialLandauField` is `backgroundField` at the trivial base, chosen among the
  trivial Landau families, which are required to be Landau critical fields only for the real rows
  near `0`; any two agree there (`exists_backgroundField_spec`), which is all that the
  polarisations read.
* **The constant.**  The trivial data are regular with every constant; `exists_trivialLandauField`
  takes the largest admissible one, `ε = a^v_1/C'_d`, for the radius `r = C_dε` of the polydisc.

## References

* Core, `thm:background-field`(ii), (iii), `eq:moved-minimiser`, `thm:landau-gauge`,
  `thm:minimiser`(ii), `def:axial-gauge`.
* Supplement, `S-sec:symbols`, `S-lem:top-taylor`, `S-lem:level-lift`(i).
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex RetainedGauge WalkLocal PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The Landau-gauge background field at the trivial base** (Core, `thm:background-field`(ii),
(iii) at `V₀ = 1`, `U₀ = 1`, with `thm:minimiser`(ii)): for a closed connected group and every `L`
there are numbers `M_c`, `a^v_0 > 0` and `r > 0` such that on every sequence with `L`, block size
`M = L^{m_M} ≥ M_c` and `R ≥ 27` there is a family `φ(Y)` of forms of the rows `Y` with

* `φ` holomorphic at every row `Y` with values in `𝔤^c` and `‖Y‖ ≤ r`, and `φ(0) = 0`;
* for every row `Y` with values in `𝔤` and `‖Y‖ ≤ r`, `φ(Y)` is a Landau critical field of the data
  `e^{iY}` (`LandauCriticalField`), and `e^{ia₀φ(Y)}` has a transform by a gauge transformation with
  values in `G` which is the only regular critical configuration of the data `e^{iY}` in the axial
  gauge relative to `1` with the constant `a^v_0`;
* in a neighbourhood of `0`, `φ(Y)` is the only Landau critical field of the data `e^{iY}`, for
  every such `Y`.

The neighbourhood of the uniqueness depends on the sequence: it is a ball of the field norm of
the reblocked sequence, not the ball `‖A‖_{∞,*} ≤ a₅`, uniform in the sequence, of Core
`thm:critical`(ii).  It is used only to show that the chosen family `trivialLandauField` does not
depend on the choice (`exists_trivialLandauField_spec`), for which any neighbourhood suffices.

This is `exists_backgroundField` at the trivial base (`isBackgroundBase_one`) with the constant
`ε = a^v_1/C'_d`: `φ = 𝓗(𝔟_Y)` is upstream's `retainedBackgroundSolution`, on the sequence
reblocked with a fixed block size. -/
theorem exists_trivialLandauField (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 r : ℝ), 0 < aV0 ∧ 0 < r ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM →
      27 ≤ S.R →
      ∃ φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S),
        (∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lieC) → ‖Y‖ ≤ r → AnalyticAt ℂ φ Y) ∧ φ 0 = 0 ∧
        (∀ Y : LBond S → Mat, (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r →
          LandauCriticalField S hG 1 RelativeAverage.oneC Y (φ Y) ∧
          ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
            AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC
              ((AverageHolo.moveC RelativeAverage.oneC (aC S • φ Y)).gauge w) ∧
            ∀ W', AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y)
              RelativeAverage.oneC W' →
                W' = (AverageHolo.moveC RelativeAverage.oneC (aC S • φ Y)).gauge w) ∧
        ∃ 𝒰 ∈ 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), ∀ Y : LBond S → Mat,
          (∀ c, Y c ∈ G.lie) → ‖Y‖ ≤ r → ∀ A ∈ 𝒰,
            LandauCriticalField S hG 1 RelativeAverage.oneC Y A → A = φ Y := by
  obtain ⟨Mc, aV0, aV1, B₃, C_d, C_d', Ccf, B₆, haV0, haV1, hB₃, hCd, hCd', -, -, h⟩ :=
    exists_backgroundField hG hGc hconn L
  have hCd'0 : 0 < C_d' := by linarith
  have hε : 0 < aV1 / C_d' := div_pos haV1 hCd'0
  refine ⟨Mc, aV0, C_d * (aV1 / C_d'), haV0, mul_pos (by linarith) hε, fun S hL hMc hR ↦ ?_⟩
  obtain ⟨-, φ, w, hF, 𝒰, h𝒰, huniq⟩ := h S hL hMc hR (le_of_eq (mul_div_cancel₀ aV1 hCd'0.ne'))
    (isBackgroundBase_one S hG haV0.le (by linarith) hε.le)
  exact ⟨φ, hF.analyticAt, hF.map_zero, fun Y hY hYr ↦ ⟨hF.landauCriticalField Y hY hYr, w Y,
    hF.gauge_mem_carrier Y hY hYr, hF.axialCriticalField Y hY hYr,
    hF.eq_of_axialCriticalField Y hY hYr⟩, 𝒰, h𝒰, huniq⟩

/-! ### The chosen Landau family -/

/-- **A trivial Landau family** on a sequence (Core, `thm:background-field`(ii) at `V₀ = 1`,
`U₀ = 1`): a Landau family at the trivial base (`IsLandauFamily`), i.e. a family `φ` of
forms of the rows on the bonds of the layers, holomorphic at `0`, with `φ(0) = 0`, such that for
the real rows `Y` near `0` the form `φ(Y)` is a Landau critical field of the data `e^{iY}`.
Upstream's background solution is one (`exists_trivialLandauField`), and any two agree on the real
rows near `0` (`exists_trivialLandauField_spec`). -/
abbrev IsTrivialLandauFamily (S : SeqDom) (hG : G.LieInput)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop :=
  IsLandauFamily S hG 1 RelativeAverage.oneC φ

/-- **The Landau-gauge background field at the trivial base** `Y ↦ 𝓗(𝔟_Y)` (Core,
`thm:background-field`(ii), `eq:moved-minimiser`): the background field `backgroundField` at the
trivial base.  On the sequences with a large block size it is a trivial Landau family, and on the
real rows near `0` it does not depend on the choice (`exists_trivialLandauField_spec`). -/
def trivialLandauField (S : SeqDom) (hG : G.LieInput) :
    (LBond S → Mat) → Form1 N (SequenceAverages.N0 S) :=
  backgroundField S hG 1 RelativeAverage.oneC

/-- **The configuration in the Landau gauge** `U(Y) = e^{ia₀𝓗(𝔟_Y)}` of the data `e^{iY}` at the
trivial base (Core, `eq:moved-minimiser` at `U₀ = 1`; the configuration `U(τ)` of the Supplement,
`S-sec:symbols`, before `S-lem:top-taylor`). -/
def trivialLandauConfig (S : SeqDom) (hG : G.LieInput) (Y : LBond S → Mat) :
    Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC RelativeAverage.oneC (aC S • trivialLandauField S hG Y)

/-- The configuration at the trivial base is `backgroundConfig` there. -/
theorem trivialLandauConfig_eq_backgroundConfig (S : SeqDom) (hG : G.LieInput)
    (Y : LBond S → Mat) :
    trivialLandauConfig S hG Y = backgroundConfig S hG 1 RelativeAverage.oneC Y :=
  rfl

/-- **The chosen Landau family** (Core, `thm:background-field`(ii), (iii) at `V₀ = 1`, `U₀ = 1`):
for a closed connected group and every `L` there are a block size `M_c` and a number `a^v_0 > 0`
such that on every sequence with `L`, block size `M ≥ M_c` and `R ≥ 27`

* `trivialLandauField` is a trivial Landau family;
* every trivial Landau family agrees with it on the real rows near `0`, so that it does not depend
  on the choice there;
* for the real rows `Y` near `0`, `U(Y) = e^{ia₀𝓗(𝔟_Y)}` (`trivialLandauConfig`) has a transform
  by a gauge transformation with values in `G` which is the only regular critical configuration of
  the data `e^{iY}` in the axial gauge relative to `1` with the constant `a^v_0`.

This is `exists_backgroundField_spec` at the trivial base (`isBackgroundBase_one`). -/
theorem exists_trivialLandauField_spec (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 : ℝ), 0 < aV0 ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      IsTrivialLandauFamily S hG (trivialLandauField S hG) ∧
      (∀ φ, IsTrivialLandauFamily S hG φ →
        ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) → φ Y = trivialLandauField S hG Y) ∧
      ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) →
        ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
          AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y) RelativeAverage.oneC
            ((trivialLandauConfig S hG Y).gauge w) ∧
          ∀ W', AxialCriticalField S hG aV0 (retainedBackgroundMovedData 1 Y)
            RelativeAverage.oneC W' → W' = (trivialLandauConfig S hG Y).gauge w := by
  obtain ⟨Mc, aV0, aV1, B₃, C_d', B₆, haV0, haV1, hB₃, -, -, h⟩ :=
    exists_backgroundField_spec hG hGc hconn L
  refine ⟨Mc, aV0, haV0, fun S hL hMc hR ↦ ?_⟩
  obtain ⟨hfam, hagree, -, hmin⟩ := h S hL hMc hR (by rw [mul_zero]; exact haV1.le)
    (isBackgroundBase_one S hG haV0.le (by linarith) le_rfl)
  refine ⟨hfam, hagree, ?_⟩
  filter_upwards [hmin] with Y hY hYl
  obtain ⟨-, w, hw, -, hax, huniq⟩ := hY hYl
  exact ⟨w, hw, hax, huniq⟩

end CoreLean.RetainedVariational

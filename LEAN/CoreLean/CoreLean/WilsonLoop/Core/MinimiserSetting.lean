import CoreLean.WilsonLoop.Core.OldTests

/-!
# The setting of `thm:minimiser` for the tests of a history

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) chooses, in `thm:minimiser`, numbers `M₁`,
`R₂`, `a^v_0`, `a^v_1`, `B₃` depending on `L` and `G` only, at which the minimal configurations of
the supports of the sequences of domains form one orbit; from `def:cube-minimiser` on, the tests
of the steps are formed with these numbers and a block size `M_c` with `L R₂ M₁ ≤ M_c ≤ M₂`
(`eq:layer-condition`, `def:parameters`), and `lem:old-tests`, `prop:boundary-change` and
`thm:step-identity` are stated in this setting.  This file states the setting for a history of
tests (`HistoryTests.MinimiserSetting`) and draws from it what the step needs beyond
`lem:old-tests`: the minimisers in the axial gauge are Borel functions of the data, on the cubes
of the tests and on every support of a sequence of the label of a step, so that the deviation
tests and the fields `V^{(n)}` are Borel functions of the fields.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting`: the setting of `thm:minimiser` for the tests
  `H`: a connected group, numbers `K` at which `thm:minimiser` holds
  (`MinimiserConstants.IsMinimalOrbit`), and plaquette tests which are those of `K` and `M_c`.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.minimiserHyp`: the hypotheses `DomainSeq.MinimiserHyp` of the
  uniqueness and the measurability of the minimiser hold on every support of every sequence which
  fits the numbers; `IsMinimalOrbit.measurable_axialMinimiser`,
  `IsMinimalOrbit.measurable_axialMinimiser_cubeSeq`: the minimiser is then a Borel function of
  the data, also for the problem of a cube.
* `MinimiserConstants.fits_of_le`: the sequences of the labels fit the numbers.
* `HistoryTests.MinimiserSetting.holds`: in the setting, the numbers of `lem:old-tests`
  (`MinimiserConstants.IsOldTestsConstants`) give its conclusion for the tests.
* `HistoryTests.MinimiserSetting.measurable_deviation`, `.measurable_deviationTestProduct`,
  `.measurable_stepZeta`: the deviation tests, their products and the weight `ζ(Ω^c_{n+1})` are
  Borel functions of the fields.
* `HistoryTests.MinimiserSetting.measurable_axialMinimiser`, `.measurable_evaluationField`: on a
  support of a sequence of a label, the minimiser and the field `V^{(n)}` are Borel functions of
  the data.

## Implementation notes

The setting is the one in which `MinimiserConstants.IsOldTestsConstants` states `lem:old-tests`
(`H.cubeTest = K.cubeTestParams hr hG C eMc heMc`), with `C.L = L`, the conditions
`R₂ M₁ ≤ M_c ≤ M₂` of `box_general` and `box_background`, and the connectedness of the group, which
the uniqueness of the minimiser in the axial gauge uses.  The Core's `M_c ≥ L R₂ M₁` is stronger
than `M_c ≥ R₂ M₁`, which is what the measurability needs.

## References

* Core, `thm:minimiser`, `def:cube-minimiser`, `eq:layer-condition`, `def:parameters`,
  `lem:old-tests`, `thm:step-identity`.
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The minimiser at the numbers of `thm:minimiser` -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The hypotheses of the uniqueness of the minimiser hold at the numbers of `thm:minimiser`**,
on every support of every sequence which fits them (`MinimiserConstants.Fits`): `thm:minimiser`
with (i′) by `IsMinimalOrbit`, the conditions of a support by `thm:support`
(`Support.containsLayerBlocks`, `Support.containsΩOneBonds`), and the conditions on the numbers. -/
theorem IsMinimalOrbit.minimiserHyp (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    D.MinimiserHyp hr W.sites hG K.a₀v K.a₁v K.B₃ where
  two_mul_L_le := le_trans (by omega) hK.four_mul_L_le
  containsLayerBlocks := W.containsLayerBlocks (le_trans (by omega) hK.four_mul_L_le)
    hK.two_le_R₂_mul
  containsΩOneBonds := W.containsΩOneBonds K.R₂_pos
  minimalOrbit := h.minimalOrbit hK W
  a₁v_nonneg := K.a₁v_pos.le
  a₀v_nonneg := K.a₀v_pos.le
  a₀v_le := hK.a₀v_le_regAvgSmallConst

/-- **The minimiser is a Borel function of the data at the numbers of `thm:minimiser`**, on every
support of every sequence which fits them, for a connected group. -/
theorem IsMinimalOrbit.measurable_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    (hconn : IsConnected (G.carrier : Set GLN)) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (𝔱 : TransportRule G S) :
    Measurable (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v) :=
  (h.minimiserHyp hK W).measurable_axialMinimiser G.isClosed_mats hconn 𝔱

/-- **The minimiser of the problem of a cube is a Borel function of its data** (Core,
`def:cube-minimiser`(ii)), at the numbers of `thm:minimiser`, for `R₂ M₁ ≤ M_c ≤ M₂` and a
connected group. -/
theorem IsMinimalOrbit.measurable_axialMinimiser_cubeSeq (h : K.IsMinimalOrbit hr hG)
    (hconn : IsConnected (G.carrier : Set GLN)) {C : CubeSystem} (hL : C.L = L) {eMc : ℕ}
    {heMc : eMc ≤ C.mT} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {j : ℕ}
    {hj : j ≤ C.k} (c : (C.s j hj).Idx) (𝔱 : TransportRule G C.toScales) :
    Measurable (axialMinimiser hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG 𝔱
      K.a₀v K.a₁v) := by
  have hK := fits_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc
  subst hL
  exact h.measurable_axialMinimiser hconn hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    (cubeSeqSupport C K.R₂_pos hMc hM₂) 𝔱

/-- **The sequences with a block size at least `M_c` fit the numbers** of `thm:minimiser`, for
`R₂ M₁ ≤ M_c`: in particular the sequences of the labels, whose block size is `M ≥ L² M₂ ≥ M_c`
(`CubeSystem.eM₂_add_two_le`). -/
theorem fits_of_le {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} (heMc : eMc ≤ C.mT)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (hR : 0 < R)
    (hle : eMc ≤ e) (D : DomainSeq C.toScales e he R) : K.Fits D := by
  have h₁ : C.L ^ eMc ≤ C.L ^ e := Nat.pow_le_pow_right C.L_pos hle
  subst hL
  exact
    { L_eq := rfl
      eM₁_le := (K.eM₁_le_of_mul_le hMc).trans hle
      R₂_mul_le := (hMc.trans h₁).trans (Nat.le_mul_of_pos_left _ hR)
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc heMc }

end MinimiserConstants

/-! ### The setting of a history -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {r : ℝ} {L : ℕ}

/-- **The setting of `thm:minimiser` for the tests of a history** (Core, from
`def:cube-minimiser` on; the setting of `lem:old-tests` and `thm:step-identity`): the group is
connected, `K` are numbers at which `thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`),
the scale factor of the cube system is `L`, and the plaquette tests are those of `K` and the block
size `M_c = L^{eMc}` (`MinimiserConstants.cubeTestParams`), with `R₂ M₁ ≤ M_c ≤ M₂`
(`eq:layer-condition`, `def:parameters`).  The numbers of `lem:old-tests` are then those of
`MinimiserConstants.IsOldTestsConstants` (`MinimiserSetting.holds`), and the minimisers are Borel
functions of the data (`MinimiserSetting.measurable_deviation`,
`MinimiserSetting.measurable_evaluationField`). -/
structure MinimiserSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) : Prop where
  /-- The group is connected. -/
  isConnected : IsConnected (G.carrier : Set GLN)
  /-- `thm:minimiser` holds at the numbers `K`. -/
  isMinimalOrbit : K.IsMinimalOrbit hr hG
  /-- The scale factor of the cube system is `L`. -/
  L_eq : C.L = L
  /-- `M_c ≤ L^{m_𝕋}`. -/
  eMc_le_mT : eMc ≤ C.mT
  /-- The plaquette tests are those of `K` and `M_c`. -/
  cubeTest_eq : H.cubeTest = K.cubeTestParams hr hG C eMc eMc_le_mT
  /-- `R₂ M₁ ≤ M_c`. -/
  R₂_mul_M₁_le : K.R₂ * K.M₁ ≤ C.L ^ eMc
  /-- `M_c ≤ M₂`. -/
  eMc_le_eM₂ : eMc ≤ C.eM₂

namespace MinimiserSetting

variable {H} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- **`lem:old-tests` in the setting**: numbers of the lemma for `K` and `M_c`
(`MinimiserConstants.IsOldTestsConstants`) give its conclusion for the tests, with the numbers
`M₁`, `R₂`, `B₃` of `K`. -/
theorem holds {O : OldTestsConstants} (hO : K.IsOldTestsConstants hr hG eMc O) :
    O.Holds H K.eM₁ K.R₂ K.B₃ :=
  hO C H hS.L_eq hS.eMc_le_mT hS.cubeTest_eq

/-- The sequences of domains with the block size of the labels fit the numbers `K`. -/
theorem fits {R : ℕ} (hR : 0 < R) (D : DomainSeq C.toScales C.eM C.eM_le_mT R) : K.Fits D :=
  MinimiserConstants.fits_of_le hS.L_eq hS.eMc_le_mT hS.R₂_mul_M₁_le hR
    (hS.eMc_le_eM₂.trans (by have := C.eM₂_add_two_le; omega)) D

/-- **The minimisers of the cubes of the tests are Borel functions of their data**, the hypothesis
of `CubeTestParams.measurable_deviationTest` and `HistoryTests.measurable_stepZeta`. -/
theorem measurable_cubeMinimiser {n : ℕ} (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    Measurable (axialMinimiser H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
      (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v) := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.measurable_axialMinimiser_cubeSeq hS.isConnected hS.L_eq
    hS.R₂_mul_M₁_le hS.eMc_le_eM₂ c H.𝔱

/-- **The deviation test `f'_{□'}(V_n)` is a Borel function of the field** (Core,
`def:step-regions`(iii)). -/
theorem measurable_deviation {n : ℕ} (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    Measurable (H.deviation n hk c) :=
  CubeTestParams.measurable_deviationTest (hS.measurable_cubeMinimiser hk c)

/-- **The deviation tests of a step are a Borel function of the field**, for `κ_s > 0`. -/
theorem measurable_deviationTestProduct (hκ : 0 < H.κs) {n : ℕ} (hk : n < C.k)
    (X : Finset (Site C.size)) : Measurable (H.deviationTestProduct n hk X) :=
  measurable_softProduct hκ (fun c ↦ hS.measurable_deviation hk c) _

/-- **`ζ(Ω^c_{n+1})` is a Borel function of `(V_n, V_{n+1})`**, for `κ_s > 0`. -/
theorem measurable_stepZeta (hκ : 0 < H.κs) {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ)
    (Ω : Finset (C.r (n + 1) hk).Idx) :
    Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.stepZeta ℓ hk g Ω p.1 p.2 :=
  H.measurable_stepZeta ℓ hk g Ω hκ fun c ↦ hS.measurable_cubeMinimiser hk c

/-- **The minimiser on a support of a sequence of a label is a Borel function of the data**, at
the numbers of the tests: the sequences of the labels fit `K` (`MinimiserSetting.fits`). -/
theorem measurable_axialMinimiser {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    Measurable (axialMinimiser H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
      H.cubeTest.a₁v) := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.measurable_axialMinimiser hS.isConnected
    (hS.fits (Nat.pos_of_ne_zero (NeZero.ne R)) D) W H.𝔱

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a sequence of a label is a Borel function of the data**
(`measurable_evaluationField`), at the numbers of the tests, on a support for the numbers of `K`. -/
theorem measurable_evaluationField {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) (n : ℕ) (hn : n + 1 ≤ C.k) :
    Measurable (evaluationField H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
      H.cubeTest.a₁v n hn) :=
  WilsonLoop.measurable_evaluationField n hn (hS.measurable_axialMinimiser D W)

end MinimiserSetting

end HistoryTests

end WilsonLoop

end CoreLean

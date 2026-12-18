import CoreLean.WilsonLoop.Core.BackgroundField
import CoreLean.WilsonLoop.Core.LayerBondBridge
import CoreLean.WilsonLoop.Core.MinimalOrbit
import CoreLean.WilsonLoop.Core.RegularDataBridge
import CoreLean.WilsonLoop.Core.TorusProblemBridge
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# A minimal configuration of regular data is a base of upstream's background field

These are the steps of the proof of `MinimiserConstants.exists_backgroundField_isMinimal`
(`Core/TorusMovedBackground.lean`, Core `thm:background-field`) from upstream's
`CoreLean.RetainedVariational.exists_backgroundField`.

Upstream's `CoreLean.RetainedVariational.exists_backgroundField` (`Core/BackgroundField.lean`,
Core `thm:background-field`) moves the minimal configuration of regular data at a base
(`RetainedVariational.IsBackgroundBase`): data with values in `G`, regular with a constant
`ε ≥ 0`, and a configuration in `𝔘(B₃ε)` which is minimal in `𝔘(a^v_0) ∩ 𝔙(V)` and critical.
On the torus our problem is upstream's (`Core/TorusProblemBridge.lean`); this file shows that a
minimal configuration of our problem on the torus, at numbers at which `thm:minimiser` holds
(`MinimalOrbit`), makes its data a base.

## Main statements

* `CoreLean.WilsonLoop.MinimalOrbit.mem_regularFields_of_isMinimal`: a minimal configuration of
  regular data with the constant `ε` lies in `𝔘(B₃ε)` (`thm:minimiser`(i), with (i′)).
* `CoreLean.WilsonLoop.MinimalOrbit.isBackgroundBase`: a minimal configuration of the torus makes
  its data upstream's base, with the same numbers `a^v_0`, `B₃`.
* `CoreLean.RetainedVariational.MinimalField.of_minimalField`,
  `CoreLean.RetainedVariational.IsBackgroundBase.of_minimalField`: the minimal configurations of
  two classes `𝔘(a^v_0)`, `𝔘(a'_0)` which contain each other's minimisers agree; so a base for our
  numbers is one for upstream's.
* `CoreLean.WilsonLoop.Data.toLayer_expMul`: our moved data `e^{iB}V` on the bonds of the layers
  are upstream's `retainedBackgroundMovedData`, with the rows `Data.toRows` of `B`
  (`Data.norm_toRows_le`, `Data.toRows_mem_lie`).
* `CoreLean.WilsonLoop.GField.cast_toConfig_gauge_move`: our moved configuration `(e^{iA}U)^w` is
  upstream's `(AverageHolo.moveC U A)^w`.

## References

* Core `thm:minimiser`(i), (ii), `thm:background-field`, `def:regular-data`, `def:minimal`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Lattices SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

omit [NeZero N] in
/-- **A minimal configuration of regular data lies in `𝔘(B₃ε)`** (Core, `thm:minimiser`(i), with
the orbit (i′) of the minimal configurations): the minimiser of `CriticalOrbit` lies in
`𝔘(B₃ε)`, every minimal configuration is a gauge transform of it, and `𝔘(B₃ε)` is gauge
invariant (`gauge_mem_regularFields`). -/
theorem MinimalOrbit.mem_regularFields_of_isMinimal (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v) (hV : IsRegularData hr D W V ε)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U) :
    U ∈ regularFields D W hG (B₃ * ε) := by
  obtain ⟨U₀, hU₀, hmin₀, -⟩ := H.criticalOrbit V ε hε hεa hV
  obtain ⟨g, rfl⟩ := H.isMinimal_orbit V ε hε hεa hV U₀ U hmin₀ hU
  exact gauge_mem_regularFields hU₀ _

/-- **A minimal configuration of the torus makes its data a base** (Core, `thm:minimiser`(i),
`thm:background-field`; upstream's `RetainedVariational.IsBackgroundBase`): at numbers at which
`thm:minimiser` holds on the torus (`MinimalOrbit`), with `0 ≤ a^v_0 ≤ c₂` and `B₃ ≥ 0`, for data
`V` regular on the torus with a constant `0 ≤ ε ≤ a^v_1`, `ε ≤ α_M`, and a minimal configuration
`U` of `V`, the data `V` on the bonds of the layers (`Data.toLayer`) and `U` are a base of
upstream's background field on `D.toSeqDom` with the numbers `a^v_0`, `B₃` and the constant
`ε`.  The data are regular there (`isRegularData_univ_iff_of_le_avgDomainConst`), `U` lies in
`𝔘(B₃ε)` (`MinimalOrbit.mem_regularFields_of_isMinimal`), is minimal
(`isMinimal_restrict_univ_iff`) and critical (`MinimalOrbit.isCritical_of_isMinimal`). -/
theorem MinimalOrbit.isBackgroundBase (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hεM : ε ≤ avgDomainConst N r S.L) (hV : IsRegularData hr D Finset.univ V ε)
    {U : GField G S.size} (hU : IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ U)) :
    RetainedVariational.IsBackgroundBase D.toSeqDom hG a₀v B₃ ε (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) where
  nonneg := hε
  regularData := (isRegularData_univ_iff_of_le_avgDomainConst hr hRM hεM).1 hV
  mem_carrier := V.toLayer_mem D
  regularField := (restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃ hε) U).1
    (H.mem_regularFields_of_isMinimal hε hεa hV hU)
  minimalField := (isMinimal_restrict_univ_iff hr hRM hG ha₀ hc₀ U).1 hU
  criticalField := (H.isCritical_of_isMinimal hε hεa hV hU).criticalField_cast

/-! ### The moved data on the bonds of the layers -/

/-- **The rows of a move on the bonds of the layers**: the values `B_j(μ, y)` of a function on the
bonds of the lattices `T^{(j)}` with values in `𝔤`, on upstream's bonds of the layers of
`D.toSeqDom`. -/
def Data.toRows (D : DomainSeq S e he R) (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG)
    (c : LBond D.toSeqDom) : Matrix (Fin N) (Fin N) ℂ :=
  LieSpace.val (B c.scale (c.1.2.2, D.lbondSite c))

omit [NeZero N] [CompactSpace G.carrier] in
/-- The rows of a move take their values in `𝔤`. -/
theorem Data.toRows_mem_lie (D : DomainSeq S e he R)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (c : LBond D.toSeqDom) :
    Data.toRows D B c ∈ G.lie :=
  LieSpace.val_mem _

omit [NeZero N] [CompactSpace G.carrier] in
/-- The rows of a move bounded by `ρ ≥ 0` are bounded by `ρ`. -/
theorem Data.norm_toRows_le (D : DomainSeq S e he R)
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ ρ) : ‖Data.toRows D B‖ ≤ ρ :=
  (pi_norm_le_iff_of_nonneg hρ).2 fun _ ↦ hB _ _

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The moved data on the bonds of the layers are upstream's moved data** (Core,
`thm:background-field`: `V_B(c) = e^{iB(c)}V₀(c)`): `(e^{iB}V)` read on the bonds of the layers
(`Data.toLayer`) is upstream's `retainedBackgroundMovedData` of `V` and the rows of `B`. -/
theorem Data.toLayer_expMul (D : DomainSeq S e he R)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V : Data G S) :
    (Data.expMul hG B V).toLayer D =
      RetainedVariational.retainedBackgroundMovedData (V.toLayer D) (Data.toRows D B) :=
  rfl

/-! ### Changing the numbers of a base -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A minimal configuration for one class is minimal for another** (Core, `def:minimal`): if `U`
is minimal in `𝔘(α) ∩ 𝔙(V)`, a configuration `U'` is minimal in `𝔘(α') ∩ 𝔙(V)`, `U` lies in
`𝔘(α')` and `U'` in `𝔘(α)`, then `U` is minimal in `𝔘(α') ∩ 𝔙(V)`: each class contains the
minimiser of the other, so the two least actions agree.  This compares the minimal configurations
of our numbers `a^v_0` with those of upstream's existence of the minimiser. -/
theorem _root_.CoreLean.RetainedVariational.MinimalField.of_minimalField {T : SeqDom} {α α' : ℝ}
    {V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U U' : Config N (SequenceAverages.N0 T)}
    (hU : RetainedVariational.MinimalField T hG α V U)
    (hU' : RetainedVariational.MinimalField T hG α' V U')
    (hUα' : RetainedGauge.RegularField T hG U α') (hU'α : RetainedGauge.RegularField T hG U' α) :
    RetainedVariational.MinimalField T hG α' V U :=
  ⟨hU.1, hUα', fun W hW hWr ↦ (hU.2.2 U' hU'.1 hU'α).trans (hU'.2.2 W hW hWr)⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A base for other numbers** (Core, `thm:minimiser`(i) at two sets of numbers): a base
`(V, U)` with the numbers `a^v_0`, `B₃` and the constant `ε` is a base with the numbers `a'_0`,
`B'_3` and a constant `ε' ≥ ε`, if `U ∈ 𝔘(B'_3ε')` and `U ∈ 𝔘(a'_0)`, and if `V` has a
configuration `U'` minimal in `𝔘(a'_0) ∩ 𝔙(V)` which lies in `𝔘(a^v_0)`
(`RetainedVariational.MinimalField.of_minimalField`). -/
theorem _root_.CoreLean.RetainedVariational.IsBackgroundBase.of_minimalField {T : SeqDom}
    {a₀ a₀' B₃' ε ε' : ℝ} {V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U U' : Config N (SequenceAverages.N0 T)}
    (h : RetainedVariational.IsBackgroundBase T hG a₀ B₃ ε V U) (hε : ε ≤ ε')
    (hreg : RetainedGauge.RegularField T hG U (B₃' * ε'))
    (hUa : RetainedGauge.RegularField T hG U a₀')
    (hU' : RetainedVariational.MinimalField T hG a₀' V U')
    (hU'a : RetainedGauge.RegularField T hG U' a₀) :
    RetainedVariational.IsBackgroundBase T hG a₀' B₃' ε' V U :=
  ⟨h.nonneg.trans hε, h.regularData.mono hε, h.mem_carrier, hreg,
    h.minimalField.of_minimalField hU' hUa hU'a, h.criticalField⟩

/-! ### Our minimal configurations from upstream's -/

/-- **An upstream minimal configuration for another class is ours** (Core, `def:minimal`,
`thm:minimiser`(i)): at numbers at which `thm:minimiser` holds on the torus, for data `V` regular
with a constant `0 ≤ ε ≤ a^v_1` and `B₃ε ≤ a'_0`, a gauge field `X` whose configuration is
upstream's minimal configuration of `V` in the class `𝔘(a'_0)` and which lies in `𝔘(a^v_0)` is
minimal in our `𝔘(a^v_0) ∩ 𝔙(V)`: the minimiser of `thm:minimiser`(i) lies in `𝔘(a'_0)`
(`RetainedVariational.MinimalField.of_minimalField`). -/
theorem MinimalOrbit.isMinimal_of_minimalField (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hV : IsRegularData hr D Finset.univ V ε) {a₀' : ℝ} (hBa : B₃ * ε ≤ a₀')
    {X : GField G S.size}
    (hX : RetainedVariational.MinimalField D.toSeqDom hG a₀' (V.toLayer D)
      (X.toConfig.cast D.size_eq_N0))
    (hXa : RetainedGauge.RegularField D.toSeqDom hG (X.toConfig.cast D.size_eq_N0) a₀v) :
    IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ X) := by
  obtain ⟨U, hU, hmin⟩ := H.minimiserExists V ε hε hεa hV
  rw [← restrict_extend 1 U] at hU hmin
  refine (isMinimal_restrict_univ_iff hr hRM hG ha₀ hc₀ X).2 (hX.of_minimalField
    ((isMinimal_restrict_univ_iff hr hRM hG ha₀ hc₀ _).1 hmin) hXa
    ((restrict_univ_mem_regularFields_iff hG ((mul_nonneg hB₃ hε).trans hBa) _).1
      (regularFields_mono hBa hU)))

/-- **Our minimal configuration is a base for upstream's numbers** (Core, `thm:minimiser`(i) at
two sets of numbers, `thm:background-field`): at numbers `a^v_0`, `a^v_1`, `B₃` at which
`thm:minimiser` holds on the torus, if the data `V` (regular with `0 ≤ ε ≤ a^v_1`, `ε ≤ α_M`) have
upstream's base `U'` with the numbers `a'_0`, `B'_3`, and `B₃ε ≤ a'_0`, `B'_3ε ≤ a^v_0`, then our
minimal configuration `U` of `V` is a base with the numbers `a'_0`, `B'_3`.  `U'` is minimal in our
class (`MinimalOrbit.isMinimal_of_minimalField`), so `U` is a gauge transform of it (the orbit
(i′)) and lies in `𝔘(B'_3ε)`; and `U` is minimal in `𝔘(a'_0)`
(`RetainedVariational.IsBackgroundBase.of_minimalField`). -/
theorem MinimalOrbit.isBackgroundBase_of_isBackgroundBase (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (hB₃ : 0 ≤ B₃) (ha₀ : 0 ≤ a₀v)
    (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hεM : ε ≤ avgDomainConst N r S.L) (hV : IsRegularData hr D Finset.univ V ε)
    {U : GField G S.size} (hU : IsMinimal hr D Finset.univ hG a₀v V (restrict Finset.univ U))
    {a₀' B₃' : ℝ} {U' : Config N (SequenceAverages.N0 D.toSeqDom)}
    (h' : RetainedVariational.IsBackgroundBase D.toSeqDom hG a₀' B₃' ε (V.toLayer D) U')
    (hBa : B₃ * ε ≤ a₀') (hBa' : B₃' * ε ≤ a₀v) (hB₃' : 0 ≤ B₃') :
    RetainedVariational.IsBackgroundBase D.toSeqDom hG a₀' B₃' ε (V.toLayer D)
      (U.toConfig.cast D.size_eq_N0) := by
  have base := H.isBackgroundBase hRM hB₃ ha₀ hc₀ hε hεa hεM hV hU
  -- upstream's base as a gauge field
  set X := GField.ofConfig (G := G) (U'.cast D.size_eq_N0.symm)
    ((LatticeKappa.isGField_cast _).2 h'.minimalField.1.1)
  have hXc : X.toConfig.cast D.size_eq_N0 = U' := by
    rw [GField.toConfig_ofConfig, Config.cast_cast, Config.cast_rfl]
  have hU'a := RetainedVariational.retained_regularField_mono hG _ _ hBa' h'.regularField
  have hXmin := H.isMinimal_of_minimalField hRM hB₃ ha₀ hc₀ hε hεa hV hBa
    (hXc ▸ h'.minimalField) (hXc ▸ hU'a)
  -- `U` is a gauge transform of it, so it lies in `𝔘(B'_3ε)`
  obtain ⟨g, hg⟩ := H.isMinimal_orbit V ε hε hεa hV _ _ hXmin hU
  have hXreg : restrict Finset.univ X ∈ regularFields D Finset.univ hG (B₃' * ε) :=
    (restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃' hε) X).2 (hXc ▸ h'.regularField)
  have hUreg : restrict Finset.univ U ∈ regularFields D Finset.univ hG (B₃' * ε) := by
    rw [← hg]
    exact gauge_mem_regularFields hXreg _
  exact base.of_minimalField le_rfl
    ((restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃' hε) U).1 hUreg)
    (RetainedVariational.retained_regularField_mono hG _ _ hBa base.regularField) h'.minimalField
    hU'a

/-! ### The moved configuration as upstream's -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- The transport of a multiple of a `1`-form is the multiple of its transport. -/
theorem _root_.CoreLean.Form1.cast_smul {n n' : ℕ} (h : n = n') (c : ℂ) (A : Form1 N n) :
    Form1.cast h (c • A) = c • Form1.cast h A := by
  subst h
  rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The moved configuration `(e^{iA}U)^w` is upstream's** (`eq:moved-minimiser`): the
configuration of the gauge field `(e^{iA}U)^w`, transported to another lattice of the same size, is
upstream's complex move `AverageHolo.moveC` of the transported configuration by the transported
form, gauge transformed by the transported `w`. -/
theorem GField.cast_toConfig_gauge_move {n n' : ℕ} (h : n = n') (U : GField G n) (A : Form1 N n)
    (hA : ∀ μ x, A μ x ∈ G.lie) (w : Site n → G.carrier) :
    ((U.move A hA).gauge w).toConfig.cast h =
      (AverageHolo.moveC (U.toConfig.cast h) (Form1.cast h A)).gauge
        fun y ↦ (w (y.cast h.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  subst h
  rfl

end CoreLean.WilsonLoop

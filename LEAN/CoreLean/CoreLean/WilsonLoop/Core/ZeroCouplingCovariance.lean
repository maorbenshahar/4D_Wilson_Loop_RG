import CoreLean.WilsonLoop.Core.AverageLatticeSymm
import CoreLean.WilsonLoop.Core.GaussianNormalisationCovariance
import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
import CoreLean.WilsonLoop.Core.PolarisationSymmetry
import CoreLean.WilsonLoop.Core.StepBackgroundCovariance
import CoreLean.WilsonLoop.Core.StepMeanTransports
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.Core.ZeroCouplingStep

/-!
# The symmetries of the function `F_m(B) = log Z^{(n)}(U_{n+1}(e^{iB}))`

The coefficient `b_{n+1}` at zero coupling is the limit of the polarisation coefficients of the
functions `F_m(B) = log Z^{(n)}_{𝕋_m}(U_{n+1}(e^{iB}))` of the unit fields `B` of `T^{(n+1)}`
(`zeroCouplingFunction`, `Core/ZeroCoupling.lean`).  The API of the polarisation reads two
symmetries of `F_m` near `0`: the constant gauge transformations (`polarisation_single_single`:
`Π` is a multiple of the trace form) and the isometries of the torus which preserve `T^{(n+1)}`
(`polarisationCoeff_latticeSymm`: `Π(hb, hb') = Π(b, b')`, Core `prop:polarisation`(ii)).

The constant gauge transformations are proved here.  For `w ∈ G`:

* the data `e^{i Ad_w B}` are the transform of the data `e^{iB}` by the constant `w`
  (`Data.expLayer_adField`);
* the background of a step is covariant under the constant gauge transformations
  (`DomainSeq.stepBackground_gauge_const`, `Core/StepBackgroundCovariance.lean`), so
  `U_{n+1}(e^{i Ad_w B}) = U_{n+1}(e^{iB})^w` (`torusMovedMinimiser_adField`);
* `Z^{(n)}` is gauge invariant at the configurations at which the transports read by the form are
  means (`gaussianNormalisation_gauge`).

The transports at `U_{n+1}(e^{iB})` are means for `B` near `0`
(`eventually_hasMeanTransports_torusUnitData_chainMinimiser`): the point of the step at the data
`e^{iB}` (`ZeroCouplingSetting.chainPoint`) is then in the setting of a step, where
`lem:group-mean` holds at the background (`Core/StepMeanTransports.lean`).

The invariance under the symmetries `h` of `T^{(n+1)}` (`zeroCouplingFunction_comp_latticeSymm`)
is proved as in the proof of Core `prop:polarisation`(ii), `ĥ` being the lift of `h` to the fine
lattice (`CubeGrid.liftSymm`), from

* `U_{n+1}(e^{i hB}) = (ĥ⁻¹U_{n+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`
  (`torusMovedMinimiser_latticeSymm`: the data `e^{i hB}` are the pull-back of `e^{iB}` along
  `h⁻¹`, `Data.expLayer_fieldEquiv`, and the problem of the torus sequence is symmetric,
  `DomainSeq.torus_stepBackgroundField_pullback`, `Core/MinimiserLatticeSymm.lean`);
* `Z^{(n)}(ĥU) = Z^{(n)}(U)` (`gaussianNormalisation_latticeSymm`, owed);

with the gauge invariance of `Z^{(n)}` at `U_{n+1}(e^{i hB})`.  The translations are its special
case (`zeroCouplingFunction_comp_translateBond`).

## Main statements

* `CoreLean.WilsonLoop.Data.expLayer_adField`: `e^{i Ad_w B} = (e^{iB})^w` on a layer `j ≤ k`.
* `CoreLean.WilsonLoop.torusMovedMinimiser_adField`, `ZeroCouplingSetting.chainMinimiser_adField`:
  `U_{n+1}(e^{i Ad_w B}) = U_{n+1}(e^{iB})^w`.
* `CoreLean.WilsonLoop.eventually_hasMeanTransports_torusUnitData_chainMinimiser`: the transports
  read by the form are means at `U_{n+1}(e^{iB})`, for `B` near `0`.
* `CoreLean.WilsonLoop.zeroCouplingFunction_comp_adField`: `F_m ∘ Ad_w = F_m` near `0`.
* `CoreLean.WilsonLoop.LatticeSymm.expChart_fieldEquiv`, `Data.expLayer_fieldEquiv`: `e^{i hB}` is
  the pull-back of `e^{iB}` along `h⁻¹`.
* `CoreLean.WilsonLoop.torusMovedMinimiser_latticeSymm`,
  `ZeroCouplingSetting.chainMinimiser_latticeSymm`: `U_{n+1}(e^{i hB}) = (ĥ⁻¹U_{n+1}(e^{iB}))^u`.
* `CoreLean.WilsonLoop.gaussianNormalisation_latticeSymm` (owed): `Z^{(n)}(ĥU) = Z^{(n)}(U)`.
* `CoreLean.WilsonLoop.zeroCouplingFunction_comp_latticeSymm`: `F_m ∘ h = F_m` near `0` for the
  symmetries `h` of `T^{(n+1)}`, from the owed `gaussianNormalisation_latticeSymm`;
  `zeroCouplingFunction_comp_translateBond`: the translations.

## References

* Core `def:polarisation` and the remark after it ("the terms and the minimiser are covariant
  under constant gauge transformations"), `prop:polarisation`(ii), `lem:problem-covariance`,
  `lem:axial-representative`, `thm:minimiser`(ii), `thm:unit-lattice`(iv);
  [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data `e^{i Ad_w B}` -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- **`e^{i Ad_w B} = (e^{iB})^w`**: on a layer `j ≤ k`, the data of `Ad_w B` are the transform
of the data of `B` by the constant gauge transformation `w` (`LieSpace.expChart_adHom`; the other
layers are trivial, and `w 1 w⁻¹ = 1`).  `Data.gauge` acts on the layers `i ≤ k` only, whence
`j ≤ k`. -/
theorem expLayer_adField {j : ℕ} (hj : j ≤ S.k) (w : G.carrier)
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S) hG j (adField hG _ w B) = (expLayer hG j B).gauge fun _ ↦ w := by
  funext i μ x
  by_cases hi : i ≤ S.k
  · rw [gauge_apply_of_le _ _ hi]
    rcases eq_or_ne i j with rfl | hij
    · simp only [expLayer_eq_ofLayer, ofLayer_same, GField.gauge, adField_apply,
        LieSpace.expChart_adHom]
    · simp [expLayer_eq_ofLayer, hij, GField.gauge]
  · rw [gauge_apply_of_not_le _ _ hi]
    have hij : i ≠ j := by omega
    simp [expLayer_eq_ofLayer, hij]

end Data

/-! ### The data `e^{i hB}` -/

namespace LatticeSymm

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {hG : G.LieInput}

omit [NeZero n] in
/-- **The gauge field `e^{iB}` at an oriented bond** is `e^{iB(b)}`, with the convention
`B(b⁻¹) = -B(b)` (`orientedVal`; `e^{-iX} = (e^{iX})⁻¹`). -/
theorem val_expChart (B : Fin 4 × Site n → LieSpace hG) (b : Bond n) :
    GField.val (fun μ x ↦ LieSpace.expChart (B (μ, x))) b =
      LieSpace.expChart (orientedVal B b) := by
  obtain ⟨x, μ, _ | _⟩ := b
  · rw [GField.val_neg, orientedVal_mk_false, LieSpace.expChart_neg]
  · rw [GField.val_pos, orientedVal_mk_true]

/-- **`e^{i hB}` is the pull-back of `e^{iB}` along `h⁻¹`** (Core, the proof of
`prop:polarisation`(ii): `(rB)(rb) = B(b)` with `B(b⁻¹) = -B(b)`): the pull-back of `e^{i hB}` along
`h` is `e^{iB}`, by `LatticeSymm.orientedVal_fieldEquiv_bond`. -/
theorem expChart_fieldEquiv (h : LatticeSymm n) (B : Fin 4 × Site n → LieSpace hG) :
    (fun μ x ↦ LieSpace.expChart (h.fieldEquiv (LieSpace hG) B (μ, x)) : GField G n) =
      h⁻¹.pullback fun μ x ↦ LieSpace.expChart (B (μ, x)) := by
  have key : h.pullback (fun μ x ↦ LieSpace.expChart (h.fieldEquiv (LieSpace hG) B (μ, x)) :
      GField G n) = fun μ x ↦ LieSpace.expChart (B (μ, x)) := by
    funext μ x
    change GField.val _ (h.bond ⟨x, μ, true⟩) = _
    rw [val_expChart, orientedVal_fieldEquiv_bond, orientedVal_mk_true]
  rw [← key, ← pullback_mul, mul_inv_cancel, pullback_one]

end LatticeSymm

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- **The data `e^{i hB}` on the layer `j` are the pull-back of the data `e^{iB}` along
`h⁻¹`**, for a symmetry `h` of `T^{(j)}` (Core, the proof of `prop:polarisation`(ii);
`LatticeSymm.expChart_fieldEquiv`). -/
theorem expLayer_fieldEquiv {j : ℕ} (h : LatticeSymm (S.cellNum j))
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S) hG j (h.fieldEquiv (LieSpace hG) B) j =
      h⁻¹.pullback (expLayer (S := S) hG j B j) := by
  rw [expLayer_eq_ofLayer, expLayer_eq_ofLayer, ofLayer_same, ofLayer_same,
    LatticeSymm.expChart_fieldEquiv]

end Data

/-! ### The moved minimiser at the trivial base -/

section Moved

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v B₃ : ℝ}
  {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **`U_{n+1}(e^{i Ad_w B}) = U_{n+1}(e^{iB})^w`** (Core, remark after `def:polarisation`): the
moved minimiser at the trivial base on the torus is covariant under the constant gauge
transformations `w ∈ G` (`Data.expLayer_adField`, `DomainSeq.stepBackground_gauge_const`), under
the hypotheses of `thm:minimiser` on the torus. -/
theorem torusMovedMinimiser_adField
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (w : G.carrier) (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    torusMovedMinimiser hr hG S e he R a₀v a₁v n hn (adField hG _ w B) =
      (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B).gauge
        fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  rw [torusMovedMinimiser_eq, torusMovedMinimiser_eq, Data.expLayer_adField hG hn,
    DomainSeq.stepBackground_gauge_const hconn hRM H ha₁]

/-- **`U_{n+1}(e^{i hB})` is the transform of `U_{n+1}(e^{iB})` by `ĥ⁻¹`, up to `𝒢_𝐁`** (Core, the
proof of `prop:polarisation`(ii): "by `lem:average`(iv) for the averages of all orders,
`rU_j(e^{iB})` has the data `e^{irB}`; it is minimal for them, the action and the sets `𝔘(ε₀)` of
the sequence, all of whose domains are the torus, being invariant under `r`; so it is in the orbit
of `U_j(e^{irB})` under `𝒢_𝐁`, by `thm:minimiser`(ii) and the remark after it"): for every symmetry
`h` of `T^{(n+1)}`, lifted to the fine lattice as `ĥ = (S.cells (n + 1)).liftSymm h`,
`x ↦ O x + L^{n+1} t`, there is `u ∈ 𝒢_𝐁` with `U_{n+1}(e^{i hB}) = (ĥ⁻¹ U_{n+1}(e^{iB}))^u`, under
the hypotheses of `thm:minimiser` on the torus.  In the convention of `LatticeSymm.pullback` the
data `e^{i hB}` are the pull-back of `e^{iB}` along `h⁻¹`, and `ĥ⁻¹U` is `b ↦ U(ĥ⁻¹ b)`
(`AverageHolo.act`, `GField.toConfig_pullback`).

The statement is for every `B`, stronger than the source's, which takes `B` near `0`.  It holds
for every `B` because off the data regular with the constant `a^v_1` both sides are the junk value
`1` (`axialMinimiser_of_not_isRegularData`; the transformed data are regular if and only if the
data are), and `MinimalOrbit` gives the minimal orbit at all the data regular with that constant.

The proof is `DomainSeq.torus_stepBackgroundField_pullback` (`Core/MinimiserLatticeSymm.lean`)
for `g = h⁻¹`: the data of `e^{i hB}` on the layer `Γ_{n+1}` are the pull-back of those of `e^{iB}`
along `h⁻¹` (`Data.expLayer_fieldEquiv`), the problem of the torus sequence is symmetric (the
action, the plaquettes, the current, `LatticeSymm.norm_current_pullback`, and the averages,
`fieldAverage_pullback`), and the minimal orbit is unique (`MinimalOrbit`).  The rule of the axial
gauge is not symmetric off the domain of the mean, which is why the statement allows the
transformation `u`. -/
theorem torusMovedMinimiser_latticeSymm
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃)
    (ha₁ : 0 ≤ a₁v) (h : LatticeSymm (S.cellNum (n + 1)))
    (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    ∃ u ∈ (DomainSeq.torus S e he R (n + 1) hn).detGauges G,
      torusMovedMinimiser hr hG S e he R a₀v a₁v n hn (h.fieldEquiv (LieSpace hG) B) =
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h)⁻¹.bond
          (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B)).gauge
          fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨u, hu, e⟩ := DomainSeq.torus_stepBackgroundField_pullback
    (𝔱 := TransportRule.mean S hr hG) hr hconn hRM H ha₁ h⁻¹ (Data.expLayer_fieldEquiv hG h B)
  refine ⟨u, hu, ?_⟩
  -- `rw [← CubeGrid.liftSymm_inv]` fails here: `(S.cells (n + 1)).num` is `S.cellNum (n + 1)`
  -- only up to unfolding
  rw [show ((S.cells (n + 1) hn).liftSymm h)⁻¹ = (S.cells (n + 1) hn).liftSymm h⁻¹ from
    (CubeGrid.liftSymm_inv (S.cells (n + 1) hn) h).symm]
  exact congrArg GField.toConfig e

end Moved

/-! ### `Z^{(n)}` and the symmetries of `T^{(n+1)}` -/

section Normalisation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **`Z^{(n)}` is invariant under the symmetries of `T^{(n+1)}`**
([WL] `eq:gaussian-normalisation`; Core `def:unit-form`, `lem:average`(iv), `def:grid-maps`(iii),
the covariance of the terms in the proof of `prop:polarisation`(ii)): for every symmetry `h` of
`T^{(n+1)}`, lifted to the fine lattice as `ĥ = (S.cells (n + 1)).liftSymm h`,
`Z^{(n)}(ĥU) = Z^{(n)}(U)` at every gauge field `U` with values in `G` at which the transports
read by the form are means.  The torus sequence, its layer `Γ_{n+1} = T^{(n+1)}` and the set
`𝖼(𝕋)` are invariant under `ĥ`, and the averages of all orders `j ≤ n + 1` are symmetric
(`fieldAverage_pullback_refineSymm`).

Owed.  The argument: the data of the form at `ĥU` (`torusUnitData`) are the transport of those at
`U` (the averages `Q'`, `Q`, `𝖢^{(2)}` of the pair, its operators, `C̃`, `h`, `C`, `𝐆^{(2)}` and the
current are covariant under `ĥ`, as under the gauge transformations in
`unitGaussianNormalisation_gauge`), and the change of variables `B ↦ h_*B`, the weighted
permutation of the bonds of `T^{(n)}` with `-Ad_{V(b)}⁻¹` on the reversed bonds
(`PairOn.transport`, Core `def:grid-maps`(iii)), preserves the measures.  The transports at `ĥU`
are means because those at `U` are: the transport of `def:grid-maps`(iii) carries the cone
conditions at the positive bonds to those at the bonds `ĥb`, and the reflections turn some of these
into conditions at reversed bonds, which `HasMeanTransports` must be seen to cover.  The grids
`π^M_j` of the torus sequence do not enter: its domains are `𝕋` or `∅`, and the parameters
`M = L^e` and `R` of upstream's old sequence are read by no definition but `RetainedUnit.oldSeq`,
which copies them (ledger #243). -/
theorem gaussianNormalisation_latticeSymm {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (h : LatticeSymm (S.cellNum (n + 1))) :
    gaussianNormalisation hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U) =
      gaussianNormalisation hG S e he R r n hn U := by
  sorry

end Normalisation

/-! ### The setting -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **`U_{n+1}(e^{i Ad_w B}) = U_{n+1}(e^{iB})^w`** on the tori of the chain which admit the step
(`torusMovedMinimiser_adField`), for a connected `G`: the sequences of the torus fit the numbers
of the setting (`fitsBlock_of_admitsStep`), which gives the minimal orbit of the torus
(`IsMinimalOrbit.minimalOrbit_univ`) and `4L ≤ RM`. -/
theorem chainMinimiser_adField (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (w : G.carrier)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.chainMinimiser n m (adField G.lieInput_of_compactSpace _ w B) =
      (P.chainMinimiser n m B).gauge fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
      le_rfl) := P.fitsBlock_of_admitsStep h _
  exact torusMovedMinimiser_adField hconn
    (le_trans (by omega) (MinimiserConstants.Fits.four_mul_L_le hK))
    (P.isMinimalOrbit.minimalOrbit_univ hK) P.K.a₁v_pos.le w B

/-- **`U_{n+1}(e^{i hB}) = (ĥ⁻¹ U_{n+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`** (Core, the proof of
`prop:polarisation`(ii), `thm:minimiser`(ii)) on the tori of the chain which admit the step, for a
connected `G` (`torusMovedMinimiser_latticeSymm`): the sequences of the torus fit the numbers of
the setting (`fitsBlock_of_admitsStep`). -/
theorem chainMinimiser_latticeSymm
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (h : LatticeSymm ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ∃ u ∈ (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
        le_rfl).detGauges G,
      P.chainMinimiser n m (h.fieldEquiv _ B) =
        (AverageHolo.act (((P.chainScales n m).cells (n + 1) le_rfl).liftSymm h)⁻¹.bond
          (P.chainMinimiser n m B)).gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hK : P.K.Fits (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
      le_rfl) := P.fitsBlock_of_admitsStep hm _
  exact torusMovedMinimiser_latticeSymm hconn
    (le_trans (by omega) (MinimiserConstants.Fits.four_mul_L_le hK))
    (P.isMinimalOrbit.minimalOrbit_univ hK) P.K.a₁v_pos.le h B

end ZeroCouplingSetting

/-! ### The symmetries of `F_m` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
include hconn

/-- **The transports read by the form of the step are means at `U_{n+1}(e^{iB})`, for `B` near
`0`** (Core `def:unit-form`, `lem:moved-transports`(iii), `lem:group-mean` at the background of the
data `e^{iB}`), for every setting, on every torus of the chain which admits the step `n + 1`: the
hypothesis of the gauge invariance of `Z^{(n)}` (`gaussianNormalisation_gauge`).  The data `e^{iB}`
are regular with every constant `ε > 0` for `B` near `0`, so the point of the step at the data
`e^{iB}` (`ZeroCouplingSetting.chainPoint`), with `ε` so small that `4 B₃ ε ≤ a^v_1` and
`2 B₃ ε ≤ α`, is in the setting of a step for `M_c = L^e`
(`ZeroCouplingSetting.eventually_isStepSetting_chainPoint`), where the transports of the pair and
of the blocks of `Γ_{n+1}` are means (the explicit forms of
`DomainSeq.stepBackgroundData_pair_hasMeanTransports_of_le` and
`DomainSeq.hasBlockMeanTransports_stepBackground_of_le`).  The number `α` depends on `r = P.r`;
the neighbourhood of `0` depends on the setting, which is all the statement asks. -/
theorem eventually_hasMeanTransports_torusUnitData_chainMinimiser (P : ZeroCouplingSetting G L)
    {n m : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) :
    ∀ᶠ B in 𝓝 0, (torusUnitData G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.r n le_rfl (P.chainMinimiser n m B)).HasMeanTransports := by
  obtain ⟨α, hα, h⟩ := StepPoint.eventually_smallRegularSteps_iff.1
    ((DomainSeq.stepBackgroundData_pair_hasMeanTransports_of_le hconn P.isLogRadius
      G.lieInput_of_compactSpace L).and
    (DomainSeq.hasBlockMeanTransports_stepBackground_of_le hconn P.isLogRadius
      G.lieInput_of_compactSpace L))
  have hB₃ : 0 < P.K.B₃ := zero_lt_one.trans_le P.K.one_le_B₃
  -- the constant of the regularity of the data
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
  have hε : 0 < ε := lt_min (div_pos P.K.a₁v_pos (by positivity)) (div_pos hα (by positivity))
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : 2 * P.K.B₃ * ε ≤ α := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hLe : L ≤ L ^ P.e := Nat.le_self_pow (by have := P.eM₁_le; have := P.K.two_le_eM₁; omega) L
  filter_upwards [P.eventually_isStepSetting_chainPoint hm le_rfl hε h₄] with B hB
  have hεa : ε ≤ P.K.a₁v := by nlinarith [P.K.one_le_B₃]
  obtain ⟨hpair, hblock⟩ := h (P.chainPoint n m B ε) rfl _ hB hLe hB₃.le hεa h₂
  exact ⟨hpair, hblock _ fun _ hy ↦ ⟨0, by
    rw [DomainSeq.coarse_stepCoordinateSets, Scales.mem_bondsMeeting]
    exact Or.inl (Finset.mem_sdiff.1 ((P.chainPoint n m B ε).D.mem_layer.1 hy)).1⟩⟩

/-- **`F_m` is invariant under the constant gauge transformations** near `0`, in the regime, on
every torus of the chain which admits the step `n + 1`: the hypothesis of
`polarisation_single_single`.  This is the invariance of the function itself, stronger than the
source's statement, which is about its polarisation (Core `def:polarisation`(ii): `Π` is a
multiple of the trace form).  The data `e^{i Ad_w B}` are the transform of `e^{iB}` by the
constant `w`, so `U_{n+1}(e^{i Ad_w B})` is the transform of `U_{n+1}(e^{iB})` by `w`
(`ZeroCouplingSetting.chainMinimiser_adField`), and `Z^{(n)}` is invariant under it where the
transports are means (`gaussianNormalisation_gauge`,
`eventually_hasMeanTransports_torusUnitData_chainMinimiser`). -/
theorem zeroCouplingFunction_comp_adField :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ w : G.carrier,
        P.chainFunction n m ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
          P.chainFunction n m := by
  refine Eventually.of_forall fun P n m hm w ↦ ?_
  filter_upwards [eventually_hasMeanTransports_torusUnitData_chainMinimiser hconn P hm] with B hB
  change Real.log (P.chainNormalisation n m (P.chainMinimiser n m _)) =
    Real.log (P.chainNormalisation n m (P.chainMinimiser n m B))
  rw [P.chainMinimiser_adField hconn hm]
  exact congrArg Real.log (gaussianNormalisation_gauge _ hconn hB fun _ ↦ w.2)

/-- **`F_m` is invariant under the symmetries of `T^{(n+1)}`** near `0`, in the regime, on every
torus of the chain which admits the step `n + 1`: for every isometry `h(x) = O x + t` of the
lattice `T^{(n+1)}` (`LatticeSymm`), `F_m ∘ h = F_m` near `0`, `h` acting on the unit fields by
`LatticeSymm.fieldEquiv`; the hypothesis of `polarisationCoeff_latticeSymm`.  This is the
invariance of the function itself, stronger than the source's statement, which is about its
polarisation (Core `prop:polarisation`(ii): "`Π(rb, rb') = Π(b, b')` for the isometries `r` of
the torus which preserve `T^{(j)}`").  These are the symmetries of `T^{(n+1)}`, lifted to the fine
lattice as `ĥ(x) = O x + L^{n+1} t` (`CubeGrid.liftSymm`): the cells of every scale `j ≤ n + 1`
are centred at the multiples of `L^j` (`L` odd), which the lift preserves (`CubeGrid.refineSymm`).

The proof is the Core's: `U_{n+1}(e^{i hB}) = (ĥ⁻¹U_{n+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`
(`ZeroCouplingSetting.chainMinimiser_latticeSymm`), `Z^{(n)}` is gauge invariant
(`gaussianNormalisation_gauge`, at `U_{n+1}(e^{i hB})`, where the transports are means since `hB`
is near `0`) and invariant under `ĥ⁻¹` (`gaussianNormalisation_latticeSymm`, owed, at
`U_{n+1}(e^{iB})`).  The translations need no independence of `Z^{(n)}` from the placement of
the grids `π^M_j` (ledger #243): the domains of the torus sequence are `𝕋` or `∅`. -/
theorem zeroCouplingFunction_comp_latticeSymm :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ h : LatticeSymm ((P.chainScales n m).cellNum (n + 1)),
          P.chainFunction n m ∘ h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) =ᶠ[𝓝 0]
            P.chainFunction n m := by
  refine Eventually.of_forall fun P n m hm h ↦ ?_
  have hmean := eventually_hasMeanTransports_torusUnitData_chainMinimiser hconn P hm
  have hcont : Tendsto (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)).continuous.tendsto 0
  filter_upwards [hmean, hcont.eventually hmean] with B h₁ h₂
  obtain ⟨u, -, hU⟩ := P.chainMinimiser_latticeSymm hconn hm h B
  change Real.log (P.chainNormalisation n m (P.chainMinimiser n m _)) =
    Real.log (P.chainNormalisation n m (P.chainMinimiser n m B))
  refine congrArg Real.log ?_
  rw [hU] at h₂ ⊢
  have e := gaussianNormalisation_gauge _ hconn h₂ (u := fun x ↦ ((u x : G.carrier) : _)⁻¹)
    fun x ↦ G.carrier.inv_mem (u x).2
  rw [RelativeAverage.gauge_gauge_inv] at e
  refine e.symm.trans ?_
  -- `rw [← CubeGrid.liftSymm_inv]` fails here: `(S.cells (n + 1)).num` is `S.cellNum (n + 1)`
  -- only up to unfolding
  rw [show (((P.chainScales n m).cells (n + 1) le_rfl).liftSymm h)⁻¹ =
      ((P.chainScales n m).cells (n + 1) le_rfl).liftSymm h⁻¹ from
    (CubeGrid.liftSymm_inv ((P.chainScales n m).cells (n + 1) le_rfl) h).symm]
  exact gaussianNormalisation_latticeSymm _ (GField.isGField_toConfig _) h₁ h⁻¹

/-- **`F_m` is invariant under the translations of `T^{(n+1)}`** near `0`, in the regime, on every
torus of the chain which admits the step `n + 1`: the hypothesis of `polarisationCoeff_translate`;
the case of the translations of `zeroCouplingFunction_comp_latticeSymm`
(`LatticeSymm.fieldEquiv_translation`). -/
theorem zeroCouplingFunction_comp_translateBond :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ a : Site ((P.chainScales n m).cellNum (n + 1)),
          P.chainFunction n m ∘ permField _ (translateBond a) 1 =ᶠ[𝓝 0] P.chainFunction n m :=
  (zeroCouplingFunction_comp_latticeSymm hconn).mono fun _ hP n m hm a ↦ by
    simpa only [LatticeSymm.fieldEquiv_translation] using hP n m hm (LatticeSymm.translation a)

end CoreLean.WilsonLoop

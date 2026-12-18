import CoreLean.AverageHoloLogRel
import CoreLean.WilsonLoop.Core.AliasField
import CoreLean.WilsonLoop.Core.CoarsePlaneWave
import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
import CoreLean.WilsonLoop.Core.LevelLiftPolarisation
import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The lift in the Landau gauge to the fine lattice

Supplement `S-lem:level-lift` reads the functionals of the level `0` on the lift
`B_0 = a₀𝓗_k(B)` of a field `B` of `T^{(k)}`, `k = n + 1`, to the fine lattice: the configuration
of the window is `U(B) = e^{ia₀𝓗_k(B)}` in the Landau gauge (`chainLandauConfig`), and
`S-prop:one-loop-window`, Step 2, and `S-prop:bare-from-top`, "The lift", read `-F_0` at `U(B)` as a
function of `B_0`.  Unlike the lift `fineLift` of the minimiser in the axial gauge, this lift
commutes with the translations of `T^{(k)}`, as `U(B)` does (`S-lem:top-taylor`(i)).

Here the lift is `B_0(B) = (1/i) log U(B)`, bond by bond (`ZeroCouplingSetting.landauLift`), the
logarithm of a configuration (`configLog`) being total; for `B` near `0` it is `a₀𝓗_k(B)` and
`e^{iB_0(B)} = U(B)` (`ZeroCouplingSetting.eventually_toConfig_expField_landauLift`).

## Main definitions

* `configLog hG U`: the field `(1/i) log U` of a configuration, projected on `𝔤` bond by bond.
* `ZeroCouplingSetting.landauLift P n m B`: `B_0(B) = (1/i) log U(B)` on the fine lattice.

## Main statements

* `configLog_eq_proj_logRel`: `configLog` is the projection of upstream's `logRel 1`.
* `configLog_one`, `configLog_translate`, `toConfig_expField_configLog`: `log 1 = 0`; the
  logarithm commutes with the translations; `e^{i log U} = U` for `U` with values in `G` near `1`.
* `ZeroCouplingSetting.eventually_landauLift_zero`,
  `ZeroCouplingSetting.eventually_analyticAt_landauLift`: `B_0(0) = 0`, and `B_0` is real analytic
  at `0`.
* `ZeroCouplingSetting.eventually_toConfig_expField_landauLift`: `e^{iB_0(B)} = U(B)` near `0`.
* `ZeroCouplingSetting.eventually_fieldEquiv_translation_landauLift_planeWaveAverage`: at the
  average `P_q B` of `B` over the translations `T_p` of the plane wave of `q`, `B_0(P_q B)` is
  invariant under `T_p` read on the fine lattice.
* `ZeroCouplingSetting.eventually_criticalField_chainLandauConfig`: `U(B)` is critical near `0`.
* `ZeroCouplingSetting.curvaturePairing_fderiv_landauLift_eq_zero`: `DB_0(0)` takes its values
  among the critical fields of `Q_{n+1}`.
* `ZeroCouplingSetting.exists_levelAverage_comp_fderiv_landauLift_eq`: the constraint
  `(L^{n+1} Q_{n+1} - dΛ) ∘ DB_0(0) = id`; **sorried**.
* `ZeroCouplingSetting.fderiv_landauLift_eq_piExtend`: `DB_0(0)` acts on the components alike;
  **sorried**.
* `ZeroCouplingSetting.exists_fderiv_landauLift_eq_piExtend`: **`S-lem:level-lift`(ii)**, the
  derivative `a₀H_k` of the lift on the plane waves, from the three properties above
  (`Scales.exists_piExtend_piScalarPart_planeWaveField`).

## References

* Supplement `S-lem:level-lift`(ii), (iii), `S-lem:alias-summability`, `S-lem:top-taylor`(i),
  `S-prop:one-loop-window` (Step 2), `S-prop:bare-from-top` ("The lift").
* Core `thm:background-field`(ii), `eq:moved-minimiser`.
-/

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The logarithm of a configuration -/

section ConfigLog

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The logarithm of a configuration**, bond by bond: `(1/i) log U_μ(x)` (`LogM`), projected on
`𝔤` (`LieSpace.proj`).  It is total, and for `U` with values in `G` near `1` it is the chart
`LieSpace.logChart` of `U`, so that `e^{i log U} = U` (`toConfig_expField_configLog`). -/
def configLog (U : Config N n) : Fin 4 × Site n → LieSpace hG :=
  fun b ↦ LieSpace.proj hG ((1 / Complex.I : ℂ) • LogM ((U b.1 b.2 : GLN) : Mat))

theorem configLog_apply (U : Config N n) (b : Fin 4 × Site n) :
    configLog hG U b = LieSpace.proj hG ((1 / Complex.I : ℂ) • LogM ((U b.1 b.2 : GLN) : Mat)) :=
  rfl

/-- **The logarithm of a configuration is the projection on `𝔤` of upstream's exponent relative
to `1`** (`RetainedUnit.logRel`). -/
theorem configLog_eq_proj_logRel (U : Config N n) (b : Fin 4 × Site n) :
    configLog hG U b = LieSpace.proj hG (RetainedUnit.logRel 1 U b.1 b.2) := by
  simp [configLog, RetainedUnit.logRel]

/-- `log 1 = 0`. -/
@[simp]
theorem configLog_one : configLog hG (1 : Config N n) = 0 := by
  funext b
  simp [configLog, LogM_one]

/-- **The logarithm commutes with the translations**: `log (θ_t U) = θ_t (log U)` for the
translations of the configurations (`StraightExtension.translate`) and of the fields
(`LatticeSymm.translation`). -/
theorem configLog_translate [NeZero n] (U : Config N n) (t : Site n) :
    configLog hG (StraightExtension.translate U t) =
      (LatticeSymm.translation t).fieldEquiv (LieSpace hG) (configLog hG U) := by
  funext b
  have hs : (translateBond t).symm b = (b.1, b.2 - t) := by
    rw [sub_eq_neg_add]
    rfl
  simp only [LatticeSymm.fieldEquiv_translation, permField_apply, Pi.one_apply, Units.val_one,
    one_smul, hs]
  rfl

/-- **`e^{i log U} = U`** for a configuration with values in `G` within a logarithm radius of `1`
(`LieSpace.logChart_eq_proj_smul_logM`, `LieSpace.expChart_logChart`). -/
theorem toConfig_expField_configLog {r : ℝ} (hr : G.IsLogRadius r) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (h1 : ∀ μ x, ‖((U μ x : GLN) : Mat) - 1‖ ≤ r) :
    (expField hG 1 (configLog hG U)).toConfig = U := by
  funext μ x
  have e := LieSpace.logChart_eq_proj_smul_logM (hG := hG) hr (W := ⟨U μ x, hU μ x⟩) (h1 μ x)
  rw [GField.toConfig_apply, expField_apply, Pi.one_apply, Pi.one_apply, mul_one, configLog_apply]
  change ((LieSpace.expChart (LieSpace.proj hG _) : G.carrier) : GLN) = _
  rw [← e, LieSpace.expChart_logChart hG hr (W := ⟨U μ x, hU μ x⟩) (h1 μ x)]

/-- **The logarithm is real analytic along a real analytic family of configurations at `1`**
(`analyticOnNhd_LogM`). -/
theorem analyticAt_configLog [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N n} {p₀ : E}
    (hU : ∀ μ x, AnalyticAt ℝ (fun p ↦ ((U p μ x : GLN) : Mat)) p₀) (h1 : U p₀ = 1) :
    AnalyticAt ℝ (fun p ↦ configLog hG (U p)) p₀ := by
  refine analyticAt_pi_iff.2 fun b ↦ ?_
  have hL : AnalyticAt ℝ (fun p ↦ (1 / Complex.I : ℂ) • LogM ((U p b.1 b.2 : GLN) : Mat)) p₀ :=
    (((analyticOnNhd_LogM _ (by simp [h1])).const_smul
      (c := (1 / Complex.I : ℂ))).restrictScalars (𝕜 := ℝ)).comp (hU b.1 b.2)
  exact ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp hL

end ConfigLog

/-! ### The lift in the Landau gauge -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The lift in the Landau gauge to the fine lattice** (Supplement `S-lem:level-lift`, the lift
`B_0 = a₀𝓗_k` of the level `0`): `B_0(B) = (1/i) log U(B)` (`configLog`), bond by bond on the fine
lattice of the torus `𝕋_m` of the chain for the step `n + 1`, `U(B) = e^{ia₀𝓗_{n+1}(B)}` the
configuration in the Landau gauge (`chainLandauConfig`). -/
def landauLift (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace :=
  configLog G.lieInput_of_compactSpace (P.chainLandauConfig n m B)

/-- **`B_0(0) = 0`**, in the regime: `U(0) = 1` (`eventually_analyticAt_chainLandauConfig`). -/
theorem eventually_landauLift_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, P.landauLift n m 0 = 0 := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P hP n m
  rw [landauLift, (hP n m).1]
  exact configLog_one _

/-- **`B_0` is real analytic at `0`**, in the regime: `U(B)` is real analytic at `0`, where it is
`1` (`eventually_analyticAt_chainLandauConfig`, `analyticAt_configLog`). -/
theorem eventually_analyticAt_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, AnalyticAt ℝ (P.landauLift n m) 0 := by
  filter_upwards [eventually_analyticAt_chainLandauConfig] with P hP n m
  exact analyticAt_configLog _ (hP n m).2 (hP n m).1

/-- **`e^{iB_0(B)} = U(B)` near `0`**, in the regime, on every torus of the chain which admits the
step `n + 1`: near `0`, `U(B)` has its values in `G` (`eventually_isGField_levelLandauConfig`) and
within the logarithm radius of `1`, being continuous at `0` where it is `1`
(`eventually_analyticAt_chainLandauConfig`; `toConfig_expField_configLog`). -/
theorem eventually_toConfig_expField_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, (expField G.lieInput_of_compactSpace 1 (P.landauLift n m B)).toConfig =
          P.chainLandauConfig n m B := by
  filter_upwards [eventually_analyticAt_chainLandauConfig, eventually_isGField_levelLandauConfig]
    with P hP hG n m hm
  have hr : ∀ μ x, ∀ᶠ B in 𝓝 0,
      ‖((P.chainLandauConfig n m B μ x : GLN) : Mat) - 1‖ ≤ P.r := fun μ x ↦ by
    have hc := ((hP n m).2 μ x).continuousAt.sub (continuousAt_const (y := (1 : Mat)))
    refine hc.norm.eventually (Iic_mem_nhds ?_)
    simpa [(hP n m).1] using P.isLogRadius.pos
  filter_upwards [hG n m hm n le_rfl, eventually_all.2 fun μ ↦ eventually_all.2 (hr μ)] with B hB h1
  exact toConfig_expField_configLog _ P.isLogRadius hB h1

/-- **`IsTopTranslationInvariant` is the invariance under the translation of the fine lattice by
the centre of the cell**: the inverse of the lift of the translation by `a ∈ T^{(n+1)}` is the
translate by the centre of `a` (`CubeGrid.act_liftSymm_translation_inv`), which is the point
`cellCentreHom a` of the fine lattice (`Scales.centre_cellCentreHom`,
`Scales.centre_cells_zero`). -/
theorem isTopTranslationInvariant_iff_translate_cellCentreHom {n m : ℕ}
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))} :
    P.IsTopTranslationInvariant n m U a ↔
      StraightExtension.translate U ((P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
        (P.succ_le_chainScales_k m (Fin.last n)) a) = U := by
  have e := CubeGrid.act_liftSymm_translation_inv
    ((P.chainScales n m).cells (n + 1) (P.succ_le_chainScales_k m (Fin.last n))) a U
  have hc := (P.chainScales n m).centre_cellCentreHom (Nat.zero_le (n + 1))
    (P.succ_le_chainScales_k m (Fin.last n)) a
  rw [Scales.centre_cells_zero] at hc
  have hx : (fun σ ↦ (((P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
      (P.succ_le_chainScales_k m (Fin.last n)) a σ).val : ZMod (P.chainScales n m).size)) =
      (P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
        (P.succ_le_chainScales_k m (Fin.last n)) a :=
    funext fun σ ↦ ZMod.natCast_zmod_val _
  rw [IsTopTranslationInvariant, ← LatticeSymm.act_inv_eq_self_iff, e, ← hc, hx]

/-- **`B_0(P_q B)` is invariant under the translations `T_p` read on the fine lattice**, for `B`
near `0`, in the regime (Supplement `S-lem:top-taylor`(i): `U(P_q B)` is invariant under `T_p`,
`eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`), the logarithm
commuting with the translations (`configLog_translate`). -/
theorem eventually_fieldEquiv_translation_landauLift_planeWaveAverage [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0, ∀ τ ∈ (planeWave q).ker,
        (LatticeSymm.translation ((P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1))
            (P.succ_le_chainScales_k m (Fin.last n)) τ)).fieldEquiv _
          (P.landauLift n m (planeWaveAverage _ q B)) =
          P.landauLift n m (planeWaveAverage _ q B) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hP n m q
  filter_upwards [eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
    (hP n m n le_rfl) q] with B hB τ hτ
  exact (configLog_translate _ _ _).symm.trans
    (congrArg (configLog _) ((P.isTopTranslationInvariant_iff_translate_cellCentreHom).1 (hB τ hτ)))

/-- **The configuration in the Landau gauge is critical** (Core `thm:background-field`(ii): the
Landau-gauge field of the data `e^{iY}` is a Landau critical field, `LandauCriticalField`): in the
regime, on every torus of the chain, `U(B)` read on the fine lattice of the torus sequence is a
critical field of upstream's variational problem (`RetainedVariational.CriticalField`) for `B`
near `0`, the rows of a real field having their values in `𝔤` (`DomainSeq.lieRows_mem_lie`;
`exists_trivialLandauField_spec`). -/
theorem eventually_criticalField_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      RetainedVariational.CriticalField
        (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
          (Nat.succ_le_succ le_rfl)).toSeqDom G.lieInput_of_compactSpace
        ((P.chainLandauConfig n m B).cast (DomainSeq.size_eq_N0 _)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
    (Nat.succ_le_succ le_rfl)
  obtain ⟨⟨-, -, hL⟩, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (n + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (n + 1)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually hL] with B hB
  have hc := (hB fun c ↦ DomainSeq.lieRows_mem_lie _ c).criticalField
  change RetainedVariational.CriticalField _ _
    (((RetainedVariational.trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (n + 1) B)).cast D.size_eq_N0.symm).cast _)
  rw [Config.cast_cast, Config.cast_rfl]
  exact hc

/-- **The derivative of the lift in the Landau gauge takes its values among the critical fields of
the average** (Supplement `S-lem:level-lift`(ii) with `S-lem:alias-summability`(i): `H_k B`
minimises `⟨∂A, ∂A⟩` under `Q_k A = B`): in the regime, on every torus of the chain which admits
the step `n + 1`, `⟨∂ DB_0(0) B, ∂δ⟩ = 0` for every `δ` with `Q_{n+1} δ = 0`.  The configuration
`e^{iB_0(B)} = U(B)` is critical near `0` (`eventually_criticalField_chainLandauConfig`,
`eventually_toConfig_expField_landauLift`), so
`ZeroCouplingSetting.curvaturePairing_fderiv_eq_zero_of_criticalField` applies. -/
theorem curvaturePairing_fderiv_landauLift_eq_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace)
          (δ : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace),
          (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
              ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) δ = 0 →
            curvaturePairing (LieSpace G.lieInput_of_compactSpace)
              (fderiv ℝ (P.landauLift n m) 0 B) δ = 0 := by
  filter_upwards [eventually_analyticAt_landauLift, eventually_landauLift_zero,
    eventually_toConfig_expField_landauLift, eventually_criticalField_chainLandauConfig]
    with P hA h0 hE hC n m hm
  refine P.curvaturePairing_fderiv_eq_zero_of_criticalField (hA n m).differentiableAt (h0 n m) ?_
  filter_upwards [hC n m, hE n m hm] with B hc he
  exact he ▸ hc

/-- **The derivative of the lift in the Landau gauge inverts the average up to a gradient**
(Supplement `S-lem:level-lift`(ii),(iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`,
from `Q_k H_k B = B`): in the regime, on every torus of the chain which admits the step `n + 1`,
there is a linear map `Λ` from the fields of the fine lattice to the `0`-forms of `T^{(n+1)}` with
`(L^{n+1} Q_{n+1} - dΛ) ∘ DB_0(0) = id`.

**Sorried.**  The source: the relative average of the Landau critical field is the constraint of
the data, `X(𝓗(𝔟_Y)) = 𝔟_Y` (`LandauCriticalField.relativeAverage_eq`), whose derivative at `0` is
the identity on the rows up to the remainder, of the second order; the relative average at `1`
is `Q(1)` (`RetainedUnit.relativeAverage`), which reads `Q_{n+1}` on the layers of the torus
sequence.  Equivalently, `M^{n+1}(U(B))` is `e^{iB}` up to a gauge transformation, as for the moved
minimiser (`exists_levelAverage_comp_fderiv_fineLift_eq`). -/
theorem exists_levelAverage_comp_fderiv_landauLift_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∃ Λ : (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
            (Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace),
          ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) •
                (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
                  ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) -
              bondGradient (LieSpace G.lieInput_of_compactSpace) ∘ₗ Λ) ∘ₗ
            (fderiv ℝ (P.landauLift n m) 0).toLinearMap = LinearMap.id := by
  -- planned: differentiate the relative average of the Landau critical field, which reads the
  -- lift through upstream's exponent relative to `1` (`RetainedUnit.logRel`)
  have _ := @configLog_eq_proj_logRel
  sorry

/-- **The derivative of the lift in the Landau gauge acts on the components alike** (Supplement
`S-lem:level-lift`(ii): `DB_0(0) = a₀H_k`, and at the trivial configuration every operator of the
Landau gauge is `A ⊗ id_𝔤`): in the regime, on every torus of the chain which admits the step
`n + 1`, `DB_0(0)` is the extension (`LinearMap.piExtend`) of its scalar part
(`LinearMap.piScalarPart`).

**Sorried.**  Two routes: the operators which define `𝓗` (the Landau gauge, the relative average,
the constraint, the current) commute with the constant gauge transformations, so that by the
uniqueness of the Landau critical field `B_0(Ad_w B) = Ad_w B_0(B)` and, for a simple group,
`fderiv_eq_piExtend` applies (as `exists_trivialLandauField_translate` for the translations); or,
without simplicity, the linearisation at the trivial configuration is `H_k ⊗ id_𝔤`.

For `𝔤 ≠ 0` this is equivalent to the first conjunct of `exists_fderiv_landauLift_eq_piExtend`
(`LinearMap.piScalarPart_piExtend`); the split is genuine, the second conjunct being proved from
the constraint and the criticality. -/
theorem fderiv_landauLift_eq_piExtend [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        (fderiv ℝ (P.landauLift n m) 0).toLinearMap =
          LinearMap.piExtend (LieSpace G.lieInput_of_compactSpace)
            (LinearMap.piScalarPart (fderiv ℝ (P.landauLift n m) 0).toLinearMap) := by
  sorry

/-- **The derivative of the lift in the Landau gauge** (Supplement `S-lem:level-lift`(ii): "the
derivative of `𝓗_k` at `0` is `H_k`", so that `DB_0(0) = a₀H_k`, as in (iii) at `j = 0`; with
`S-lem:alias-summability`(ii) on the plane waves): in the regime, if `𝔤 ≠ 0`, on every torus `𝕋_m`
of the chain which admits the step `n + 1`, the derivative at `0` of the lift acts on the
components alike, `DB_0(0) = A ⊗ id_𝔤` (`LinearMap.piExtend`), and `A`, extended to the complex
fields, maps the plane wave `B = c e^{ip·y}` of every momentum `q ≠ 0` of `T^{(n+1)}` to
`a₀ A_* + dω`: `a₀ = L^{-(n+1)}`, `A_*` the minimiser of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B` on the
fibre of `p` (`Scales.aliasMinimiserField`), and `ω` a complex function of the sites of the fine
lattice.

`A` is the scalar part of `DB_0(0)` (`fderiv_landauLift_eq_piExtend`), and `DB_0(0)` satisfies
the constraint and the criticality of a minimiser (`exists_levelAverage_comp_fderiv_landauLift_eq`,
`curvaturePairing_fderiv_landauLift_eq_zero`), so that
`Scales.exists_piExtend_piScalarPart_planeWaveField` applies.  The hypothesis `𝔤 ≠ 0` is that of
the scalar parts (as for `exists_piExtend_linearFineLift_eq_minimiserField`). -/
theorem exists_fderiv_landauLift_eq_piExtend [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∃ A : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ) →ₗ[ℝ]
            (Fin 4 × Site ((P.chainScales n m).cellNum 0) → ℝ),
          (fderiv ℝ (P.landauLift n m) 0 : _ →ₗ[ℝ] _) =
              LinearMap.piExtend (LieSpace G.lieInput_of_compactSpace) A ∧
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
              ∃ ω : Site ((P.chainScales n m).cellNum 0) → ℂ,
                LinearMap.piExtend ℂ A (planeWaveField q c) =
                  ((((L : ℝ) ^ (n + 1))⁻¹ : ℂ) •
                      (P.chainScales n m).aliasMinimiserField (n + 1) q c :
                    Fin 4 × Site ((P.chainScales n m).cellNum 0) → ℂ) +
                    bondGradient ℂ ω := by
  filter_upwards [fderiv_landauLift_eq_piExtend, exists_levelAverage_comp_fderiv_landauLift_eq,
    curvaturePairing_fderiv_landauLift_eq_zero] with P hpi hQ hcrit n m hm
  obtain ⟨Λ, hΛ⟩ := hQ n m hm
  refine ⟨_, hpi n m hm, fun q hq c ↦ ?_⟩
  exact (P.chainScales n m).exists_piExtend_piScalarPart_planeWaveField _ hΛ (hcrit n m hm) hq c

end ZeroCouplingSetting

end CoreLean.WilsonLoop

import CoreLean.AverageHoloLogRel
import CoreLean.WilsonLoop.Core.AliasField
import CoreLean.WilsonLoop.Core.CoarsePlaneWave
import CoreLean.WilsonLoop.Core.LandauFieldLinear
import CoreLean.WilsonLoop.Core.LandauGaugeUniqueness
import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
import CoreLean.WilsonLoop.Core.LevelLiftPolarisation
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiScalarPartCommute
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
* `configLog_cast`, `configLog_moveC_one_apply`: the logarithm commutes with the transport of the
  sizes, and `log e^{iX} = X` projected on `𝔤` for `‖X‖ < log 2`.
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
* `ZeroCouplingSetting.eventually_fderiv_landauLift_apply`: `DB_0(0) = a₀H ℓ` projected on `𝔤`,
  `H` the derivative of the Landau-gauge field at `0` and `ℓ` the rows on the torus sequence.
* `ZeroCouplingSetting.eventually_smul_levelAverage_fderiv_landauLift`:
  `L^{n+1} Q_{n+1} DB_0(0) = id`, from the linearised constraint `Q(1) H = a_{n+1}^{-1}`
  (`RetainedVariational.IsTrivialLandauFamily.Qseq_oneC_fderiv_apply`).
* `ZeroCouplingSetting.exists_levelAverage_comp_fderiv_landauLift_eq`: the constraint
  `(L^{n+1} Q_{n+1} - dΛ) ∘ DB_0(0) = id`, with `Λ = 0`.
* `ZeroCouplingSetting.fderiv_landauLift_comp`: `DB_0(0)` commutes with the real linear maps of
  `𝔤`, the three properties above and the Landau gauge determining it
  (`DomainSeq.eq_zero_of_inLandauGauge_oneC`).
* `ZeroCouplingSetting.fderiv_landauLift_eq_piExtend`: `DB_0(0)` acts on the components alike.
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

/-- **The logarithm commutes with the transport along an equality of sizes** (`Config.cast`,
`formCast`). -/
theorem configLog_cast {n' : ℕ} (h : n = n') (U : Config N n) :
    configLog hG (U.cast h) = formCast (LieSpace hG) h (configLog hG U) := by
  funext b
  simp only [configLog_apply, formCast_apply, Config.cast_apply_eq]

/-- **`log e^{iX} = X`, projected on `𝔤`**, at a bond where `‖X‖ < log 2` (`LogM_exp`), for the
configuration `e^{iX}` of a form `X` with values in `M_N(ℂ)` (`AverageHolo.moveC`). -/
theorem configLog_moveC_one_apply [NeZero n] (X : Form1 N n) (b : Fin 4 × Site n)
    (hX : ‖X b.1 b.2‖ < Real.log 2) :
    configLog hG (AverageHolo.moveC 1 X) b = LieSpace.proj hG (X b.1 b.2) := by
  have hIX : ‖Complex.I • X b.1 b.2‖ < Real.log 2 := by
    rwa [norm_smul, Complex.norm_I, one_mul]
  rw [configLog_apply, AverageHolo.moveC, Pi.one_apply, Pi.one_apply, mul_one, CoreLean.expU_val,
    LogM_exp hIX, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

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
        (P.chainTorus n m).toSeqDom G.lieInput_of_compactSpace
        ((P.chainLandauConfig n m B).cast (DomainSeq.size_eq_N0 _)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m
  set D := P.chainTorus n m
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

/-- **The derivative of the lift in the Landau gauge is `a₀H`** (Supplement `S-lem:level-lift`(iii)
at `j = 0`: "for `j = 0` it is `a₀H_k`", with (ii): `H_k` is the derivative of `𝓗_k` at `0`): in the
regime, on every torus of the chain, `DB_0(0) B` is at every bond `b` of the fine lattice the
projection on `𝔤` of `a₀ (H ℓB)(b)`, where `ℓB` are the rows of `B` on the torus sequence
(`DomainSeq.layerRows`) and `H = D𝓗(0)` is the derivative of the Landau-gauge field
(`RetainedVariational.trivialLandauField`), read on the fine lattice of the torus sequence.

Near `0` the lift is `B_0(B) = a₀𝓗(ℓB)` projected on `𝔤` bond by bond
(`configLog_moveC_one_apply`, `configLog_cast`), `𝓗` being continuous at `0` where it vanishes. -/
theorem eventually_fderiv_landauLift_apply [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace) (b : Fin 4 × Site (P.chainScales n m).size),
        (fderiv ℝ (P.landauLift n m) 0 B : Fin 4 × Site (P.chainScales n m).size →
            LieSpace G.lieInput_of_compactSpace) b = LieSpace.proj G.lieInput_of_compactSpace
          ((PairConcrete.aC (P.chainTorus n m).toSeqDom •
            fderiv ℂ (RetainedVariational.trivialLandauField (P.chainTorus n m).toSeqDom
                G.lieInput_of_compactSpace) 0
              ((P.chainTorus n m).layerRows G.lieInput_of_compactSpace (n + 1) B) :
              Form1 N (SequenceAverages.N0 (P.chainTorus n m).toSeqDom))
            b.1 (b.2.cast (P.chainTorus n m).size_eq_N0)) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m B b
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set φ := RetainedVariational.trivialLandauField D.toSeqDom G.lieInput_of_compactSpace
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  -- the projection on `𝔤` of the forms of the fine lattice of the torus sequence
  let Ψ : Form1 N (SequenceAverages.N0 D.toSeqDom) →L[ℝ]
      (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) :=
    ContinuousLinearMap.pi fun b ↦ (LieSpace.projL G.lieInput_of_compactSpace).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site (SequenceAverages.N0 D.toSeqDom) ↦
          Mat) (b.2.cast h)).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 D.toSeqDom) → Mat) b.1))
  -- `a₀𝓗` along the rows of `B`
  have hg : HasFDerivAt (fun B ↦ PairConcrete.aC D.toSeqDom • φ (ℓ B))
      (PairConcrete.aC D.toSeqDom • ((fderiv ℂ φ 0).restrictScalars ℝ ∘L ℓ)) 0 := by
    have h1 := hφ.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact (HasFDerivAt.comp 0 (by rw [map_zero]; exact h1) (ℓ.hasFDerivAt (x := 0))).const_smul
      (PairConcrete.aC D.toSeqDom)
  have hg0 : Tendsto (fun B ↦ PairConcrete.aC D.toSeqDom • φ (ℓ B)) (𝓝 0) (𝓝 0) := by
    simpa [hφ.2.1] using hg.continuousAt.tendsto
  -- near `0` the lift is `a₀𝓗` projected on `𝔤`
  have hev : P.landauLift n m =ᶠ[𝓝 0] fun B ↦ Ψ (PairConcrete.aC D.toSeqDom • φ (ℓ B)) := by
    filter_upwards [hg0.eventually (Metric.ball_mem_nhds 0 (Real.log_pos one_lt_two))] with B hB
    funext b
    have hU : RetainedVariational.trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace (ℓ B) =
        AverageHolo.moveC 1 (PairConcrete.aC D.toSeqDom • φ (ℓ B)) := by
      rw [RetainedVariational.trivialLandauConfig, RelativeAverage.oneC_eq_one]
    refine (congrFun (configLog_cast G.lieInput_of_compactSpace h.symm
      (RetainedVariational.trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace (ℓ B)))
        b).trans ?_
    exact (congrArg (fun U ↦ configLog G.lieInput_of_compactSpace U (b.1, b.2.cast h)) hU).trans
      (configLog_moveC_one_apply _ _ (b.1, b.2.cast h)
        (((norm_le_pi_norm (_ : Site _ → Mat) _).trans (norm_le_pi_norm _ b.1)).trans_lt
          (mem_ball_zero_iff.1 hB)))
  rw [((Ψ.hasFDerivAt.comp 0 hg).congr_of_eventuallyEq hev).fderiv]
  rfl

/-- **The derivative of the lift in the Landau gauge inverts the average** (Supplement
`S-lem:level-lift`(ii), (iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`, and
`DB_0(0) = a₀H_{n+1}`): in the regime, on every torus of the chain,
`L^{n+1} Q_{n+1} DB_0(0) B = B` for every field `B` of `T^{(n+1)}`.

`DB_0(0) = a₀H` projected on `𝔤` (`eventually_fderiv_landauLift_apply`), and
`Q(1) H B = a_{n+1}^{-1} B` on the bonds of the single layer
(`RetainedVariational.IsTrivialLandauFamily.Qseq_oneC_fderiv_apply`), where `Q(1)` reads `Q_{n+1}`
(`DomainSeq.Qseq_oneC_eq_levelAverage`), with `a₀/a_{n+1} = L^{-(n+1)}`; the projection on `𝔤`
commutes with `Q_{n+1}` (`Scales.comp_levelAverage`).  Unlike the lift of the minimiser in the
axial gauge, no gradient appears. -/
theorem eventually_smul_levelAverage_fderiv_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace,
        (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) •
            (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
              ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
              (fderiv ℝ (P.landauLift n m) 0 B) = B := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩,
    eventually_fderiv_landauLift_apply] with P hMc hd n m B
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set φ := RetainedVariational.trivialLandauField D.toSeqDom G.lieInput_of_compactSpace
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  funext b
  -- `Q(1)` reads `Q_{n+1}` at the bond `c` of `b`
  have hk : n + 1 ≤ (P.chainScales n m).k := P.succ_le_chainScales_k m (Fin.last n)
  set Y := PairConcrete.aC D.toSeqDom • fderiv ℂ φ 0 (ℓ B)
  let A : Fin 4 × Site (P.chainScales n m).size → Mat := fun b ↦ Y b.1 (b.2.cast h)
  have hb : b ∈ D.layerBonds (n + 1) hk := DomainSeq.mem_torus_layerBonds.2 rfl
  set c := D.toLBond hk b hb
  have hA : (fun μ x ↦ A (μ, x.cast D.size_eq_N0.symm)) = Y := by
    funext μ x
    exact congrArg (Y μ) (Site.cast_cast_symm h x)
  have hℓc : ℓ B c = LieSpace.val (B b) := by
    change D.layerRows _ (n + 1) B c = _
    rw [DomainSeq.layerRows_apply, D.lieRows_toLBond _ hk b hb, Pi.single_eq_same]
  have hQ := D.Qseq_oneC_eq_levelAverage A c
  rw [hA, D.lbondSite_toLBond, map_smul, Pi.smul_apply,
    hφ.Qseq_oneC_fderiv_apply ℓ (fun _ c ↦ D.lieRows_mem_lie _ c)
      (fun _ c c' hlt ↦ absurd hlt (by
        have h₁ := DomainSeq.scale_torus c
        have h₂ := DomainSeq.scale_torus c'
        omega))
      B c, hℓc] at hQ
  have hAv : (P.chainScales n m).levelAverage Mat (n + 1) (hk.trans (Nat.le_add_left _ _)) A b =
      PairConcrete.aC D.toSeqDom • ((c.ac : ℝ) : ℂ)⁻¹ • LieSpace.val (B b) :=
    hQ.symm
  -- `a₀ / a_{n+1} = L^{-(n+1)}`
  have hL : ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  have hs : PairConcrete.aC D.toSeqDom • ((c.ac : ℝ) : ℂ)⁻¹ • LieSpace.val (B b) =
      ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ)⁻¹) • LieSpace.val (B b) := by
    rw [smul_smul, ← Complex.coe_smul]
    congr 1
    have ha : ((SequenceAverages.a0 D.toSeqDom : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos D.toSeqDom).ne'
    have hL' : ((P.chainScales n m).L : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (P.chainScales n m).L_pos.ne'
    change ((SequenceAverages.a0 D.toSeqDom : ℝ) : ℂ) *
      (((((P.chainScales n m).L : ℝ) ^ (n + 1) * SequenceAverages.a0 D.toSeqDom : ℝ)) : ℂ)⁻¹ = _
    push_cast
    field_simp
  have e := congrFun (Scales.comp_levelAverage (LieSpace.proj G.lieInput_of_compactSpace)
    (hk.trans (Nat.le_add_left _ _)) A) b
  have hDB : fderiv ℝ (P.landauLift n m) 0 B = LieSpace.proj G.lieInput_of_compactSpace ∘ A :=
    funext (hd n m B)
  rw [Pi.smul_apply, hDB, ← e, Function.comp_apply, hAv, hs, map_smul, LieSpace.proj_val, smul_smul,
    mul_inv_cancel₀ hL, one_smul]

/-- **The derivative of the lift in the Landau gauge inverts the average up to a gradient**
(Supplement `S-lem:level-lift`(ii),(iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`,
from `Q_k H_k B = B`): in the regime, on every torus of the chain which admits the step `n + 1`,
there is a linear map `Λ` from the fields of the fine lattice to the `0`-forms of `T^{(n+1)}` with
`(L^{n+1} Q_{n+1} - dΛ) ∘ DB_0(0) = id`.  This is the form of the constraint of the fine lift of
the moved minimiser (`exists_levelAverage_comp_fderiv_fineLift_eq`), which
`Scales.exists_piExtend_piScalarPart_planeWaveField` reads; for the lift in the Landau gauge
`Λ = 0` (`eventually_smul_levelAverage_fderiv_landauLift`). -/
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
  filter_upwards [eventually_smul_levelAverage_fderiv_landauLift] with P hP n m _
  refine ⟨0, LinearMap.ext fun B ↦ ?_⟩
  simp only [LinearMap.comp_zero, sub_zero, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ContinuousLinearMap.coe_coe]
  exact hP n m B

/-- **The derivative of the lift in the Landau gauge commutes with the real linear maps of `𝔤`**
(Supplement `S-lem:level-lift`(ii): at the trivial configuration every operator of the Landau
gauge is `A ⊗ id_𝔤`): in the regime, on every torus of the chain which admits the step `n + 1`,
`DB_0(0)(φ ∘ B) = φ ∘ DB_0(0)B` for every real linear map `φ` of `𝔤` and every field `B` of
`T^{(n+1)}`.  No simplicity of `G` is used.

The difference `X = DB_0(0)(φ ∘ B) - φ ∘ DB_0(0)B` satisfies the three conditions of
`DomainSeq.eq_zero_of_inLandauGauge_oneC`, each of which acts on the components alike:
`Q_{n+1}X = 0` (`eventually_smul_levelAverage_fderiv_landauLift`, `Scales.comp_levelAverage`);
`⟨∂X, ∂δ⟩ = 0` for `Q_{n+1}δ = 0` (`curvaturePairing_fderiv_landauLift_eq_zero`, with the
adjoint of `φ`, `curvaturePairing_comp_left`); and the Landau gauge of `1`, `DB_0(0)B` being
`a₀H ℓB` (`eventually_fderiv_landauLift_apply`) with values in `𝔤`
(`RetainedVariational.IsTrivialLandauFamily.fderiv_mem_lie`) in the Landau gauge
(`RetainedVariational.IsTrivialLandauFamily.inLandauGauge_fderiv`), which the real linear maps of
`𝔤` preserve (`RetainedGauge.InLandauGauge.oneC_comp_lie`). -/
theorem fderiv_landauLift_comp [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (φ : LieSpace G.lieInput_of_compactSpace →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
          (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          fderiv ℝ (P.landauLift n m) 0 (fun b ↦ φ (B b)) =
            fun b ↦ φ ((fderiv ℝ (P.landauLift n m) 0 B :
              Fin 4 × Site ((P.chainScales n m).cellNum 0) →
                LieSpace G.lieInput_of_compactSpace) b) := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩,
    eventually_fderiv_landauLift_apply, eventually_smul_levelAverage_fderiv_landauLift,
    curvaturePairing_fderiv_landauLift_eq_zero] with P hMc hd hQ hcrit n m hm φ B
  set D := P.chainTorus n m
  obtain ⟨hφ, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have hk : n + 1 ≤ (P.chainScales n m).k := P.succ_le_chainScales_k m (Fin.last n)
  have hk' : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    hk.trans (Nat.le_add_left _ _)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  -- `DB_0(0)` with values in the fields of the fine lattice `T^{(0)}` of the torus
  let T : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) :=
    (fderiv ℝ (P.landauLift n m) 0).toLinearMap
  set Q := (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1) hk'
  have hcrit' : ∀ B' δ, Q δ = 0 → curvaturePairing _ (T B') δ = 0 := hcrit n m hm
  -- `Q_{n+1} DB_0(0) = L^{-(n+1)}`
  have hL : (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')
  have hQT : ∀ B', Q (T B') = ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ))⁻¹ • B' := fun B' ↦ by
    have e : (((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) • Q (T B') = B' := hQ n m B'
    conv_rhs => rw [← e]
    rw [smul_smul, inv_mul_cancel₀ hL, one_smul]
  have hQφ : ∀ (ψ : LieSpace G.lieInput_of_compactSpace →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
      A, Q (fun b ↦ ψ (A b)) = fun b ↦ ψ (Q A b) := fun ψ A ↦
    (Scales.comp_levelAverage ψ hk' A).symm
  -- `DB_0(0)B' = a₀ H ℓB'` with values in `𝔤`
  set Y : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) → Form1 N (SequenceAverages.N0 D.toSeqDom) :=
    fun B' ↦ PairConcrete.aC D.toSeqDom •
      fderiv ℂ (RetainedVariational.trivialLandauField D.toSeqDom G.lieInput_of_compactSpace) 0
        (ℓ B')
  have hYl : ∀ B' μ x, Y B' μ x ∈ G.lie := fun B' μ x ↦
    G.smul_mem_lie (hφ.fderiv_mem_lie ℓ (fun _ c ↦ D.lieRows_mem_lie _ c) B' μ x) _
  have hYL : ∀ B', RetainedGauge.InLandauGauge D.toSeqDom G.lieInput_of_compactSpace Set.univ
      RelativeAverage.oneC (Y B') := fun B' ↦
    (hφ.inLandauGauge_fderiv ℓ (fun _ c ↦ D.lieRows_mem_lie _ c) B').smul _
  have hTY : ∀ B' μ (x : Site (SequenceAverages.N0 D.toSeqDom)),
      LieSpace.val (T B' (μ, x.cast h.symm)) = Y B' μ x := fun B' μ x ↦ by
    refine (congrArg LieSpace.val (hd n m B' (μ, x.cast h.symm))).trans ?_
    rw [Site.cast_cast_symm, LieSpace.proj_eq_mk (hYl B' μ x), LieSpace.val_mk]
  -- the difference vanishes
  suffices hX : T (fun b ↦ φ (B b)) - (fun b ↦ φ (T B b)) = 0 from sub_eq_zero.1 hX
  refine DomainSeq.eq_zero_of_inLandauGauge_oneC (e := P.e) (he := Scales.le_mT_torusChain)
    (R := P.R) hk ?_ (fun δ hδ ↦ ?_) ?_
  · -- the constraint
    rw [map_sub, hQT, hQφ, hQT]
    funext b
    simp
  · -- the criticality, with the adjoint of `φ`
    have hδ' : Q (fun b ↦ LinearMap.adjoint φ (δ b)) = 0 := by
      rw [hQφ, hδ]
      exact funext fun _ ↦ map_zero _
    rw [LinearMap.map_sub₂, hcrit' _ δ hδ, curvaturePairing_comp_left, hcrit' _ _ hδ', sub_zero]
  · -- the Landau gauge of `1`
    have e : (fun μ (x : Site (SequenceAverages.N0 D.toSeqDom)) ↦ LieSpace.val
        ((T (fun b ↦ φ (B b)) - fun b ↦ φ (T B b)) (μ, x.cast h.symm))) =
        Y (fun b ↦ φ (B b)) - fun μ x ↦ LieSpace.val (φ (LieSpace.proj _ (Y B μ x))) := by
      funext μ x
      simp only [Pi.sub_apply, map_sub, hTY]
      rw [← hTY B μ x, LieSpace.proj_val]
    rw [e]
    exact (hYL _).sub ((hYL B).oneC_comp_lie φ (hYl B))

/-- **The derivative of the lift in the Landau gauge acts on the components alike** (Supplement
`S-lem:level-lift`(ii): `DB_0(0) = a₀H_k`, and at the trivial configuration every operator of the
Landau gauge is `A ⊗ id_𝔤`): in the regime, on every torus of the chain which admits the step
`n + 1`, `DB_0(0)` is the extension (`LinearMap.piExtend`) of its scalar part
(`LinearMap.piScalarPart`).  It commutes with every real linear map of `𝔤` applied to the values
(`fderiv_landauLift_comp`), so `LinearMap.eq_piExtend_piScalarPart_of_forall_comp` applies; no
simplicity of `G` is used.

For `𝔤 ≠ 0` this is equivalent to the first conjunct of `exists_fderiv_landauLift_eq_piExtend`
(`LinearMap.piScalarPart_piExtend`). -/
theorem fderiv_landauLift_eq_piExtend [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        (fderiv ℝ (P.landauLift n m) 0).toLinearMap =
          LinearMap.piExtend (LieSpace G.lieInput_of_compactSpace)
            (LinearMap.piScalarPart (fderiv ℝ (P.landauLift n m) 0).toLinearMap) := by
  filter_upwards [fderiv_landauLift_comp] with P hP n m hm
  exact LinearMap.eq_piExtend_piScalarPart_of_forall_comp fun φ B ↦ hP n m hm φ B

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

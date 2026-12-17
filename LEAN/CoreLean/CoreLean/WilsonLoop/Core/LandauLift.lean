import CoreLean.WilsonLoop.Core.AliasField
import CoreLean.WilsonLoop.Core.CoarsePlaneWave
import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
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

* `configLog_one`, `configLog_translate`, `toConfig_expField_configLog`: `log 1 = 0`; the
  logarithm commutes with the translations; `e^{i log U} = U` for `U` with values in `G` near `1`.
* `ZeroCouplingSetting.eventually_landauLift_zero`,
  `ZeroCouplingSetting.eventually_analyticAt_landauLift`: `B_0(0) = 0`, and `B_0` is real analytic
  at `0`.
* `ZeroCouplingSetting.eventually_toConfig_expField_landauLift`: `e^{iB_0(B)} = U(B)` near `0`.
* `ZeroCouplingSetting.eventually_fieldEquiv_translation_landauLift_planeWaveAverage`: at the
  average `P_q B` of `B` over the translations `T_p` of the plane wave of `q`, `B_0(P_q B)` is
  invariant under `T_p` read on the fine lattice.
* `ZeroCouplingSetting.exists_fderiv_landauLift_eq_piExtend`: **`S-lem:level-lift`(ii)**, the
  derivative `a₀H_k` of the lift on the plane waves; **sorried**.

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

/-- **The derivative of the lift in the Landau gauge** (Supplement `S-lem:level-lift`(ii): "the
derivative of `𝓗_k` at `0` is `H_k`", so that `DB_0(0) = a₀H_k`, as in (iii) at `j = 0`; with
`S-lem:alias-summability`(ii) on the plane waves): in the regime, on every torus `𝕋_m` of the
chain which admits the step `n + 1`, the derivative at `0` of the lift acts on the components
alike, `DB_0(0) = A ⊗ id_𝔤` (`LinearMap.piExtend`), and `A`, extended to the complex fields, maps
the plane wave `B = c e^{ip·y}` of every momentum `q ≠ 0` of `T^{(n+1)}` to `a₀ A_* + dω`:
`a₀ = L^{-(n+1)}`, `A_*` the minimiser of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B` on the fibre of `p`
(`Scales.aliasMinimiserField`), and `ω` a complex function of the sites of the fine lattice.

**Sorried.**  The source: `𝓗_k` is the Landau critical field of the data `e^{iB}`
(Core `thm:background-field`(ii)), and its derivative at the trivial data is the linear Landau
field `H_k B`, the minimiser of `⟨∂A, ∂A⟩` under `Q_k A = B` in the Landau gauge, which acts on the
components alike, the operators at the trivial configuration doing so; two such minimisers differ
by a gradient.  The analogue for the lift of the minimiser in the axial gauge is
`exists_piExtend_linearFineLift_planeWaveField`, proved from the criticality of the minimiser
(`curvaturePairing_fderiv_fineLift_eq_zero`).  Not yet in the library: the covariance of
`chainLandauConfig` under the constant gauge transformations (which would give the action on the
components, `fderiv_eq_piExtend`) and the criticality of `𝓗_k` along its derivative. -/
theorem exists_fderiv_landauLift_eq_piExtend [ConnectedSpace G.carrier] :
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
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop

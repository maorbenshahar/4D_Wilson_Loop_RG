import CoreLean.WilsonLoop.Core.BareFibreIntegrand
import CoreLean.WilsonLoop.Core.ConfigLog
import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
import CoreLean.WilsonLoop.Core.LevelCosetCovariance
import CoreLean.WilsonLoop.Core.LevelCosetOperators
import CoreLean.WilsonLoop.Core.LevelLinearSetting
import CoreLean.WilsonLoop.Core.TowerChart
import CoreLean.WilsonLoop.Core.VertexCalculusSmul
import CoreLean.WilsonLoop.Core.VertexChainRule

/-!
# The logarithmic coordinates of the averaged configurations of the levels

Supplement `S-prop:top-level` (d) ("The coarse terms": the coefficients `B_{k,1}`, `B_{k,2}` of the
logarithm of the configuration `V = M^k(U(τ))`), `S-lem:top-taylor` (i), `S-sec:symbols`
("The operators", "Symbols"); Core `lem:average`, `def:differences`.

At the level `j ≤ n + 1` of the chain for the step `n + 1`, the coarse gauge action
`D̄_j(U) = D_{M^j(U)}` is the covariant derivative of the lattice `T^{(j)}` at the averaged
configuration `M^j(U)` (`chainLevelConfig`) and at the spacing `a_j = L^j`.  The covariant
derivative scales as `a⁻¹` in the spacing (`covariantDerivative_ofReal`), so
`D̄_j(U) = L^{-j} D_{M^j(U)}(1)` (`chainLevelGaugeAction_eq_smul`), a constant times the covariant
derivative at the spacing `1`, the bond-local stencil `z ↦ D_{e^{iz}}` of the lattice `T^{(j)}` read
at the logarithm `z = Φ_j(B)` of `M^j(U(B))`.

Along the configuration `U(B)` in the Landau gauge of the top level of the chain, the logarithmic
coordinates `Φ_j(B) = (1/i) log M^j(U(B))` (`chainLevelLogField`, `configLog`) are real analytic at
`0` with `Φ_j(0) = 0` (`analyticAt_chainLevelLogField`, `chainLevelLogField_zero`), give
`M^j(U(B)) = e^{iΦ_j(B)}` near `0` (`eventually_chainLevelConfig_eq_expField`), and are equivariant
under the translations of the top lattice (`eventually_isEquivariantNear_chainLevelLogField`), the
averages commuting with the translations (Core `lem:average`(iv), `Mpow_translate`).  At the level
`0` they are the coordinates `Φ = chainLogField` of the fine lattice
(`Core/LandauLogCoordinates.lean`).

The values on a cell of the Taylor coefficients of `Φ_{j+1}` have symbols
(`eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField_succ`, **sorried**, the analogue
for the levels above the fine lattice of the statement
`eventually_exists_hasTaylorCellSymbolsAlong_chainLogField` for `Φ`), and then the vertices of
every family `B ↦ A(M^j(U(B)))` whose bare family `z ↦ A(e^{iz})` on `T^{(j)}` has symbols at the
Bloch waves of the top lattice have symbols, by the chain rule
(`hasVertexSymbolsAlong_chainLevelConfigFamily`).

## Main definitions

* `ZeroCouplingSetting.chainLevelConfig P n m U j`: the averaged configuration `M^j(U)` of the
  level `j` of the chain.
* `ZeroCouplingSetting.chainLevelLogField P n m j B`: `Φ_j(B) = (1/i) log M^j(U(B))`.

## Main statements

* `covariantDerivative_ofReal`: `D_U` at the real spacing `a` is `a⁻¹ D_U` at the spacing `1`.
* `ZeroCouplingSetting.chainLevelGaugeAction_eq_smul`: `D̄_j(U) = L^{-j} D_{M^j(U)}(1)`.
* `ZeroCouplingSetting.analyticAt_chainLevelLogField`,
  `ZeroCouplingSetting.chainLevelLogField_zero`: `Φ_j` is real analytic at `0`, where it vanishes.
* `ZeroCouplingSetting.eventually_chainLevelConfig_eq_expField`: `M^j(U(B)) = e^{iΦ_j(B)}`.
* `ZeroCouplingSetting.eventually_isEquivariantNear_chainLevelLogField`: `Φ_j` is equivariant.
* `ZeroCouplingSetting.eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField_succ`: the
  values on a cell of the Taylor coefficients of `Φ_{j+1}` have symbols (**sorried**).
* `ZeroCouplingSetting.eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField_succ`: the
  Taylor coefficients of `Φ_{j+1}` have symbols.
* `ZeroCouplingSetting.hasVertexSymbolsAlong_chainLevelConfigFamily`: the vertices of
  `B ↦ A(M^j(U(B)))`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (d), `S-lem:top-taylor` (i),
  `S-sec:symbols`; Core `lem:average`, `def:differences`, `lem:logarithm`.
-/

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The covariant derivative at the spacing of a level -/

section Scaling

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The covariant derivative scales as the inverse of the spacing** (Core `def:differences`:
`(D_U λ)_μ(x) = a⁻¹(Ad(U_μ(x)) λ(x + e_μ) - λ(x))`): at a real spacing `a`, `D_U` is `a⁻¹` times
the covariant derivative at the spacing `1`. -/
theorem covariantDerivative_ofReal {n : ℕ} [NeZero n] (a : ℝ) (U : Config N n) :
    covariantDerivative hG (a : ℂ) U = a⁻¹ • covariantDerivative hG 1 U := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [covariantDerivative, LieSpace.compressForm01L2, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.restrictScalars_apply, ← map_smul]
  congr 1
  funext μ x
  simp [SequenceOperators.D0L, D0, Dfw, ← Complex.coe_smul]

/-- **The coarse gauge action of the level `j` is `L^{-j}` times the covariant derivative at the
spacing `1`** (Supplement `S-eq:linear-setting`, `S-sec:symbols`; `covariantDerivative_ofReal`):
`D̄_j(U) = a_j⁻¹ D_{M^j(U)}(1)`, `a_j = L^j`, `L = 2h + 1`. -/
theorem levelGaugeAction_eq_smul [NeZero N] (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) (j : ℕ) :
    levelGaugeAction hG h m k inN log U j =
      (((2 * h + 1 : ℕ) : ℝ) ^ j)⁻¹ • covariantDerivative hG 1 (Mpow h m k inN log U j) := by
  rw [levelGaugeAction, ← covariantDerivative_ofReal]
  push_cast
  rfl

end Scaling

namespace ZeroCouplingSetting

attribute [local instance] AddAction.prodSnd

open scoped TowerAction

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The averaged configurations of the levels -/

/-- **The averaged configuration `M^j(U)` of the level `j` of the chain** (Core `def:average`,
`lem:average`; Supplement `S-sec:symbols`, `S-prop:top-level`: the data `V = M^k(U)` of the level
`k`): the iterated average `Mpow` of the fine configuration read on `T^{(0)}`, with the averages of
the setting (`Average.InBall P.r`, `Average.logU`).  The coarse gauge action `D̄_j` of the level is
the covariant derivative at `M^j(U)` (`chainLevelGaugeAction_eq_smul`). -/
abbrev chainLevelConfig (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Config N (P.levelSize n m j) :=
  Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
    (Average.InBall P.r) Average.logU (P.towerConfig n m U) j

/-- **`D̄_j(U) = L^{-j} D_{M^j(U)}(1)`** on the chain (`levelGaugeAction_eq_smul`): the coarse gauge
action of the level `j` is `L^{-j}` times the covariant derivative of `T^{(j)}` at the spacing `1`
at the averaged configuration. -/
theorem chainLevelGaugeAction_eq_smul (n m : ℕ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    P.chainLevelGaugeAction n m U j =
      ((L : ℝ) ^ j)⁻¹ • covariantDerivative G.lieInput_of_compactSpace 1
        (P.chainLevelConfig n m U j) := by
  rw [chainLevelGaugeAction, levelGaugeAction_eq_smul,
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, P.chainScales_L]

/-! ### The logarithmic coordinates -/

/-- **The logarithmic coordinates of the averaged configuration of the level `j`** (Supplement
`S-prop:top-level` (d): the logarithm of the configuration `V = M^k(U(τ))`, with the coefficients
`B_{k,1}`, `B_{k,2}` of `S-lem:top-taylor` (i)): `Φ_j(B) = (1/i) log M^j(U(B))` on the bonds of
`T^{(j)}`, projected onto `𝔤` (`configLog`), `U(B)` the configuration in the Landau gauge of the top
level (`chainLandauConfig`).  At the level `0` it is `chainLogField`
(`chainLevelLogField_zero_eq`, `Core/LandauLogCoordinates.lean`). -/
def chainLevelLogField (n m j : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site (P.levelSize n m j) → LieSpace G.lieInput_of_compactSpace :=
  configLog G.lieInput_of_compactSpace (P.chainLevelConfig n m (P.chainLandauConfig n m B) j)

/-- **`M^j(U(0)) = 1`** where `U(0) = 1` (`Mpow_inBall_one`). -/
theorem chainLevelConfig_one {n m j : ℕ} (hj : j ≤ n + 1) :
    P.chainLevelConfig n m 1 j = 1 := by
  rw [chainLevelConfig, towerConfig, Config.cast_one, Mpow_inBall_one (P.le_chainScales_k m hj)]

/-- **`Φ_j(0) = 0`**, where `U(0) = 1` (`chainLevelConfig_one`, `configLog_one`). -/
theorem chainLevelLogField_zero {n m j : ℕ} (hj : j ≤ n + 1) (h1 : P.chainLandauConfig n m 0 = 1) :
    P.chainLevelLogField n m j 0 = 0 := by
  rw [chainLevelLogField, h1, P.chainLevelConfig_one hj, configLog_one]

/-- **`M^j(U(B))` is real analytic at `0`** where `U(B)` is, with `U(0) = 1` (Core
`lem:average-domain`(ii); `analyticAt_Mpow_inBall_apply_of_eq_one`). -/
theorem analyticAt_chainLevelConfig_apply {n m j : ℕ} (hj : j ≤ n + 1)
    (h1 : P.chainLandauConfig n m 0 = 1)
    (hA : ∀ σ w, AnalyticAt ℝ (fun B ↦ ((P.chainLandauConfig n m B σ w : GLN) : Mat)) 0)
    (κ : Fin 4) (y : Site (P.levelSize n m j)) :
    AnalyticAt ℝ (fun B ↦ ((P.chainLevelConfig n m (P.chainLandauConfig n m B) j κ y : GLN) :
      Mat)) 0 :=
  Config.analyticAt_comp_of_forall_analyticAt
    (F := fun V ↦ ((Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k (Average.InBall P.r) Average.logU V j κ y : GLN) : Mat))
    (fun _ _ hV hV₀ ↦ analyticAt_Mpow_inBall_apply_of_eq_one P.isLogRadius.pos
      P.isLogRadius.lt_one.le hV (hV₀.trans (by rw [h1, towerConfig, Config.cast_one]))
      (P.le_chainScales_k m hj) κ y)
    (P.analyticAt_towerConfig_apply hA)

/-- **`Φ_j` is real analytic at `0`** (Core `lem:logarithm`, `lem:average-domain`(ii)): `M^j(U(B))`
is real analytic at `0`, where it is `1` (`analyticAt_chainLevelConfig_apply`,
`analyticAt_configLog`). -/
theorem analyticAt_chainLevelLogField {n m j : ℕ} (hj : j ≤ n + 1)
    (h1 : P.chainLandauConfig n m 0 = 1)
    (hA : ∀ σ w, AnalyticAt ℝ (fun B ↦ ((P.chainLandauConfig n m B σ w : GLN) : Mat)) 0) :
    AnalyticAt ℝ (P.chainLevelLogField n m j) 0 :=
  analyticAt_configLog _ (P.analyticAt_chainLevelConfig_apply hj h1 hA)
    (by rw [h1, P.chainLevelConfig_one hj])

/-- **`M^j(U(B)) = e^{iΦ_j(B)}` near `B = 0`** (Supplement `S-prop:top-level` (d), the logarithm
of `V = M^k(U(τ))`): in the regime, for every step `n + 1` and level `j ≤ n + 1`, on the tori of
the chain of large side (those which admit the step), near `B = 0` the averaged configuration has
its values in `G` (`eventually_isGField_levelLandauConfig`, `isGField_Mpow_inBall`) near `1`
(`eventually_tendsto_Mpow_chainLandauConfig`), where the logarithm inverts the exponential chart
(`toConfig_expField_configLog`). -/
theorem eventually_chainLevelConfig_eq_expField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j, j ≤ n + 1 → ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0,
      P.chainLevelConfig n m (P.chainLandauConfig n m B) j =
        (expField G.lieInput_of_compactSpace 1 (P.chainLevelLogField n m j B)).toConfig := by
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  filter_upwards [eventually_isGField_levelLandauConfig, eventually_tendsto_Mpow_chainLandauConfig]
    with P hGf hM n j hj
  filter_upwards [Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
    (h3 := P.three_le_L) (n := n) (e := P.e)] with m hm
  have hnear : ∀ᶠ B in 𝓝 0, ∀ μ x,
      ‖((P.chainLevelConfig n m (P.chainLandauConfig n m B) j μ x : GLN) : Mat) - 1‖ ≤ r := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    have hc : Continuous fun V : Config N (P.levelSize n m j) ↦ ((V μ x : GLN) : Mat) :=
      Units.continuous_val.comp ((continuous_apply x).comp (continuous_apply μ))
    have h := (((hc.tendsto 1).comp (hM n m j hj)).sub_const (1 : Mat)).norm
    simp only [Function.comp_def, Pi.one_apply, Units.val_one, sub_self, norm_zero] at h
    exact h.eventually (Iic_mem_nhds hr.pos)
  filter_upwards [hGf n m hm n le_rfl, hnear] with B hBG hBr
  exact (toConfig_expField_configLog _ hr (isGField_Mpow_inBall P.isLogRadius
    (P.le_chainScales_k m hj) ((LatticeKappa.isGField_cast _).2 hBG)) hBr).symm

/-- **`Φ_j` is equivariant under the translations of the top lattice** (Supplement
`S-lem:top-taylor` (i): `B_k(τB)` commutes with the translations of `T^{(k)}`, the averages doing
so, Core `lem:average`(iv)): in the regime, for every step, every torus of the chain and every
level `j ≤ n + 1`, near `B = 0` the logarithm of the averaged configuration of the translated field
is the translated logarithm, the translations acting on `T^{(j)}` through `towerTranslationHom`
(`eventually_chainLandauConfig_translation`, `towerConfig_translate_fineTranslationHom`,
`MultiscaleAverages.Mpow_translate`, `up_towerTranslationHom`). -/
theorem eventually_isEquivariantNear_chainLevelLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      (translation ℝ (LieSpace G.lieInput_of_compactSpace) (Site ((P.chainScales n m).cellNum
          (n + 1))) (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsEquivariantNear
        (translation ℝ (LieSpace G.lieInput_of_compactSpace)
          (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m j)))
        (P.chainLevelLogField n m j) 0 := by
  filter_upwards [eventually_chainLandauConfig_translation] with P hP n m j hj g
  filter_upwards [hP n m g] with B hB
  funext c
  rw [translation_apply]
  simp only [chainLevelLogField, chainLevelConfig]
  rw [hB, ← map_neg, towerConfig_translate_fineTranslationHom,
    Mpow_translate _ _ _ _ _ (P.le_chainScales_k m hj)
      (fun i ↦ P.towerTranslationHom n m i (-g.toAdd))
      (fun i hi ↦ P.up_towerTranslationHom (by omega) _) _ j le_rfl]
  simp only [configLog_apply, StraightExtension.translate, map_neg, sub_neg_eq_add, add_comm c.2]
  rfl

/-! ### The Taylor coefficients -/

/-- **The values on a cell of the Taylor coefficients of `Φ_{j+1}` have symbols** (Supplement
`S-lem:top-taylor` (i): `B_k(τB)` is holomorphic and commutes with the translations of `T^{(k)}`,
its coefficient of first order is `B_{k,1} = Q_kH_kB - dΛ_kB`; `S-prop:top-level` (d);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and level `j + 1 ≤ n + 1`, there
are functions `φ₁(p)`, `φ₁'(p)`, `φ₂(p)` of the momentum such that on the tori of the chain of large
side the values on the cells of the top lattice of the derivatives of `Φ_{j+1}` at `0` at the plane
wave `e_ν ψ_q ⊗ X` and at its conjugate, and of the second derivative at the pair, are `φ₁`, `φ₁'`,
`φ₂` at the momentum of `q ≠ 0` (`HasTaylorCellSymbolsAlong`).  The analogue at the levels above the
fine lattice of `eventually_exists_hasTaylorCellSymbolsAlong_chainLogField`.

**Sorried.**  The planned proof: near `0`, `Φ_{j+1} = F_{j+1} ∘ Φ` with
`F_{j+1}(z) = (1/i) log M^{j+1}(e^{iz})`, the logarithmic coordinates of the averages of the
configurations `e^{iz}` of the fine lattice, a translation-equivariant analytic map with
`F_{j+1}(0) = 0` (`chainLevelLogField_zero`); by the chain rule for Taylor coefficients the
coefficients of `Φ_{j+1}` are `DF_{j+1}(0)` at those of `Φ` and `D²F_{j+1}(0)` at the pairs of the
coefficients of first order, plus `DF_{j+1}(0)` at the coefficient of second order of `Φ`.  At the
trivial background `DF_{j+1}(0)` is the linearised average `Q_{j+1}` of the straight averages over
the centred blocks (Supplement `S-sec:symbols` (iii); the term `-dΛ` of `B_{k,1}` coming from the
site factors of the relative averages), and `D²F_{j+1}(0)` is local; both are finite compositions
of translation-covariant local maps, whose fibres at the Bloch waves are trigonometric polynomials
in the momenta.  Not yet in the library: the symbols of the derivatives of the averages at the
trivial background on the Bloch waves, and the chain rule for the symbols of Taylor coefficients
of composites (a Taylor analogue of `HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`), with
which this statement follows from `eventually_exists_hasTaylorSymbolsAlong_chainLogField`. -/
theorem eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField_succ
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j + 1 ≤ n + 1,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ),
        HasTaylorCellSymbolsAlong atTop (fun m ↦ P.towerBondChart n m (j + 1) hj)
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m (j + 1)) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (fun m ↦ P.chainLevelLogField n m (j + 1)) φ₁ φ₁' φ₂ := by
  sorry

/-- **The Taylor coefficients of `Φ_{j+1}` have symbols** (Supplement `S-lem:top-taylor` (i)): the
coefficients at the plane waves are Bloch waves, `Φ_{j+1}` being equivariant
(`eventually_isEquivariantNear_chainLevelLogField`, `HasTaylorSymbolsAlong.of_isEquivariantNear`),
and their values on a cell have symbols
(`eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField_succ`). -/
theorem eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField_succ
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j + 1 ≤ n + 1,
      ∃ (φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ)
        (φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
          Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ),
        HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m (j + 1) hj)
          (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m (j + 1)) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (fun m ↦ P.chainLevelLogField n m (j + 1)) φ₁ φ₁' φ₂ := by
  filter_upwards [eventually_exists_hasTaylorCellSymbolsAlong_chainLevelLogField_succ,
    eventually_isEquivariantNear_chainLevelLogField] with P hT he n j hj
  obtain ⟨φ₁, φ₁', φ₂, h⟩ := hT n j hj
  exact ⟨φ₁, φ₁', φ₂, HasTaylorSymbolsAlong.of_isEquivariantNear (fun _ _ _ ↦ rfl)
    (fun m ↦ he n m (j + 1) hj) h⟩

/-! ### The vertices of the families along `M^j(U(B))` -/

/-- **The vertices of a family of the lattice of the level `j` along `M^j(U(B))` have symbols**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`, `S-lem:top-taylor`,
`S-prop:top-level` (d)): if the Taylor coefficients of `Φ_j` have symbols,
`M^j(U(B)) = e^{iΦ_j(B)}` near `0` on the large tori, `U(0) = 1` and `U(B)` is real analytic at `0`,
then for every family `A` of maps of the configurations of `T^{(j)}` whose bare family
`z ↦ A(e^{iz})` is of class `C²` at `0` and has symbols at the Bloch waves of the top lattice
(`HasBlochVertexSymbolsAlong`), the vertices of `B ↦ A(M^j(U(B))) = A(e^{iΦ_j(B)})` have the
symbols of the chain rule (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`).  At the level
`0` this is `hasVertexSymbolsAlong_chainConfigFamily`. -/
theorem hasVertexSymbolsAlong_chainLevelConfigFamily {n j : ℕ} (hj : j ≤ n + 1)
    {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ}
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace G.lieInput_of_compactSpace →
      Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ}
    (hT : HasTaylorSymbolsAlong atTop (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) (fun m ↦ P.chainLevelLogField n m j)
      φ₁ φ₁' φ₂)
    (hid : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, P.chainLevelConfig n m (P.chainLandauConfig n m B) j =
      (expField G.lieInput_of_compactSpace 1 (P.chainLevelLogField n m j B)).toConfig)
    (h1 : ∀ m, P.chainLandauConfig n m 0 = 1)
    (han : ∀ m σ w, AnalyticAt ℝ (fun B ↦ ((P.chainLandauConfig n m B σ w : GLN) : Mat)) 0)
    {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [Module.Finite ℂ ((D → V') →ₗ[ℂ] (D' → W'))] {Y Y' V W : ℕ → Type*}
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℝ (V m)]
    [∀ m, FiniteDimensional ℝ (V m)] [∀ m, NormedAddCommGroup (W m)]
    [∀ m, InnerProductSpace ℝ (W m)]
    {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {e : ∀ m, RealForm (V m) (Y m → V')} {e' : ∀ m, RealForm (W m) (Y' m → W')}
    {A : ∀ m, Config N (P.levelSize n m j) → V m →ₗ[ℝ] W m}
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ] (D → V') →ₗ[ℂ] (D' → W')}
    (hS : HasBlochVertexSymbolsAlong atTop c c' (fun m ↦ P.towerBondChart n m j hj)
      e e' (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (A m)) g₁ g₁' g₁₀ g₂)
    (hS₂ : ∀ m, ContDiffAt ℝ 2 (bareMapFamily G.lieInput_of_compactSpace (A m)) 0) :
    HasVertexSymbolsAlong atTop c c' e e'
      (fun m _ ↦ configFamily (P.chainLandauConfig n m) fun U ↦ A m (P.chainLevelConfig n m U j))
      (fun p' p ν X ↦ g₁ p' p (φ₁ p ν X)) (fun p' p μ X ↦ g₁' p' p (φ₁' p μ X))
      (fun p' p μ ν X ↦ g₂ p' p (φ₁' p μ X) (φ₁ p ν X) + g₁₀ p' (φ₂ p μ ν X)) :=
  hS.hasVertexSymbolsAlong_comp hT
    (by
      filter_upwards [hid] with m hm _
      filter_upwards [hm] with B hB
      simp only [configFamily, bareMapFamily, hB])
    (Eventually.of_forall fun m _ ↦ hS₂ m)
    (Eventually.of_forall fun m ↦ (P.analyticAt_chainLevelLogField hj (h1 m) (han m)).contDiffAt)
    (Eventually.of_forall fun m ↦ P.chainLevelLogField_zero hj (h1 m))

end ZeroCouplingSetting

end CoreLean.WilsonLoop

import CoreLean.WilsonLoop.Core.ExpFieldChart
import CoreLean.WilsonLoop.Core.LevelLandauConfig

/-!
# The configuration of a level in the Landau gauge along the gauge transformations of the level

The configuration `U^L_{j+1}(B) = e^{ia₀𝓗(𝔟_B)}` in the Landau gauge of the data `e^{iB}` of the
level `j + 1` (`ZeroCouplingSetting.levelLandauConfig`) at the field `B'' = log((e^{iB'})^g)` of
the data transformed by a gauge transformation `g` of the level is a gauge transform of
`U^L_{j+1}(B')` by a gauge transformation of the fine lattice with values in `G` (Core
`lem:problem-covariance`, `thm:minimiser`(ii)), for `(B', g)` near `(0, 1)`.  This file states
that, with the facts on the transformed data which the covariance of
`eventually_levelLandauConfig_logField_gauge` reads: the field `log((e^{iB'})^g)` tends to `0`
as `(B', g)` tends to `(0, 1)`, it is invariant under the translations which fix `B'` and `g`,
and `U^L_{j+1}(B)` tends to `1` with `B`.

## Main statements

* `CoreLean.WilsonLoop.GField.continuous_gauge`: `(V, g) ↦ V^g` is continuous.
* `CoreLean.WilsonLoop.tendsto_logField_expField_gauge`: `log((e^{iB'})^g) → 0` as
  `(B', g) → (0, 1)`.
* `CoreLean.WilsonLoop.logField_expField_gauge_add`: `log((e^{iB'})^g)` is invariant under the
  translations which fix `B'` and `g`.
* `CoreLean.WilsonLoop.eventually_tendsto_levelLandauConfig_apply`: `U^L_{j+1}(B) → 1` as
  `B → 0`, on every bond.
* `CoreLean.WilsonLoop.eventually_exists_levelLandauConfig_logField_gauge_eq_gauge`:
  `U^L_{j+1}(log((e^{iB'})^g)) = U^L_{j+1}(B')^u` for a gauge transformation `u` with values in
  `G`, for `(B', g)` near `(0, 1)` (**sorried**).

## References

* Core `lem:problem-covariance`, `thm:minimiser`(ii), `lem:axial-representative`,
  `thm:background-field`(ii).
* Supplement `S-prop:current-total` ("The lift").
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The field of the transformed data -/

section TransformedData

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The gauge transformation `(V, g) ↦ V^g` of the gauge fields with values in `G` is
continuous** in the field and the transformation together. -/
theorem GField.continuous_gauge :
    Continuous fun p : GField G n × (Site n → G.carrier) ↦ p.1.gauge p.2 :=
  continuous_pi fun μ ↦ continuous_pi fun x ↦
    (((continuous_apply x).comp continuous_snd).mul
      ((continuous_apply x).comp ((continuous_apply μ).comp continuous_fst))).mul
      ((continuous_apply (x + unit n μ)).comp continuous_snd).inv

/-- **The field of the transformed data tends to `0`**: `log((e^{iB'})^g) → 0` as
`(B', g) → (0, 1)`, the gauge transformation and the charts being continuous
(`GField.continuous_gauge`, `continuous_expField`, `continuousAt_logField`). -/
theorem tendsto_logField_expField_gauge :
    Tendsto (fun x : (Fin 4 × Site n → LieSpace hG) × (Site n → G.carrier) ↦
        logField hG 1 ((expField hG 1 x.1).gauge x.2)) (𝓝 (0, 1)) (𝓝 0) := by
  have h₁ : (expField hG (1 : GField G n) 0).gauge 1 = 1 := by
    funext μ x
    simp [GField.gauge]
  have hc : ContinuousAt (fun x : (Fin 4 × Site n → LieSpace hG) × (Site n → G.carrier) ↦
      (expField hG 1 x.1).gauge x.2) (0, 1) :=
    (GField.continuous_gauge.comp
      (((continuous_expField hG 1).comp continuous_fst).prodMk continuous_snd)).continuousAt
  simpa [Function.comp_def, logField_self] using
    ((continuousAt_logField hG (1 : GField G n)).comp_of_eq hc h₁).tendsto

/-- **The field of the transformed data is invariant under the translations which fix the data**:
if `B'` and `g` are invariant under the translation by `s`, so is `log((e^{iB'})^g)`. -/
theorem logField_expField_gauge_add {A : Fin 4 × Site n → LieSpace hG} {g : Site n → G.carrier}
    {s : Site n} (hA : ∀ c : Fin 4 × Site n, A (c.1, c.2 + s) = A c) (hg : ∀ y, g (y + s) = g y)
    (c : Fin 4 × Site n) :
    logField hG 1 ((expField hG 1 A).gauge g) (c.1, c.2 + s) =
      logField hG 1 ((expField hG 1 A).gauge g) c := by
  simp only [logField_apply, GField.gauge, expField_apply, Pi.one_apply, hg, hA, Prod.mk.eta]
  rw [add_right_comm, hg]

end TransformedData

/-! ### The configuration of a level near `0` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **`U^L_{j+1}(B)` tends to `1` with `B`**, on every bond, in the regime, on every torus of the
chain and at every level `j + 1 ≤ n + 1`: the Landau-gauge field of the rows is holomorphic at `0`
with the value `0` (`exists_trivialLandauField_spec`), the configuration `e^{ia₀𝓗}` is holomorphic
in `𝓗` (`RelativeAverage.moveC_analyticAt`), and the rows of `B` tend to `0` with `B`. -/
theorem eventually_tendsto_levelLandauConfig_apply [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n) (μ : Fin 4)
      (z : Site (P.chainScales n m).size),
      Tendsto (fun B ↦ ((P.levelLandauConfig n m j hj B μ z : GLN) : Mat)) (𝓝 0) (𝓝 1) := by
  obtain ⟨Mc, _, _, hspec⟩ := exists_trivialLandauField_spec G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m j hj μ z
  set D := P.levelTorus n m j hj
  obtain ⟨⟨han, h0, -⟩, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (j + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (j + 1)).continuous.tendsto' 0 0 (map_zero _)
  have hY : ContinuousAt (fun Y ↦ ((trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace Y μ
      (z.cast D.size_eq_N0) : GLN) : Mat)) 0 :=
    ((RelativeAverage.moveC_analyticAt _ _ μ _).comp
      (han.const_smul (c := PairConcrete.aC D.toSeqDom))).continuousAt
  have h1 : ((trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace 0 μ
      (z.cast D.size_eq_N0) : GLN) : Mat) = 1 := by
    simp [trivialLandauConfig, h0, AverageHolo.moveC_zero, RelativeAverage.oneC_eq_one]
  have hY' := hY.tendsto
  rw [h1] at hY'
  exact (hY'.comp ht).congr fun B ↦ by
    simp only [Function.comp_apply, ZeroCouplingSetting.levelLandauConfig, Config.cast_apply_eq]
    rfl

/-- **The configuration of a level at the field of the transformed data is a gauge transform of
the configuration at the field** (Core `lem:problem-covariance`, `thm:minimiser`(ii),
`lem:axial-representative`; Supplement `S-prop:current-total`, "The lift"): in the regime, on every
torus of the chain which admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, for a field
`B'` of the level near `0` and a gauge transformation `g` of the level near the identity,
`U^L_{j+1}(log((e^{iB'})^g)) = U^L_{j+1}(B')^u` for a gauge transformation `u` of the fine lattice
with values in `G`.

**Sorried.**  The planned proof: `U^L_{j+1}(B)` is a transform by a gauge transformation with
values in `G` of the moved minimiser `U_{j+1}(e^{iB})`
(`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`), at `B = B'` and at
`B = log((e^{iB'})^g)`, which tends to `0` (`tendsto_logField_expField_gauge`).  The lift
`ĝ(x) = g(y)` of `g` to the fine lattice, constant on the block `B^{j+1}(y)` of every site `y` of
the level, preserves the axial gauge (`DomainSeq.IsAxialGauge.gauge`: it takes the same value at
the centres of the chain of every fine site) and carries the data `e^{iB'}` of the level to
`(e^{iB'})^g = e^{i log((e^{iB'})^g)}` (`expField_logField`); so the minimiser of the transformed
data is the transform by `ĝ` of the minimiser of `e^{iB'}`
(`DomainSeq.stepBackgroundField_gauge`, Core `lem:problem-covariance` with `thm:minimiser`(ii)). -/
theorem eventually_exists_levelLandauConfig_logField_gauge_eq_gauge [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ (j : ℕ) (hj : j ≤ n),
        ∀ᶠ x in 𝓝 ((0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          (1 : Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier)),
          ∃ u : Site (P.chainScales n m).size → GLN, (∀ z, u z ∈ G.carrier) ∧
            P.levelLandauConfig n m j hj
                (logField G.lieInput_of_compactSpace 1
                  ((expField G.lieInput_of_compactSpace 1 x.1).gauge x.2)) =
              (P.levelLandauConfig n m j hj x.1).gauge u := by
  sorry

end CoreLean.WilsonLoop

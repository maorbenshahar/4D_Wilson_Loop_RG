import CoreLean.WilsonLoop.Core.CompressedDrazinAnalytic
import CoreLean.WilsonLoop.Core.LevelCurrents
import CoreLean.WilsonLoop.Core.LevelLandauInvertible
import CoreLean.WilsonLoop.Core.LevelStepTranslation

/-!
# The operator of the step on the Bloch cosets is real analytic near `(U, j) = (1, 0)`

Supplement `S-sec:symbols` ("Cosets") and `S-prop:current-terms`(c).  On the torus `𝕋_m` of the
chain for the step `n + 1`, at the level `j ≤ n`, the operator `Γ^{(j)}(U, c) = C^* Δ^{(j)}(U, c) C`
of the form of the step with the current `c` (`UnitFormData.stepGamma`) is, on the Bloch block
`X_𝒪` of a coset `𝒪 ≠ ℤp`, a real analytic function of the fields and of the currents invariant
under the translations `T_p`, near `(U, c) = (1, 0)`: "On a nonzero fibre at `U = 1`, `D` and `D̄`
are injective … The spaces are finite-dimensional, a `T_p`-invariant background preserves them,
and the operators are real-analytic functions of the link variables".

This file states that analyticity once, along continuous linear families of fields and currents
(`eventually_analyticAt_levelStepGamma_chainLandauConfig`, **sorried**), and reads off
its two uses:

* at the current `0`, the blocks of `Γ^{(j)}(U(B), 0)` on the cosets `𝒪 ≠ ℤp` are real analytic at
  `B = 0` (`eventually_analyticAt_blochBlockMap_stepGamma_zero_levelUnitData_chainLandauConfig`),
  which gives their positive definiteness near `B = 0`;
* with an invariant current, the blocks of `Γ^{(j)}(U(B), c)` are real analytic in `(B, c)` at `0`
  (`eventually_analyticAt_blochBlockMap_levelStepGamma_windowConfig`), which gives the
  analyticity of `𝓕_𝒪(U(B), c)` (`S-prop:current-terms`(c)).

The analyticity is that of the composites of compressed Drazin inverses on the subspaces which the
operators of the step preserve near `U = 1` (`AnalyticAtMapsTo.cdrazin`,
`AnalyticAtMapsTo.hdrazin`): on the block of a coset `𝒪 ≠ ℤp`, the compressed operators are
injective at `U = 1`, so that their Drazin inverses are there the inverses of analytic families of
invertible blocks.

## Main statements

* `ZeroCouplingSetting.eventually_analyticAt_levelStepGamma_chainLandauConfig`:
  **`Γ^{(j)}(U(ℓ x), κ x)` is real analytic in `x` at `0` on the block of a coset `𝒪 ≠ ℤp`**,
  for continuous linear families `ℓ` of fields and `κ` of currents invariant under `T_p`; sorried.
* `ZeroCouplingSetting.eventually_analyticAt_blochBlockMap_levelStepGamma_windowConfig`:
  the blocks of `Γ^{(j)}(U(B), c)` are real analytic in `(B, c)` at `0` along the invariant
  currents.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(c).
* Core `def:landau-operators`(iv), `def:unit-form`.
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **`Γ^{(j)}(U(ℓ x), κ x)` is real analytic in `x` at `0` on the block of a coset `𝒪 ≠ ℤp`**
(Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are injective
… The spaces are finite-dimensional, a `T_p`-invariant background preserves them, and the
operators are real-analytic functions of the link variables"; `S-prop:current-terms`(c): "On
`X_𝒪`, `𝓕` is real-analytic in `(t, j)` near `(0, 0)`"), in the regime, on every torus of the
chain which admits the step `n + 1`: for continuous linear maps `ℓ` into the fields of `T^{(n+1)}`
and `κ` into the currents of the level `j ≤ n`, a finite group `H` acting on `T^{(n+1)}` by the
translations `θ` and a character `ψ₀` of `H` whose kernel `T_p` fixes every `ℓ x` and every
`κ x`, and every block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, the operator `Γ^{(j)}(U(ℓ x), κ x)`
(`levelStepGamma`) applied to a
vector of the block on `O` is real analytic in `x` at `0`, the translations of the level being
`ψ_j ∘ θ` (`levelTranslationHom`) on the star bonds and `levelFineTranslationHom ∘ θ` on the
currents.

**Proof sketch (not formalised).**  `U(ℓ x)` is real analytic in `x`, `1` at `0`
(`eventually_analyticAt_chainLandauConfig`), and invariant under the lifts of `T_p`
(`eventually_act_levelLandauConfig_eq_self`); the current `κ x` is linear in `x` and invariant
under `T_p`.  So the operators of the step at `(U(ℓ x), κ x)` commute with `T_p`
(`stepG1_levelUnitData_commute`, `stepH1_levelUnitData_eq_arrowCongr`,
`blockOperatorOf_stepG1_levelUnitData_commute`, from the transport of the pairs along the
translations at every configuration, `transport_torusUnitData_translate`), and so does `Γ^{(j)}`
(`levelStepGamma_commute_starRep`, the first step of the proof below); they preserve the blocks of
the complex characters of `𝒪`, which are finite-dimensional.  On these blocks:
the operators `D`, `Q`, `h`, `R`, `X(U, c)` are real analytic in `x` (`X` is linear in the
current); `D(U(ℓ x))` is injective near `0`
(`eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig`), so that the compressed
Drazin inverse in the gauge parameter `φ = (D^* D)ᴰ D^*` is analytic (`AnalyticAtMapsTo.cdrazin`);
the global inverses in `R` are inverses of operators invertible at `U = 1`; and at `x = 0` the
compressions of `G₁(1, 0)⁻¹ = G(1)⁻¹` and of `Q G(1) Q^*` are injective on the blocks, both being
positive definite, so that `G₁ = Π (Π G₁⁻¹ Π + 1 - Π)ᴰ` and the operator `hdrazin` of the block
operator are analytic on the blocks (`AnalyticAtMapsTo.cdrazin`, `AnalyticAtMapsTo.hdrazin`).
`Γ` is then a sum of composites of analytic families which preserve the blocks
(`AnalyticAtMapsTo.comp`, `AnalyticAtMapsTo.add`), read on the real block of `O` through the form
of `Γ` (`UnitFormData.inner_starGammaOf_toLp`). -/
theorem eventually_analyticAt_levelStepGamma_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace))
        {H : Type*} [AddCommGroup H] [Fintype H]
        (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
        (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
          ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j (hj : j ≤ n) (κ : F →L[ℝ] P.LevelCurrents n m j hj),
            (∀ x, ∀ y ∈ ψ₀.ker, ∀ μ z,
              (κ x).ofLp (μ, P.levelFineTranslationHom n m j hj (θ y) + z) = (κ x).ofLp (μ, z)) →
            ∀ v : PiLp 2 (fun _ : (P.levelSets n m j hj).starBonds ↦
                LieSpace G.lieInput_of_compactSpace),
              v ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                ((P.levelTranslationHom n m j).comp θ)
                (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O →
            AnalyticAt ℝ (fun x ↦
              P.levelStepGamma n m j hj (P.chainLandauConfig n m (ℓ x)) (κ x) v) 0 := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self, eventually_isGField_levelLandauConfig,
    eventually_isRealRegime_levelUnitData_chainLandauConfig]
    with P hP hPG hPR n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O _ j hj κ hκ v _
  -- near `0`, `Γ^{(j)}(U(ℓ x), κ x)` commutes with the translations of `T_p`, so it preserves the
  -- Bloch blocks (`IsKerIntertwining.mem_blochBlock`)
  have _hint : ∀ᶠ x in 𝓝 (0 : F),
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        ((P.levelTranslationHom n m j).comp θ)
          (LieSpace G.lieInput_of_compactSpace)).IsKerIntertwining
        ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
          ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)) ψ₀
        (P.levelStepGamma n m j hj (P.chainLandauConfig n m (ℓ x)) (κ x)) := by
    have h0 : Tendsto ℓ (𝓝 0) (𝓝 0) := by simpa using ℓ.continuous.tendsto 0
    filter_upwards [h0.eventually (hP n m n le_rfl), h0.eventually (hPG n m hm n le_rfl),
      h0.eventually (hPR n m hm ⟨j, Nat.lt_succ_of_le hj⟩)] with x hx hxG hxR
    refine isKerIntertwining_iff_commute.2 fun y hy ↦ ?_
    exact levelStepGamma_commute_starRep hj hxG hxR (hx (θ y) (hℓ x y hy))
      (LieSpace.translateForm_valForm1L2_eq_self (hκ x y hy)) _ rfl
  have _ := @eventually_analyticAt_chainLandauConfig
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  have _ := @eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig.{0}
  have _ := @AnalyticAtMapsTo.cdrazin.{0, 0, 0}
  have _ := @AnalyticAtMapsTo.hdrazin.{0, 0, 0, 0}
  sorry

/-- **The blocks of `Γ^{(j)}(U(B), c)` on a coset `𝒪 ≠ ℤp` are real analytic in `(B, c)` at `0`
along the currents invariant under `T_p`** (Supplement `S-prop:current-terms`(c): "On `X_𝒪`, `𝓕`
is real-analytic in `(t, j)` near `(0, 0)`"), in the regime, on every torus of the chain which
admits the step `n + 1`, at every level `j ≤ n`, every label `q` and every coset `𝒪 ≠ ℤp` of `q`:
`eventually_analyticAt_levelStepGamma_chainLandauConfig` along the average over `T_p`
(`planeWaveAverage`), whose values are fixed by `T_p`, and along the invariant currents
(`mem_invariantLevelCurrents`). -/
theorem eventually_analyticAt_blochBlockMap_levelStepGamma_windowConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            ∀ w : ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
              (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).blochBlock
                (planeWave q) O,
            AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
                LieSpace G.lieInput_of_compactSpace) × P.invariantLevelCurrents n m j hj q ↦
              blochBlockMap
                ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                  (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace))
                ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                  (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace))
                (planeWave q)
                (P.levelStepGamma n m j hj (P.windowConfig n m q p.1) p.2) O w) 0 := by
  filter_upwards [eventually_analyticAt_levelStepGamma_chainLandauConfig]
    with P h n m hm j hj q O hO w
  set C := P.invariantLevelCurrents n m j hj q
  have h' := h n m hm ((planeWaveAverage _ q).comp (ContinuousLinearMap.fst ℝ _ C))
    (AddMonoidHom.id _) (planeWave q) (fun p _ hy ↦ fieldEquiv_translation_planeWaveAverage hy p.1)
    O hO j hj (C.subtypeL.comp (ContinuousLinearMap.snd ℝ _ C))
    (fun p y hy μ z ↦ P.mem_invariantLevelCurrents.1 p.2.2 y hy μ z)
  rw [AddMonoidHom.comp_id] at h'
  exact analyticAt_blochBlockMap_apply_of_mem h' w

end ZeroCouplingSetting

end CoreLean.WilsonLoop

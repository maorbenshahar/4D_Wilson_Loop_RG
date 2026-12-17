import CoreLean.WilsonLoop.Core.CompressedDrazinAnalytic
import CoreLean.WilsonLoop.Core.CompressedInverseAnalytic
import CoreLean.WilsonLoop.Core.LandauOperatorsAnalytic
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

This file proves that analyticity once, along continuous linear families of fields and currents
(`eventually_analyticAt_levelStepGamma_chainLandauConfig`), from that of the matrix elements of
`Γ^{(j)}` on the block, the real parts of the form of the step on the chart
(`eventually_analyticAt_re_levelStepUnitForm_chainLandauConfig`, **sorried**): near `(1, 0)` the
operator commutes with `T_p` and so preserves the block (`isKerIntertwining_levelStepGamma`).  It
reads off its two uses:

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

* `ZeroCouplingSetting.eventually_analyticAt_re_levelStepUnitForm_chainLandauConfig`: the form of
  the step on the chart of the block of a coset `𝒪 ≠ ℤp` is real analytic; sorried.
* `ZeroCouplingSetting.eventually_analyticAt_levelStepGamma_chainLandauConfig`:
  **`Γ^{(j)}(U(ℓ x), κ x)` is real analytic in `x` at `0` on the block of a coset `𝒪 ≠ ℤp`**,
  for continuous linear families `ℓ` of fields and `κ` of currents invariant under `T_p`.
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

/-- **The matrix elements of `Γ^{(j)}(U(ℓ x), κ x)` on the block of a coset `𝒪 ≠ ℤp` are real
analytic** (Supplement `S-sec:symbols`, "Cosets", `S-prop:current-terms`(c)), in the regime, on
every torus of the chain which admits the step `n + 1`, under the hypotheses of
`eventually_analyticAt_levelStepGamma_chainLandauConfig`: for `v`, `w` in the block on
`O = {𝒪, -𝒪}`, `x ↦ Re Δ^{(j)}(U(ℓ x), κ x)(C v, C w)` is real analytic at `0`, where
`C = P ∘ lieForm` is the chart of the data of the level at `U(ℓ x)` (`UnitFormData.proj`).  This
is the matrix element `⟪Γ^{(j)}(U(ℓ x), κ x) v, w⟫` (`UnitFormData.inner_starGammaOf_toLp`), so the
statement is the analytic core of `eventually_analyticAt_levelStepGamma_chainLandauConfig`, and
equivalent to it: near `0` the operator preserves the block (`isKerIntertwining_levelStepGamma`),
and a family in a finite-dimensional subspace is analytic iff its matrix elements are
(`AnalyticAt.of_inner_of_eventually_mem`).

**Proof sketch (not formalised).**  `U(ℓ x)` is real analytic in `x`, `1` at `0`
(`eventually_analyticAt_chainLandauConfig`), and invariant under the lifts of `T_p`
(`eventually_act_levelLandauConfig_eq_self`); the current `κ x` is linear in `x` and invariant
under `T_p`.  The form has three terms (`stepUnitForm`).
* The first, `⟨C v, ((Q G₁(U, κ x) Q^*)ᴰ - 𝖺) C w⟩`, is read on the block of `𝒪`.  The operators
  of the step at `(U(ℓ x), κ x)` commute with `T_p` (`stepG1_levelUnitData_commute`,
  `blockOperatorOf_stepG1_levelUnitData_commute`) and preserve the blocks of the complex
  characters of `𝒪`, which are finite-dimensional.  On these blocks the operators `D`, `Q`, `h`,
  `R`, `X(U, c)` are real analytic in `x` (`X` is linear in the current); `D(U(ℓ x))` is injective
  near `0` (`eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig`), so that the
  gauge parameter `φ = (D^* D)ᴰ D^*` is analytic there (`AnalyticAtMapsTo.cdrazin`); the global
  inverses in `R` are inverses of operators invertible at `U = 1`; and at `x = 0` the compressions
  of `G₁(1, 0)⁻¹ = G(1)⁻¹` and of `Q G(1) Q^*` are injective on the blocks, both being positive
  definite, so that `G₁ = Π (Π G₁⁻¹ Π + 1 - Π)ᴰ` and `(Q G₁ Q^*)ᴰ` are analytic on the blocks
  (`AnalyticAtMapsTo.cdrazin`, `AnalyticAtMapsTo.comp`, `AnalyticAtMapsTo.analyticAt_apply`).
* The second, `-2 ⟨H₁(U, J(U)) h C̃^{(2)}(C v, C w), κ x⟩`, is not read on the block:
  `C̃^{(2)}(C v, C w)` has a component on the coset `ℤp` (`𝒪 - 𝒪 = ℤp`).  Its operator is that of
  the pair, `H₁(U, J(U)) = H₁(U)` (`PairConcrete.Data.stepH1_current_eq_H1`), built from the
  global inverses of Core `def:landau-operators`, all invertible at `U = 1`
  (`eventually_landauInvertible_levelUnitData_chainLandauConfig`), hence analytic in `x` on the
  whole space (`PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply`,
  `CompressedInverse.analyticAt_hop_apply`); `h C̃^{(2)}` and the embedding are analytic in the
  configuration.
* The third, `𝐆^{(2)}(C v, C w)`, is analytic in the configuration.

**The current term (tentative source error, corrected).**  The Supplement's `Δ^{(k)}(U, j)` reads
`H₁(U, j)` in the second term; on the coset `ℤp`, where the gauge parameter `φ` jumps at `U = 1`
("Cosets", the constant `0`-forms), the part `h + K(U, c) = 𝐇 + K(U, c - J(U))` of `G₁(U, c)⁻¹`
jumps for `c ≠ J(U)`, and this statement would fail for `c ≠ 0` (checked numerically on an `SU(2)`
model).
`stepUnitForm` freezes `H₁` at `(U, J(U))`, which leaves the form at `c = 0` and at `c = J(U)`
unchanged; see its docstring. -/
theorem eventually_analyticAt_re_levelStepUnitForm_chainLandauConfig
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
            ∀ v ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                ((P.levelTranslationHom n m j).comp θ)
                (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
            ∀ w ∈ ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
                ((P.levelTranslationHom n m j).comp θ)
                (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O,
            AnalyticAt ℝ (fun x ↦ (stepUnitForm G.lieInput_of_compactSpace
              (P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x)))
              (LieSpace.valForm1L2 G.lieInput_of_compactSpace _ (κ x))
              ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
                (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp v)))
              ((P.levelUnitData n m j hj (P.chainLandauConfig n m (ℓ x))).proj
                (lieForm G.lieInput_of_compactSpace _ (WithLp.ofLp w)))).re) 0 := by
  have _ := @eventually_analyticAt_chainLandauConfig
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  have _ := @eventually_injOn_chainLevelGaugeAction_blochBlock_chainLandauConfig.{0}
  have _ := @AnalyticAtMapsTo.cdrazin.{0, 0, 0}
  have _ := @AnalyticAtMapsTo.hdrazin.{0, 0, 0, 0}
  -- the global inverses of the pair (`G'`, `R`, `G_π`, `H`) are analytic near `U = 1`, where they
  -- exist (`landauInvertible_levelUnitData_one`, `innerLandauInvertible_levelUnitData_one`)
  have _ := @CompressedInverse.analyticAt_cinv_apply.{0, 0}
  have _ := @CompressedInverse.analyticAt_rop_apply.{0, 0, 0}
  have _ := @CompressedInverse.analyticAt_hop_apply.{0, 0, 0}
  have _ := @PairConcrete.analyticAt_symOp_apply.{0, 0}
  have _ := @PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply.{0}
  sorry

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

Near `0` the operator commutes with `T_p` (`isKerIntertwining_levelStepGamma`: the configuration
`U(ℓ x)` is invariant under the lifts of `T_p`, `eventually_act_levelLandauConfig_eq_self`, and in
the regime), so it preserves the block (`IsKerIntertwining.mem_blochBlock`), which is
finite-dimensional; its matrix elements on the block are the real parts of the form of the step on
the chart (`UnitFormData.inner_starGammaOf_toLp`), analytic by
`eventually_analyticAt_re_levelStepUnitForm_chainLandauConfig`, and a family with values in a
finite-dimensional subspace is analytic where its matrix elements are
(`AnalyticAt.of_inner_of_eventually_mem`). -/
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
    eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_analyticAt_re_levelStepUnitForm_chainLandauConfig]
    with P hP hPG hPR hF n m hm F _ _ ℓ H _ _ θ ψ₀ hℓ O hO j hj κ hκ v hv
  -- near `0`, `Γ^{(j)}(U(ℓ x), κ x)` commutes with the translations of `T_p`, so it preserves the
  -- Bloch blocks (`IsKerIntertwining.mem_blochBlock`)
  have hint : ∀ᶠ x in 𝓝 (0 : F),
      ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        ((P.levelTranslationHom n m j).comp θ)
          (LieSpace G.lieInput_of_compactSpace)).IsKerIntertwining
        ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
          ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)) ψ₀
        (P.levelStepGamma n m j hj (P.chainLandauConfig n m (ℓ x)) (κ x)) := by
    have h0 : Tendsto ℓ (𝓝 0) (𝓝 0) := by simpa using ℓ.continuous.tendsto 0
    filter_upwards [h0.eventually (hP n m n le_rfl), h0.eventually (hPG n m hm n le_rfl),
      h0.eventually (hPR n m hm ⟨j, Nat.lt_succ_of_le hj⟩)] with x hx hxG hxR
    exact isKerIntertwining_levelStepGamma hj hxG hxR.isCovariantRegime
      (fun y hy ↦ hx (θ y) (hℓ x y hy))
      fun y hy ↦ LieSpace.translateForm_valForm1L2_eq_self (hκ x y hy)
  -- the matrix elements on the block are the real parts of the form of the step on the chart
  refine AnalyticAt.of_inner_of_eventually_mem (hint.mono fun x hx ↦ hx.mem_blochBlock hv)
    fun w hw ↦ (hF n m hm ℓ θ ψ₀ hℓ O hO j hj κ hκ v hv w hw).congr (Eventually.of_forall
      fun x ↦ ?_)
  beta_reduce
  rw [real_inner_comm]
  exact (UnitFormData.inner_starGammaOf_toLp (isSymm_stepUnitForm _ _ _) _ _).symm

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

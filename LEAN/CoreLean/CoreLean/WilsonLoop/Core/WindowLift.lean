import CoreLean.WilsonLoop.Core.BareCosetTranslation
import CoreLean.WilsonLoop.Core.LevelLandauLift
import CoreLean.WilsonLoop.Core.WindowLevelLift

/-!
# The lifts: the terms of the window read on their levels

Supplement `S-prop:one-loop-window`, Step 2: "`𝒥^{(j)}` and `-F_0` are functionals of the fields
of the levels `j + 1` and `0` … by `S-lem:level-lift`(iv) their coefficients of the second order
along `U(τ)` are the forms of the second order of their levels evaluated on the lifts
`a_{j+1} Q_{j+1} H_k B` and `a_0 H_k B`".  On the torus `𝕋_m` of the chain of the step `k = n + 1`,
the symbol at the plane wave of `q` of the coset sum is `|T^{(k)}|⁻¹` times the form of the level
on the field `V` of the level which the plane wave induces (`levelField`), with the symbols of the
functionals of the level formed with the cosets of `p` (`windowLevelCurrentTerm`,
`windowBareLevelFunctional`).

Both are proved in the same way (`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`):
near `0` the coset sum is the function of the level along the lift in the Landau gauge, at the
average `⟨B⟩_p` of `B` over the translations `T_p`
(`eventuallyEq_windowBareFunctional_comp_landauLift`,
`eventuallyEq_windowCurrentTerm_comp_levelLandauLift`); the lift is `B_0 = a₀𝓗_k`
(`ZeroCouplingSetting.landauLift`) at the level `0` and `B_{j+1} = (1/i) log M^{j+1}(e^{iB_0})`
(`ZeroCouplingSetting.levelLandauLift`) at the levels `j + 1`, whose derivatives map the plane wave
to `V` up to a gradient (`exists_fderiv_landauLift_eq_piExtend`,
`exists_fderiv_levelLandauLift_eq_piExtend`, `S-lem:level-lift`(ii), (iii)); and the functions of
the levels are read on their symbols (`isLevelFunction_windowBareLevelFunctional`,
`isLevelFunction_windowLevelCurrentTerm`).

## Main statements

* `eventuallyEq_windowBareFunctional_comp_landauLift`: the bare part of the window is the bare
  level along the lift `B_0`.
* `eventuallyEq_windowCurrentTerm_comp_levelLandauLift`: the term of the current is the function
  of the level `j + 1` along the lift `B_{j+1}`; **sorried**.
* `star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq`: the lift of the levels `j + 1`.
* `star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq`: the lift of the level `0`.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-lift`(i)–(iv),
  `S-prop:current-total` ("The lift"), `S-prop:bare-from-top` ("The lift").
-/

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The level `0` -/

/-- **The bare level is a function of the fine lattice which its symbols read**, for a simple
group (`windowBareLevelFunctional_eq_bareKerFunctional`, `isLevelFunction_bareKerFunctional`). -/
theorem isLevelFunction_windowBareLevelFunctional (P : ZeroCouplingSetting G L)
    (hsimple : G.IsSimple) (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    IsLevelFunction (P.windowBareLevelFunctional n m q) := by
  rw [windowBareLevelFunctional_eq_bareKerFunctional]
  exact isLevelFunction_bareKerFunctional _ hsimple _ _

/-- **The bare part of the window is the bare level along the lift in the Landau gauge** (Supplement
`S-lem:level-lift`(i) at `j = 0`, `S-prop:bare-from-top`, "The lift"): in the regime, on every torus
of the chain which admits the step `n + 1`, at every label `q` of `T^{(n+1)}`, near `0`,
`-F_0(U(⟨B⟩_p)) = 𝔣_0(B_0(⟨B⟩_p))`.  Near `0` the configuration of the window is
`U(⟨B⟩_p) = e^{iB_0(⟨B⟩_p)}` (`eventually_toConfig_expField_landauLift`), and `B_0(⟨B⟩_p)` is
invariant under `T_p` read on the fine lattice
(`eventually_fieldEquiv_translation_landauLift_planeWaveAverage`), so that the average over `T_p`
of the bare level fixes it. -/
theorem eventuallyEq_windowBareFunctional_comp_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          P.windowBareFunctional n m q =ᶠ[𝓝 0]
            (P.windowBareLevelFunctional n m q ∘ P.landauLift n m) ∘ planeWaveAverage _ q := by
  filter_upwards [eventually_toConfig_expField_landauLift,
    eventually_fieldEquiv_translation_landauLift_planeWaveAverage] with P hexp hinv n m hm q
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually (hexp n m hm), hinv n m q]
    with B hB hBinv
  have hfix : kerAverage _ (P.fineTranslationHom n m) (planeWave q)
      (P.landauLift n m (planeWaveAverage _ q B)) = P.landauLift n m (planeWaveAverage _ q B) :=
    fieldMatrixMap_translationAverage_of_forall fun s hs b ↦ by
      obtain ⟨τ, hτ, rfl⟩ := AddSubgroup.mem_map.1 hs
      have h := congrFun (hBinv (-τ) (neg_mem hτ)) b
      rw [LatticeSymm.fieldEquiv_translation, permField_apply] at h
      rw [← h]
      change _ = (1 : ℝ) • P.landauLift n m _ (b.1, -(P.fineTranslationHom n m (-τ)) + b.2)
      simp only [one_smul, map_neg, neg_neg, add_comm]
  simp only [Function.comp_apply, windowBareFunctional, windowFunctional, windowFunctionalOn,
    windowBareLevelFunctional, hfix, hB, Pi.neg_apply]

/-- **The bare part, read on the bare level** (Supplement `S-prop:one-loop-window`, Step 2: "by
`S-lem:level-lift`(iv) their coefficients of the second order along `U(τ)` are the forms of the
second order of their levels evaluated on the lifts … `a_0 H_k B`"; `S-prop:bare-from-top`, "The
lift"): in the regime, on every torus `𝕋_m` of the chain which admits the step `n + 1`, at every
label `q ≠ 0` of `T^{(n+1)}` and for every amplitude `c`,
`c^* Π̂_{-F_0}(q) c = |T^{(n+1)}|⁻¹ R_0(V_0)`, with the form `R_0` (`symbolForm`) of the symbols of
`-F_0` on the cosets of `p`, read on the bare level (`windowBareLevelFunctional`), and the field
`V_0 = a_0 H_k B` of the plane wave `c e^{ip·y}` (`levelField` at the level `0`).

The proof is the source's.  Near `0` the bare part of the window is the bare level along the lift
`B_0 = (1/i) log U(⟨B⟩_p)` in the Landau gauge
(`eventuallyEq_windowBareFunctional_comp_landauLift`);
the bare level is a function of the fine lattice which its symbols read
(`isLevelFunction_windowBareLevelFunctional`); and the derivative of the lift maps the plane wave to
`a₀ A_* + dω` (`exists_fderiv_landauLift_eq_piExtend`, `S-lem:level-lift`(ii)), where
`a₀ A_*` is the field `V_0` of the level `0` (`Scales.bondField_levelField`)
(`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`). -/
theorem star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              symbolForm (fun θ ↦ planeWaveSymbol (P.windowBareLevelFunctional n m q) θ)
                (levelField (P.chainScales n m) (n + 1) 0 q c) := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  filter_upwards [eventually_landauLift_zero, eventually_analyticAt_landauLift,
    eventuallyEq_windowBareFunctional_comp_landauLift, exists_fderiv_landauLift_eq_piExtend]
    with P h0 han hfg hder n m hm q hq c
  obtain ⟨A, hA, hAq⟩ := hder n m hm
  obtain ⟨ω, hω⟩ := hAq q hq c
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  refine (P.isLevelFunction_windowBareLevelFunctional hsimple n m q
    ).star_dotProduct_planeWaveSymbol_mulVec_eq hsimple (han n m).contDiffAt (h0 n m)
    (hfg n m hm q) hA (levelField_zero _ (Nat.zero_le _) hk hq c)
    (hω.trans (congrArg (· + _) (funext fun b ↦ ?_)))
  -- `a₀ A_*` is the field of the level `0`
  change (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) • (P.chainScales n m).aliasMinimiserField (n + 1) q c b = _
  rw [Scales.bondField_levelField _ (Nat.zero_le _) hk, Pi.smul_apply,
    Scales.levelAverage_zero_apply _ (P.chainScales n m).cellNum_zero]
  exact (congrArg₂ (· • ·) rfl (congrArg _ (Prod.ext rfl (Site.cast_rfl _)))).symm

/-! ### The levels `j + 1` -/

/-- **The term of the current is the function of the level `j + 1` along the lift in the Landau
gauge** (Supplement `S-lem:level-lift`(i), (iv), as used in `S-prop:current-total`, "The lift", and
`S-prop:one-loop-window`, Step 2: "`F(U_k(e^{iB})) = 𝔣_j(B_j(B))`"): in the regime, on every torus
of the chain which admits the step `n + 1`, at every label `q` of `T^{(n+1)}` and every level
`j ≤ n`, near `0`, `𝒥^{(j)}(U(⟨B⟩_p)) = 𝔣_{j+1}(B_{j+1}(⟨B⟩_p))` on the cosets `𝒪 ≠ ℤp`, with the
lift `B_{j+1}` in the Landau gauge (`levelLandauLift`).

**Sorried.**  The planned proof, after the level `0`
(`eventuallyEq_windowBareFunctional_comp_landauLift`):
* `B_{j+1}(⟨B⟩_p)` is invariant under `T_p` read on `T^{(j+1)}`, so that the average over `T_p` of
  the function of the level fixes it: so is `B_0(⟨B⟩_p)` on the fine lattice
  (`eventually_fieldEquiv_translation_landauLift_planeWaveAverage`), and the averages commute with
  the translations of `T^{(j+1)}` (`Scales.fieldAverage_pullback`, Core `lem:average`(iv));
* near `0`, `U(B)` and the configuration `U^L_{j+1}(B_{j+1}(B))` of the level in the Landau gauge
  (`levelLandauConfig`, as distinct from the moved minimiser `U_{j+1}(e^{iB'})` in the axial gauge)
  are transforms of each other by a gauge transformation with values in `G`: `U(B)` is a regular
  critical configuration of the torus sequence of the order `j + 1` with the data `e^{iB_{j+1}(B)}`
  (Core `prop:comparison`(i), `lem:minimal-sums`(ii), as in
  `eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`, from
  `IsCritical.restrict_stepBackgroundField_torus_mem_orbit`), and so is `U^L_{j+1}(B')` with the
  data `e^{iB'}` (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`);
* at `B = ⟨B⟩_p` both configurations are invariant under `T_p` (`S-lem:top-taylor`(i):
  `eventually_act_levelLandauConfig_eq_self`), so that the gauge transformation `u` commutes with
  `T_p` up to a cocycle of the finite group `T_p` with values near `1` in the stabiliser `Stab(V)`
  of the configuration.  That stabiliser can be positive-dimensional (all of `G` at `V = 1`), and
  `T_p` acts on it; but a cocycle near `1` of a finite group in a compact Lie group is the
  coboundary of an element near `1` (`H¹` of a finite group with coefficients in the Lie algebra
  vanishes; equivalently, the homomorphisms of finite groups into compact groups are rigid), and
  `u`, corrected by that element, is a `T_p`-periodic gauge transformation;
* the coset sums of `𝒥^{(j)}` are invariant under the gauge transformations with values in `G`
  which commute with `T_p` (as `bareLevelFunctional_toConfig_gauge`). -/
theorem eventuallyEq_windowCurrentTerm_comp_levelLandauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
          P.windowCurrentTerm n m q j =ᶠ[𝓝 0]
            (P.windowLevelCurrentTerm n m q j hj ∘ P.levelLandauLift n m j hj) ∘
              planeWaveAverage _ q := by
  sorry

/-- **The term of the current, read on its level** (Supplement `S-prop:one-loop-window`, Step 2:
"by `S-lem:level-lift`(iv) their coefficients of the second order along `U(τ)` are the forms of the
second order of their levels evaluated on the lifts `a_{j+1} Q_{j+1} H_k B`";
`S-prop:current-total`, "The lift"): in the regime, on every torus `𝕋_m` of the chain which
admits the step `n + 1`, at every label `q ≠ 0` of `T^{(n+1)}`, for every level `j ≤ n` and
every amplitude `c`, `c^* Π̂_{𝒥^{(j)}}(q) c = |T^{(n+1)}|⁻¹ R_{j+1}(V_{j+1})`, with the form
`R_{j+1}` (`symbolForm`) of the symbols of the term of the current on the cosets of `p`, read on
the level `j + 1` (`windowLevelCurrentTerm`), and the field `V_{j+1}` of the plane wave
`c e^{ip·y}` (`levelField`).

The proof is the source's, as at the level `0`.  Near `0` the term of the current is the function of
the level `j + 1` along the lift `B_{j+1} = (1/i) log M^{j+1}(U(⟨B⟩_p))` in the Landau gauge
(`eventuallyEq_windowCurrentTerm_comp_levelLandauLift`, sorried); the function of the level is a
function of the level which its symbols read (`isLevelFunction_windowLevelCurrentTerm`, from four
sorried properties); and the derivative of the lift maps the plane wave to `V_{j+1} + dω`
(`exists_fderiv_levelLandauLift_eq_piExtend`, `S-lem:level-lift`(iii))
(`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`). -/
theorem star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ j (hj : j ≤ n),
          ∀ c : Fin 4 → ℂ,
            star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c) =
              (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
                symbolForm (fun θ ↦ planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ)
                  (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
  filter_upwards [eventually_levelLandauLift_zero, eventually_analyticAt_levelLandauLift,
    eventuallyEq_windowCurrentTerm_comp_levelLandauLift, exists_fderiv_levelLandauLift_eq_piExtend
      hsimple, isLevelFunction_windowLevelCurrentTerm hsimple]
    with P h0 han hfg hder hf n m hm q hq j hj c
  obtain ⟨A, hA, hAq⟩ := hder n m hm j hj
  obtain ⟨ω, hω⟩ := hAq q hq c
  exact (hf n m hm q j hj).star_dotProduct_planeWaveSymbol_mulVec_eq hsimple
    (han n m j hj).contDiffAt (h0 n m j hj) (hfg n m hm q j hj) hA
    (levelField_zero _ (Nat.succ_le_succ hj) (Nat.le_add_left _ _) hq c) hω

end ZeroCouplingSetting

end CoreLean.WilsonLoop

import CoreLean.WilsonLoop.Core.BareCosetTranslation
import CoreLean.WilsonLoop.Core.LandauLift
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
`windowBareLevelFunctional`).  At the level `0` this is proved along the lift in the Landau gauge
(`ZeroCouplingSetting.landauLift`, whose derivative is `S-lem:level-lift`(ii),
`exists_fderiv_landauLift_eq_piExtend`); at the levels `j + 1` it is **sorried**.

## Main statements

* `polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge`: `S-lem:level-lift`(iv)
  for the functionals invariant only under the gauge transformations which commute with the
  translations `T_p`, at the average over `T_p` as in the configuration of the window; **sorried**.
* `star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq`: the lift of the levels `j + 1`;
  **sorried**.
* `star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq`: the lift of the level `0`.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-lift`(iv),
  `S-prop:current-total` ("The lift"), `S-prop:bare-from-top` ("The lift").
-/

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **`S-lem:level-lift`(iv) for the functionals of the cosets of `p`** (Supplement
`S-lem:level-lift`(iv), as used in `S-prop:one-loop-window`, Step 2, and `S-prop:current-total`,
"The lift"): in the regime, on every torus `𝕋_m` of the chain which admits the step `n + 1`, for
every level `j ≤ n` and every label `q` of `T^{(n+1)}`, if a functional `F` of the configurations
is invariant, near the minimisers `U_{j+1}(e^{iB'})` of the level, under the gauge transformations
with values in `G` which commute with the translations `T_p` of `T^{(n+1)}` with `e^{ip·τ} = 1`
(those which are periodic under the centres of these translations on the fine lattice), and is
`C²` along the level, then the polarisation of `B ↦ F(U(⟨B⟩_p))`, `⟨B⟩_p` the average of `B` over
`T_p` (`planeWaveAverage`, as in the configuration of the window `windowConfig`), at the plane wave
`c e^{ip·y}` is the polarisation of the function of the level at the derivative of the lift.

This is `polarisationForm_comp_chainMinimiser` with the invariance under all the gauge
transformations weakened to those which commute with `T_p`, which is all that the sums
`Σ_{𝒪 ≠ ℤp}` over the cosets of `p` have.  The average is needed: the polarisation reads the second
derivative on the whole space of fields, and off the fields invariant under `T_p` the window is
not a periodic gauge transform of a minimiser of the level, so that `F` is not controlled there
(for `F` changed off the periodic gauge transforms of the minimisers of the level, the function
`F ∘ U` need not even be continuous).  The average fixes the plane waves of `p`
(`planeWaveSymbol_comp_planeWaveAverage`).

The planned proof is that of `polarisationForm_comp_chainMinimiser` with `h = B'_{j+1} ∘ ⟨·⟩_p`,
which commutes with the constant gauge transformations (`levelLift_adField`, the average being
linear and translation-invariant): near `0`, on the fields invariant under `T_p`, the gauge
transformation `u` of `S-lem:level-lift`(i)
(`eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`) commutes with `T_p`.  That rests on
two facts not yet in the library: the covariance of `chainMinimiser`, `levelMinimiser` and the
lift under the translations of `T^{(n+1)}` (the shifts of the fine lattice by `L^{n+1}τ`), so that
the cocycle `u(x)⁻¹ u(x + τ)` relates two minimisers of the level; and the absence of small
subgroups, which makes this cocycle, close to `1`, trivial.  `levelMinimiser` is in the axial
gauge, which may be covariant under the translations only up to a gauge transformation; whether
the statement then needs a further gauge step is to be checked. -/
theorem polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ (j : Fin (n + 1))
        (q : Site ((P.chainScales n m).cellNum (n + 1)))
        (F : Config N (P.chainScales n m).size → ℝ),
        (∀ᶠ B' in 𝓝 0, ∀ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ x, u x ∈ G.carrier) →
          (∀ τ, planeWave q τ = 1 → ∀ x, u (x + ((P.chainScales n m).cellCentreHom
            (Nat.zero_le (n + 1)) (P.succ_le_chainScales_k m (Fin.last n)) τ :
              Site (P.chainScales n m).size)) = u x) →
          F ((P.levelMinimiser n m j j.is_le B').gauge u) = F (P.levelMinimiser n m j j.is_le B')) →
        ContDiffAt ℝ 2 (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) 0 →
          ∀ c : Fin 4 → ℂ,
            polarisationForm (fun B ↦ F (P.chainMinimiser n m (planeWaveAverage _ q B)))
                (planeWaveField q c) =
              polarisationForm (fun B' ↦ F (P.levelMinimiser n m j j.is_le B'))
                (LinearMap.piExtend ℂ (P.linearLevelLift n m j) (planeWaveField q c)) := by
  have _ := @polarisationForm_comp_chainMinimiser
  have _ := @eventually_exists_chainMinimiser_eq_gauge_levelMinimiser
  have _ := @planeWaveSymbol_comp_planeWaveAverage.{0}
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

The planned proof is the source's, as for the Gaussian total
(`polarisationSymbol_gaussianTotal_eq_sum_symbolForm`): `𝒥^{(j)}` on the cosets of `p` is
invariant under the gauge transformations with values in `G` which commute with the translations
`T_p` (as `F_0` is, `bareLevelFunctional_gauge`).  The configuration of the window is
`U(⟨B⟩_p)` in the Landau gauge (`windowConfig`, at the average `⟨B⟩_p` over `T_p`), a gauge
transform, commuting with `T_p`, of `chainMinimiser` at `⟨B⟩_p`; so `S-lem:level-lift`(iv) for
such functionals (`polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge`, which
has the same average; the existing `polarisationForm_comp_chainMinimiser` needs the invariance
under all the gauge transformations) reads the polarisation on
`D B'_{j+1}(0) B = V_{j+1} + dω` (`exists_piExtend_linearLevelLift_planeWaveField`), the gradient
being invariant under `T_p`; the function of the level is invariant under the translations of
`T^{(j+1)}`, which commute with `T_p`, so that its polarisation is the form of its symbol
(`polarisationForm_bondField_eq_symbolForm`).  The function of the level is read at the average
over `T_p` (`windowLevelCurrentTerm`), which fixes `V_{j+1}` and the gradient, both invariant under
`T_p`, so that the average does not change the polarisation at them
(`planeWaveSymbol_comp_kerAverage` at the plane waves of `V_{j+1}`). -/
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
  have _ := @polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge
  have _ := @exists_piExtend_linearLevelLift_planeWaveField
  have _ := @polarisationForm_bondField_eq_symbolForm.{0}
  have _ := @planeWaveSymbol_comp_kerAverage.{0, 0}
  -- the chain rule for a lift whose derivative acts on the components alike, as at the level `0`
  have _ := @polarisationForm_comp_of_fderiv_eq_piExtend.{0, 0}
  sorry

/-- **The bare part, read on the bare level** (Supplement `S-prop:one-loop-window`, Step 2: "by
`S-lem:level-lift`(iv) their coefficients of the second order along `U(τ)` are the forms of the
second order of their levels evaluated on the lifts … `a_0 H_k B`"; `S-prop:bare-from-top`, "The
lift"): in the regime, on every torus `𝕋_m` of the chain which admits the step `n + 1`, at every
label `q ≠ 0` of `T^{(n+1)}` and for every amplitude `c`,
`c^* Π̂_{-F_0}(q) c = |T^{(n+1)}|⁻¹ R_0(V_0)`, with the form `R_0` (`symbolForm`) of the symbols of
`-F_0` on the cosets of `p`, read on the bare level (`windowBareLevelFunctional`), and the field
`V_0 = a_0 H_k B` of the plane wave `c e^{ip·y}` (`levelField` at the level `0`).

The proof is the source's.  Near `0` the configuration of the window is `U(P_q B) = e^{iB_0}` for
the lift `B_0 = (1/i) log U(P_q B)` in the Landau gauge (`ZeroCouplingSetting.landauLift`,
`eventually_toConfig_expField_landauLift`), which is invariant under `T_p` read on the fine lattice
(`eventually_fieldEquiv_translation_landauLift_planeWaveAverage`), so that the average over `T_p`
fixes it: the bare part of the window is the bare level along the lift, at `P_q B`.  The average
`P_q` does not change the symbol at `q` (`planeWaveSymbol_comp_planeWaveAverage`).  The bare level
(`bareKerFunctional`, `windowBareLevelFunctional_eq_bareKerFunctional`) is invariant under the
constant gauge transformations, so that the chain rule reads its polarisation on
`DB_0(0) B = a₀ A_* + dω` (`polarisationForm_comp_of_fderiv_eq_piExtend`,
`exists_fderiv_landauLift_eq_piExtend`, `S-lem:level-lift`(ii), through the uniqueness
`DomainSeq.bondGradient_eq_zero_of_inLandauGauge_oneC`); the gradient drops out
(`vanishesOnGradients_bareKerFunctional`), `a₀ A_*` is the field `V_0` of the level `0`
(`Scales.bondField_levelField`), and the bare level is translation invariant
(`isTranslationInvariantCoeff_bareKerFunctional`), so that its polarisation is the form of its
symbol (`polarisationForm_bondField_eq_symbolForm`). -/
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
    eventually_toConfig_expField_landauLift,
    eventually_fieldEquiv_translation_landauLift_planeWaveAverage,
    exists_fderiv_landauLift_eq_piExtend] with P h0 han hexp hinv hder n m hm q hq c
  set hG := G.lieInput_of_compactSpace
  have hfK := P.windowBareLevelFunctional_eq_bareKerFunctional n m q
  have hf := (P.analyticAt_windowBareLevelFunctional n m q).contDiffAt (n := 2)
  have hg := (han n m).contDiffAt (n := 2)
  obtain ⟨A, hA, hAq⟩ := hder n m hm
  -- the bare part of the window is the bare level along the lift in the Landau gauge
  have hfg : P.windowBareFunctional n m q =ᶠ[𝓝 0]
      (P.windowBareLevelFunctional n m q ∘ P.landauLift n m) ∘ planeWaveAverage _ q := by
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
    simp only [Function.comp_apply, windowBareFunctional, windowFunctional,
      windowBareLevelFunctional, hfix, hB, Pi.neg_apply]
  rw [planeWaveSymbol_congr hfg, planeWaveSymbol_comp_planeWaveAverage
      (ContDiffAt.comp _ (by rw [h0 n m]; exact hf) hg),
    star_dotProduct_planeWaveSymbol_mulVec,
    polarisationForm_comp_of_fderiv_eq_piExtend hsimple hf hg (h0 n m)
      (fun w ↦ .of_eq (by rw [hfK]; exact bareKerFunctional_comp_adField hG _ _ w)) hA]
  obtain ⟨ω, hω⟩ := hAq q hq c
  rw [hω, polarisationForm_add_bondGradient hf
    (hfK ▸ vanishesOnGradients_bareKerFunctional hG hsimple _ _)]
  -- `a₀ A_*` is the field of the level `0`
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  have hV : ∀ b : Fin 4 × Site ((P.chainScales n m).cellNum 0),
      bondField (levelField (P.chainScales n m) (n + 1) 0 q c) b =
        (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) • (P.chainScales n m).aliasMinimiserField (n + 1) q c b := by
    intro b
    rw [Scales.bondField_levelField _ (Nat.zero_le _) hk, Pi.smul_apply,
      Scales.levelAverage_zero_apply _ (P.chainScales n m).cellNum_zero]
    exact congrArg₂ (· • ·) rfl (congrArg _ (Prod.ext rfl (Site.cast_rfl _)))
  have hTI := hfK ▸ isTranslationInvariantCoeff_bareKerFunctional hG _ (planeWave q)
  rw [show (fun θ ↦ planeWaveSymbol (P.windowBareLevelFunctional n m q) θ) =
      fun θ ↦ polarisationSymbol (P.windowBareLevelFunctional n m q) (planeWave θ) from
    funext fun θ ↦ planeWaveSymbol_eq_polarisationSymbol hTI θ,
    ← polarisationForm_bondField_eq_symbolForm hTI (levelField_zero _ (Nat.zero_le _) hk hq c)]
  congr 2
  funext b
  exact (hV b).symm

end ZeroCouplingSetting

end CoreLean.WilsonLoop

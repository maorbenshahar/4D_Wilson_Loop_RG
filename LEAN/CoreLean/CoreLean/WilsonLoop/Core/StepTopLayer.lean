module

public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.HistoryRegularStep
public import CoreLean.WilsonLoop.Core.HistoryStepLayers
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StepLabelBackground

/-!
# The top layer of the background after a step — `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, in the proof of
`prop:history-regular`(ii), the plaquettes of the background `U` of a label formed by a step from
an order `n` in its top layer `n + 1` by `lem:old-tests`(ii): `A_{n+1}(U) ≤ 2 B₃ ε_{n+1}`.  The
background agrees on `W⁺` with the minimal configuration `U_{n+1}` of the new sequence on the
support `W(Ω_{n+1}) ⊇ W⁺` of the step (`Label.stepSupport`), and `lem:old-tests`(ii) bounds the
plaquettes of `U_{n+1}` in `Ω_{n+1}`, the hypotheses of the lemma holding with `ε̂ = δ̄_n` by the
part (i) of the proposition.  This file draws the bound in the setting of `thm:minimiser`.

## Main statements

* `HistoryTests.MinimiserSetting.R₂_mul_pow_eM₁_mul_L_le`: `R₂ M₁ a₁ ≤ M a₁` in the setting.
* `HistoryTests.MinimiserSetting.exists_support_toDomainSeq_eq_supportPlus`: `W⁺` is a support of
  the sequence of a label at the numbers of `thm:minimiser`.
* `HistoryTests.MinimiserSetting.plaqDev_backgroundField_step_le`: `lem:old-tests`(ii) on the
  background of the label of a step, in the setting, for numbers `O` of the lemma and every support
  `W ⊇ W⁺` of the new sequence at which the hypotheses of the lemma hold.
* `DensityConstants.stepTopLayer`: the top layer of the backgrounds after the steps
  (`HistoryNumbers.StepTopLayer`) with `b_{n+1} = 2 B₃ ε_{n+1}`, for the constants of densities
  in the setting, if data with a history are regular in the layers with numbers `δ_j`
  (`HistoryNumbers.HistoryRegular`, `prop:history-regular`(i)) such that `ε̂ = δ_n` satisfies the
  hypotheses of `lem:old-tests` on the numbers.

## References

* Core, `prop:history-regular` and its proof ("the top layer"), `lem:old-tests`(i), (ii) and the
  remarks after it, `def:support`, `def:density`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryTests.MinimiserSetting

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- `R₂ M₁ a₁ ≤ M a₁`, in units of `a₀`, in the setting of `thm:minimiser`: the width of the
collar of a support (`def:support`) is at most the side of a cube of `π₁`, as
`R₂ M₁ ≤ M_c ≤ M`. -/
theorem R₂_mul_pow_eM₁_mul_L_le : K.R₂ * C.L ^ K.eM₁ * C.L ≤ C.L ^ (C.eM + 1) := by
  have hM : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ eMc := by
    simpa only [MinimiserConstants.M₁_def, hS.L_eq] using hS.R₂_mul_M₁_le
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (hM.trans (Nat.pow_le_pow_right C.L_pos hS.eMc_le_eM))

/-- **`W⁺` is a support of the sequence of a label** (Core, `def:density`(i)) at the numbers of
`thm:minimiser` (`Label.exists_support_toDomainSeq_eq_supportPlus_of_le`). -/
theorem exists_support_toDomainSeq_eq_supportPlus {n : ℕ} (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support K.eM₁ hS.eM₁_le K.R₂, W.sites = ℓ.supportPlus :=
  ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le _
    ((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans (hS.eMc_le_eM.trans (Nat.le_succ _)))
    hS.R₂_mul_pow_eM₁_mul_L_le

/-- **`lem:old-tests`(ii) on the background of the label of a step, in the setting of
`thm:minimiser`** (Core, the second assertion of (ii) with the last remark after the lemma; the
proof of `prop:history-regular`(ii), "the top layer"): for numbers `O` of `lem:old-tests`
(`MinimiserConstants.IsOldTestsConstants`), tests which use the mean transports, a support `W` of
the new sequence which contains `W⁺`, and the hypotheses of the lemma (`OldTestsNumbers`,
`OldTestsRegular`, the tests of the step pass), the background `U` of the new label for data `V`
which agree with the data after the step on the layers of the new sequence has
`|U(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` at the plaquettes `p` of `W⁺` whose corners lie in
`Ω_{n+1}`.  The hypotheses of `thm:minimiser` on `W` and `W⁺` and the regularity of the data after
the step with `a^v_1 ≥ ε'` come from the setting
(`OldTestsConstants.NewBackgroundHolds.plaqDev_backgroundField_step_le`). -/
theorem plaqDev_backgroundField_step_le {O : OldTestsConstants}
    (hO : K.IsOldTestsConstants hr hG eMc O) (h𝔱 : H.UsesMeanTransports) {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ hS.eM₁_le K.R₂) {ε : ℝ}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn)
    (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε)
    (hV : (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers (ℓ.step σ hLR).toDomainSeq
      (ℓ.step σ hLR).supportPlus V)
    (hWW : (ℓ.step σ hLR).supportPlus ⊆ W.sites)
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).supportPlus)
    (hxΩ : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)) :
    (plaqDev ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) : ℝ) ≤
      2 * K.B₃ * (H.ε (n + 1)).toReal *
        (C.toScales.spacing 0 / C.toScales.spacing (n + 1)) ^ 2 := by
  have hH := hS.holds hO h𝔱.usesAxialOrMeanTransports
  obtain ⟨Wp, hWp⟩ := hS.exists_support_toDomainSeq_eq_supportPlus (ℓ.step σ hLR)
  have HWp := (hS.minimiserHyp hS.eMc_le_eM _ Wp).toMinimiserUniquenessHyp
  rw [hWp] at HWp
  have hnew := hH.oldTestsNewRegular hnum hT.plaquetteTestProduct_ne_zero hreg
  exact hH.toNewBackgroundHolds.plaqDev_backgroundField_step_le W hnum hT hreg hV
    (hS.L_eq ▸ K.two_le_R₂_mul_M₁) hWW (hS.minimiserHyp hS.eMc_le_eM _ W).toMinimiserUniquenessHyp
    HWp (hnew.isRegularData.mono ((hO.isC₈Choice.newDataConstant_le_a₁v hS.L_eq hnum
      hreg.toOldTestsParams).trans_eq hS.a₁v_eq.symm)) hx hxΩ

end HistoryTests.MinimiserSetting

namespace DensityConstants

variable (c : DensityConstants C G)

/-- **The top layer of the backgrounds after the steps** (Core, the proof of
`prop:history-regular`(ii), "the top layer", from `lem:old-tests`(ii)): for constants `c` of
densities at whose numbers `K` `thm:minimiser` holds, numbers `O` of `lem:old-tests` for `K` and
`M_c`, tests which use the mean transports and satisfy the hypotheses of `lem:old-tests` on the
numbers at every order `n < k`, and numbers `δ_j` increasing up to every order below `k` with which
data with a history are regular in the layers (`HistoryNumbers.HistoryRegular`,
`prop:history-regular`(i)), if `ε̂ = δ_n` satisfies the hypotheses of `lem:old-tests` on `ε̂`
(`ε_n ≤ δ_n ≤ c₈`, `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} δ_n ≤ ϑ_n`), then the background after a step from `n`
has `A_{n+1}(U) ≤ 2 B₃ ε_{n+1}` at the plaquettes of `W⁺` in its layer `n + 1`
(`HistoryNumbers.StepTopLayer`).

The support of `lem:old-tests` is that of the step, `W(Ω_{n+1}) ⊇ W⁺` (`Label.stepSupport`); the
data of the old label with `V_n` on the layer `n` are regular on it with `δ_n ≤ ε'`: for `n ≥ 1`,
where it is the support `W⁺` of the old label, by `prop:history-regular`(i)
(`HistoryNumbers.HistoryRegular.isRegularData`), and for `n = 0`, where it is `Ω^∼_1`, by
`lem:old-tests`(i) (`PlaquetteTestsHold.isRegularData_zero_of_le`). -/
theorem stepTopLayer (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) {O : OldTestsConstants}
    (hO : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O)
    (h𝔱 : c.historyTests.UsesMeanTransports)
    (hnum : ∀ n < C.k, c.historyTests.OldTestsNumbers O n) {δ : ℕ → ℝ}
    (hreg : c.historyNumbers.HistoryRegular δ) (hδ : ∀ n < C.k, ∀ j ≤ n, δ j ≤ δ n)
    (hεδ : ∀ n < C.k, c.ε n ≤ ENNReal.ofReal (δ n)) (hc₈ : ∀ n < C.k, δ n ≤ O.c₈)
    (htail : ∀ n < C.k, ENNReal.ofReal (O.tailBound C (n + 1) * δ n) ≤ c.ϑ n) :
    c.historyNumbers.StepTopLayer fun m ↦ 2 * c.minimiser.B₃ * (c.ε m).toReal := by
  intro n ℓ f hk σ hLR V hV _ x μ ν _ hx hsc
  obtain ⟨Vn, hVa, hold, hχ, hT⟩ :=
    (f.hasHistory_step_iff_afterStep (H := c.historyNumbers) hk σ hLR V).1 hV
  have hn := hnum n hk
  have hS := c.minimiserSetting hK hn.eMc_le_eM₂
  obtain ⟨W₀, hW₀⟩ := ℓ.exists_support_stepSeq_eq_stepSupport c hLR σ.region
  set W := W₀.congr (Label.toDomainSeq_step σ).symm
  have hW : W.sites = ℓ.stepSupport σ.region := (W₀.congr_sites _).trans hW₀
  have hδ₀ : 0 ≤ δ n := ENNReal.ofReal_pos.1 (hn.ε_pos.trans_le (hεδ n hk)) |>.le
  have hδε := c.historyTests.self_le_newDataConstant hn.κs_pos.le hδ₀
  have hregW : IsRegularData c.historyTests.cubeTest.hr ℓ.toDomainSeq W.sites
      (Function.update V n Vn) (c.historyTests.newDataConstant (δ n)) := by
    rw [hW]
    rcases Nat.eq_zero_or_pos n with rfl | hn₁
    · rw [ℓ.stepSupport_zero]
      exact (hS.holds hO h𝔱.usesAxialOrMeanTransports).toPlaquetteTestsHold.isRegularData_zero_of_le
        hn (by rwa [Function.update_self]) ((hεδ 0 hk).trans (ENNReal.ofReal_le_ofReal hδε))
    · rw [ℓ.stepSupport_of_one_le hn₁]
      exact (hreg.isRegularData hn₁ (hδ n hk) f hold (by rwa [Function.update_self])).mono hδε
  have hOR : c.historyTests.OldTestsRegular O ℓ σ hLR Vn V W (δ n) :=
    ⟨⟨hW ▸ ℓ.unionSites_enlarge_subset_stepSupport σ.region, hεδ n hk, hc₈ n hk, htail n hk, h𝔱⟩,
      hregW⟩
  have hxΩ : plaqCorners x μ ν ⊆ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1) := fun z hz ↦
    (DomainSeq.mem_toDomSeq_Ω _).1 ((Blocks.DomSeq.mem_iff _ z (n + 1)).2 (hsc z hz))
  have hb := hS.plaqDev_backgroundField_step_le hO h𝔱 W hn hT hOR
    ⟨fun j hj b hb _ _ ↦ hVa j hj b hb⟩
    (hW ▸ ℓ.supportPlus_step_subset_stepSupport (hn.fifty_le_R.trans' (by norm_num)) σ) hx hxΩ
  have hs : (C.toScales.spacing 0 / C.toScales.spacing (n + 1)) ^ 2 * ((C.L : ℝ) ^ 2) ^ (n + 1) =
      1 :=
    C.toScales.spacing_zero_div_sq_mul_pow (n + 1)
  calc ((C.L : ℝ) ^ (n + 1)) ^ 2 *
        plaqDev ((ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest c.historyNumbers.𝔱 V)
          (x, μ, ν)
      ≤ ((C.L : ℝ) ^ (n + 1)) ^ 2 * (2 * c.minimiser.B₃ * (c.ε (n + 1)).toReal *
          (C.toScales.spacing 0 / C.toScales.spacing (n + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * c.minimiser.B₃ * (c.ε (n + 1)).toReal *
          ((C.toScales.spacing 0 / C.toScales.spacing (n + 1)) ^ 2 *
            ((C.L : ℝ) ^ 2) ^ (n + 1)) := by ring
    _ = 2 * c.minimiser.B₃ * (c.ε (n + 1)).toReal := by rw [hs, mul_one]

end DensityConstants

end CoreLean.WilsonLoop

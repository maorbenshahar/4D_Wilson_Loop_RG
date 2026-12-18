import CoreLean.WilsonLoop.Core.LevelLandauConfig
import CoreLean.WilsonLoop.Core.ScalesDilation

/-!
# The configuration in the Landau gauge in the two readings of the torus

The configuration `U^L_{j+1}(B)` in the Landau gauge of the level `j + 1` on the torus `𝕋_m` of the
chain for the step `n + 1` (`ZeroCouplingSetting.levelLandauConfig`) and the configuration of the
last level on the torus `𝕋_{m+n-j}` of the chain for the step `j + 1`
(`ZeroCouplingSetting.chainLandauConfig`) are the same field near `0`, transported along the
equality of the sizes of the two readings (`Scales.isDilation_torusChain`).  This is the analogue,
in the Landau gauge, of `ZeroCouplingSetting.levelMinimiser_eq_cast` for the moved minimiser in
the axial gauge: the change of units of [WL] `lem:infinite-volume`, which Supplement
`S-prop:one-loop-window`, Step 2, uses to compare the symbols of a level with the coset sums of the
window of the chain of that level.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_levelLandauConfig_eq_cast`: in the regime,
  `U^L_{j+1}(B)` on `𝕋_m` of the step `n + 1` is the transport of `U(B)` on `𝕋_{m+n-j}` of the
  step `j + 1`, for the real fields `B` of `T^{(j+1)}` near `0` (stated).

## References

* Core `thm:background-field`(ii), (iii), `eq:moved-minimiser`.
* [WL], the proof of `lem:infinite-volume` (the change of units); Supplement
  `S-prop:one-loop-window` (Step 2).
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The configuration in the Landau gauge of the level `j + 1` on `𝕋_m` of the step `n + 1` is
that of the window on `𝕋_{m+n-j}` of the step `j + 1`**, transported along the equality of the
sizes of the two readings (Core `thm:background-field`(ii), `eq:moved-minimiser`; [WL], the proof
of `lem:infinite-volume`, the change of units): in the regime, for the real fields `B` of
`T^{(j+1)}` near `0`, `U^L_{j+1}(B) = U(B)` read on the other chain.  The analogue in the Landau
gauge of `levelMinimiser_eq_cast`.

Near `0` only: the configurations are read from chosen trivial Landau families on two torus
sequences, which agree only on the real rows near `0`.

**Sorried.**  The planned proof follows `levelLandauConfig_translate`: the dilation of the two
readings is an isometry of the torus sequences (`DomainSeq.isDilation_torus_toSeqDom_torusChain`)
which moves the rows of `B` to those of the transported field (as `Data.expLayer_cast` moves the
data); the transport of the chosen trivial Landau family of one sequence, rescaled by the factor
`L^{n-j}` of the two readings (`Scales.dilationFactor_torusChain`), which the scales `a₀ = L^{-k}`
of the two sequences absorb in `e^{ia₀𝓗}`, is a trivial Landau family of the other, so that it
agrees with the chosen one near `0` (`RetainedVariational.exists_trivialLandauField_spec`, as in
`RetainedVariational.exists_trivialLandauField_translate`).  Not yet in the library: the dilation
covariance of `LandauCriticalField` and `IsTrivialLandauFamily`, in which `A` has degree `-1` (the
constraint and `relativeAverage` have degree `-1`, and `Cseq` is a function of `a₀A`). -/
theorem eventually_levelLandauConfig_eq_cast [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∀ᶠ B in 𝓝 0, P.levelLandauConfig n m j hj B =
        (P.chainLandauConfig j (m + (n - j))
          (B ∘ Site.bondCastEquiv ((Scales.isDilation_torusChain hj).symm.cellNum_eq (j + 1)))).cast
          (Scales.isDilation_torusChain hj).symm.size_eq := by
  sorry

end ZeroCouplingSetting

end CoreLean.WilsonLoop

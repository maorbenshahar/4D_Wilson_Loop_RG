import CoreLean.WilsonLoop.Core.ChainAtMomentum
import CoreLean.WilsonLoop.Core.CurrentSplit
import CoreLean.WilsonLoop.Core.LevelNormalisationFibreIntegrand
import CoreLean.WilsonLoop.Core.OneLoopLipschitz

/-!
# The limit of the coset sums of the terms of the current

Supplement `S-lem:infinite-volume` for the terms of the current (`S-prop:current-terms`; Step 2 of
`S-prop:one-loop-window`): on the torus `𝕋_m` of the chain of the step `j + 1`, whose top lattice is
`T^{(j+1)}`, the coset sum `|T^{(j+1)}|⁻¹ Π^{(m)}_{𝒥^{(j)}}` at the momentum of a label `θ`
(`currentWindowSymbol`) converges along the chain to the symbol `Π^{(j)}_𝒥` (`currentTermSymbol`).

The proof follows that of the top level (`tendsto_topWindowSymbol`), through the same general
steps:

* the term of the current is `log Z^{(j)} - (F_{j+1} - F_j)` on the cosets
  (`windowCurrentTerm_eq_sum_sub_add`, `S-eq:current-term`), and each part has its one-loop
  integrand as sum over the fibres
  (`eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation`,
  `eventually_hasPlaneWaveFibreSum_windowFunctional`), so the symbol of the coset sum is
  `K⁻⁴ Σ_{χ ∉ ℤψ_q}` of `levelCurrentFibreIntegrand`
  (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`);
* these sums are those of a representative with a symbol, an integrand of `S-lem:infinite-volume`
  (`exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand`, **sorried**, the parallel of
  `exists_isTorusSymbolAlong_sum_eq_sum_levelFibreIntegrand`), so they are the means over the
  momenta of that integrand
  (`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`);
* means of an integrand at the labels of a momentum converge along the chain
  (`IsInfiniteVolumeIntegrand.tendsto_atMomentum_torusChain`).

## Main definitions

* `ZeroCouplingSetting.levelCurrentFibreIntegrand P n m q j χ`: the one-loop integrand of the term
  of the current of the level `j`, `𝓜_{Z^{(j)}} - 𝓜_{j+1} + 𝓜_j`.

## Main statements

* `ZeroCouplingSetting.eventually_hasPlaneWaveFibreSum_windowCurrentTerm`: **the symbol of the
  coset sum of `𝒥^{(j)}` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_𝒥(χ)`**;
  `eventually_hasPlaneWaveFibreSum_windowCurrentTermOn`: the same pair by pair, on a set of pairs.
* `exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand`: these sums are those of a
  representative whose symbol has singularities of degree `2`; **sorried**.
* `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`: so they are the
  means of that integrand.
* `exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean`: the coset
  sums are these means.
* `ZeroCouplingSetting.tendsto_currentWindowSymbol`: the coset sums of the terms of the current
  converge along the chain.

## Implementation notes

* The labels `θ` with `2θ = 0` are included, as in `S-prop:current-terms`, which bounds the symbol
  `Π^{(j)}_𝒥(p)` at every `p`: the symbol at the plane wave (`planeWaveSymbol`) is sesquilinear,
  and an integrand with the singular points `p' ≡ 0, ∓p` covers the case `-p ≡ p`.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`, `S-eq:current-term`,
  `S-prop:current-terms`, `S-prop:one-loop-window` (Step 2).
-/

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The one-loop integrand of the term of the current of the level `j`** at the plane wave of `q`
and the fibre `χ` (Supplement `S-sec:symbols`, "Symbols", for
`𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})`, `S-eq:current-term`): the integrand of the
normalisation of the step `j + 1` (`levelNormalisationFibreIntegrand`) minus that of the functional
of the level `j + 1` plus that of the level `j` (`levelFibreIntegrand`).  Only its sums over the
characters of each pair `𝒪 ≠ ℤψ_q` are canonical
(`eventually_hasPlaneWaveFibreSum_windowCurrentTermOn`). -/
def levelCurrentFibreIntegrand (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : Fin (n + 1)) (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  P.levelNormalisationFibreIntegrand n m q j χ - P.levelFibreIntegrand n m q (j + 1) χ +
    P.levelFibreIntegrand n m q j χ

/-- **The term of the current on a set of pairs has its one-loop integrand on the characters of
these pairs as sum over the fibres** (Supplement `S-sec:symbols`, "Symbols", pair by pair: "the
second-order coefficient in `t` of each quantity of this section, restricted to `X_𝒪`, is
`Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`", for `𝒥^{(j)}`): in the regime, on every torus of the chain which
admits the step `n + 1`, at every label `q` of `T^{(n+1)}`, every level `j ≤ n` and every set `s` of
pairs `𝒪 ≠ ℤp`, `Σ_{𝒪 ∈ s} 𝒥^{(j)}_𝒪(U(B))` (`windowCurrentTermOn`) is of class `C²` at `0` and
its symbol at `q` is `K⁻⁴ Σ_χ 𝓜_𝒥(χ)` over the characters `χ` of the pairs of `s`, for
`𝓜_𝒥 = levelCurrentFibreIntegrand`: it is `log Z^{(j)} - (F_{j+1} - F_j)` on the pairs of `s`
(`windowCurrentTermOn_eq_sum_sub_add`), whose parts have their integrands on these characters as
sums over the fibres (`eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset`,
`eventually_hasPlaneWaveFibreSum_windowFunctionalOn`).  So the integrand is canonical pair by pair:
its sums over the characters of each pair `𝒪 ≠ ℤp` are the symbols of the restrictions of
`𝒥^{(j)}` to the pairs. -/
theorem eventually_hasPlaneWaveFibreSum_windowCurrentTermOn [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
          ∀ s ⊆ (planeWave q).nonzeroBlochPairs,
          HasPlaneWaveFibreSum (P.windowCurrentTermOn n m q j s) q
            ({χ | (planeWave q).blochPair χ ∈ s}.indicator
              (P.levelCurrentFibreIntegrand n m q j)) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_sum_levelBlochLogNormalisation_of_subset,
    eventually_hasPlaneWaveFibreSum_windowFunctionalOn] with P hZ hF n m hm q j s hs
  rw [P.windowCurrentTermOn_eq_sum_sub_add n m q j.is_le s]
  refine (((hZ n m hm q j s hs).sub (hF n m hm q (j + 1) (by omega) s hs)).add
    (hF n m hm q j (by omega) s hs)).congr_integrand fun χ _ ↦ ?_
  by_cases hχ : χ ∈ {χ | (planeWave q).blochPair χ ∈ s}
  · simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem hχ]
    rfl
  · simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_notMem hχ, sub_zero, add_zero]

/-- **The coset sum of the term of the current has its one-loop integrand as sum over the fibres**
(Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, for `𝒥^{(j)}`):
in the regime, on every torus of the chain which admits the step `n + 1`, at every label `q` of
`T^{(n+1)}` and every level `j ≤ n`, `𝒥^{(j)}(U(B))` summed over the cosets `𝒪 ≠ ℤp`
(`windowCurrentTerm`) is of class `C²` at `0` and its symbol at `q` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_𝒥(χ)`
for `𝓜_𝒥 = levelCurrentFibreIntegrand` (`eventually_hasPlaneWaveFibreSum_windowCurrentTermOn` on
all the pairs `𝒪 ≠ ℤp`). -/
theorem eventually_hasPlaneWaveFibreSum_windowCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
          HasPlaneWaveFibreSum (P.windowCurrentTerm n m q j) q
            (P.levelCurrentFibreIntegrand n m q j) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_windowCurrentTermOn] with P hP n m hm q j
  exact (hP n m hm q j _ subset_rfl).of_indicator_nonzeroBlochPairs

/-- **The integrand of the current has the sums over the fibres of a representative with a
symbol** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-prop:current-terms`, steps (c)–(e): "for `B` of momentum `p` each trace is
`∫ Tr 𝓜(q, p) d⁴q / (2π)^4` by Lemma `S-lem:infinite-volume`, with `𝓜(q, p)` the product of
the symbols of its factors", singular factors of total degree at most `2`,
`S-lem:one-loop-lipschitz`): in the regime, for every level `j` there are functions `g_m(q, χ)` on
the labels and the characters of the top lattice `T^{(j+1)}` of the tori `𝕋_m` of the chain of
the step `j + 1`, and an integrand `𝓜_j` with singularities of degree at most `2` at the points
`p' ≡ 0, ∓p` (`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`), such that `𝓜_j` is the symbol of `g`
along the chain (`IsTorusSymbolAlong`), and for `m` large, at every label `q ≠ 0`, the sums of
`g_m(q, ·)` and of `levelCurrentFibreIntegrand` over the fibres `χ ∉ ℤψ_q` agree.

The statement constrains `g` only through its symbol and its sums.  Every character of the top
lattice is a plane wave, so off `ℤψ_q` the symbol along the chain determines `g_m(q, ·)` for `m`
large by `𝓜_j`: up to the `2π`-periodicity of `𝓜_j`, the statement is equivalent to the means
`N_m^{-4} Σ_{p' ∉ ℤp} 𝓜_j(p', p)` being those of `levelCurrentFibreIntegrand`
(`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`, which follows).
It is the form which a proof through the symbols of one-loop integrands produces: the symbol of a
one-loop integrand of a family on the tori of the chain comes from those of its propagator and its
vertices (`isTorusSymbolAlong_blochFibreIntegrand`).  The right side is `K⁴` times the symbol of
the coset sum of `𝒥^{(j)}` at `q` (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`, proved),
so although `levelCurrentFibreIntegrand` is the integrand of one representative, the statement does
not depend on the representative.  The intended witness `g` is the integrand of the source's
representative `𝓕(U, J(U))` of step (b)
(`eventually_windowCurrentTerm_eq_windowCurrentLogDet_add`), whose second order is the vertex and
the loop of step (c) (`eventually_polarisation_windowCurrentLogDet`).  Its symbol is the integrand
of `S-prop:current-terms` (c)–(d), the one which `exists_currentPolarisationSplit_currentStepSymbol`
bounds, and its degree comes from `S-lem:one-loop-lipschitz`
(`IsOneLoopIntegrand.isInfiniteVolumeIntegrand`): the two proofs share that integrand.  Once the
representative is formalised, this statement is to be replaced by the statement about its
integrand.

The labels with `2q = 0` are included: `S-prop:current-terms` bounds `Π^{(j)}_𝒥(p)` at every `p`
(tentative, as for the sesquilinear symbol of the top level).

**Sorried**: the representative of step (b), its symbol and its bounds are not formalised. -/
theorem exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ (g : ∀ m : ℕ, Site ((P.chainScales j m).cellNum (j + 1)) →
          AddChar (Site ((P.chainScales j m).cellNum (j + 1))) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
        (M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ),
        IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M ∧
        IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales j m).cellNum (j + 1)) {-1, 0, 1}
          (fun m q' q ↦ g m q (planeWave q')) M ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g m q χ =
            ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
              P.levelCurrentFibreIntegrand j m q (Fin.last j) χ := by
  -- The planned proof, as for the top level: the sum over the fibres is that of the source's
  -- representative `𝓕(U, J(U))` of step (b), whose second order is the vertex and the loop of
  -- step (c); at `U = 1` the operators commute with the translations, their fibres are
  -- eventually the symbols of kernels of finite range, which compose, and the integrand of the
  -- vertex and the loop is a product of singular factors of total degree at most `2` and of
  -- regular factors (`S-lem:one-loop-lipschitz`); the sum over the fibres off `ℤψ_q` is `N^4`
  -- times the mean over the momenta off `ℤp + 2πℤ^4`.
  have _ := @eventually_windowCurrentTerm_eq_windowCurrentLogDet_add
  have _ := @eventually_polarisation_windowCurrentLogDet
  have _ := @inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean
  have _ := @Representation.fibreTrace_eq_trace_blochFibre.{0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeInvariantHessian_one
  have _ := @IsOneLoopIntegrand.norm_integral_le.{0, 0}
  have _ := @IsOneLoopIntegrand.isInfiniteVolumeIntegrand.{0, 0}

  have _ := @isTorusSymbolAlong_blochFibreIntegrand.{0, 0, 0, 0, 0, 0}
  sorry

/-- **The sums over the fibres of the integrand of the current are means over the momenta of one
integrand** (Supplement `S-sec:symbols`, "Symbols": "We put
`Π^N(p) := N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`"; `S-prop:current-terms`, steps (c)–(e)): in the regime,
for every level `j` there is an integrand `𝓜_j` with singularities of degree at most `2` at the
points `p' ≡ 0, ∓p` (`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`) such that on the tori `𝕋_m` of the
chain of the step `j + 1`, `m` large, at every label `q ≠ 0` of `T^{(j+1)}`, of momentum `p`, the
mean `N_m^{-4} Σ_{p' ∉ ℤp} 𝓜_j(p', p)` is `N_m^{-4} Σ_{χ ∉ ℤψ_q}` of
`levelCurrentFibreIntegrand`.

`𝓜_j` is the symbol of a representative with the same sums over the fibres
(`exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand`), whose sums are the means of
its symbol (`IsTorusSymbolAlong.eventually_torusMean_eq_of_eventually_sum_eq`). -/
theorem exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q))
              ((P.chainScales j m).cellNum (j + 1)) =
            (((P.chainScales j m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
              ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
                P.levelCurrentFibreIntegrand j m q (Fin.last j) χ := by
  filter_upwards [exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand hsimple]
    with P hP j
  obtain ⟨g, M, hM, hg, hsum⟩ := hP j
  refine ⟨M, hM, ?_⟩
  filter_upwards [hg.eventually_torusMean_eq_of_eventually_sum_eq (R := fun _ _ ↦ True)
    (hsum.mono fun _ hm q hq _ ↦ hm q hq)] with m hm q hq
  exact hm q hq trivial

/-- **The coset sums of the terms of the current are means over the momenta of one integrand**
(Supplement `S-sec:symbols`, "Symbols", `S-prop:current-terms`): in the regime, for every level `j`
there is an integrand `𝓜_j` with singularities of degree at most `2` at the points `p' ≡ 0, ∓p`
such that on the tori `𝕋_m` of the chain of the step `j + 1`, `m` large, at every label `q ≠ 0` of
`T^{(j+1)}`, the symbol of the coset sum of `𝒥^{(j)}` at `q` is the mean of `𝓜_j` over the momenta
of `T^{(j+1)}` off `ℤp` (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`,
`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand`). -/
theorem exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ,
      ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M ∧
        ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales j m).cellNum (j + 1)), q ≠ 0 →
          planeWaveSymbol (P.windowCurrentTerm j m q j) q =
            torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q))
              ((P.chainScales j m).cellNum (j + 1)) := by
  filter_upwards [exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_levelCurrentFibreIntegrand
    hsimple, eventually_hasPlaneWaveFibreSum_windowCurrentTerm] with P hM hF j
  obtain ⟨M, hM, hmean⟩ := hM j
  refine ⟨M, hM, ?_⟩
  filter_upwards [hmean, Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
    (h3 := P.three_le_L) (n := j) (e := P.e)] with m hm hstep q hq
  have h := (hF j m hstep q (Fin.last j)).planeWaveSymbol_eq
  rw [hm q hq]
  exact h

/-- **The coset sums of the terms of the current converge along the chain** (Supplement
`S-lem:infinite-volume`; Step 2 of `S-prop:one-loop-window`: the sums of the levels "converge to
the alias sums of the symbols of `S-prop:current-terms`"): in the regime, for every level `j` and
every label `θ` of `T^{(j+1)}` on a torus `𝕋_{m₀}` of the chain of the step `j + 1`, the coset sums
at `momentum θ` converge to `Π^{(j)}_𝒥(momentum θ)` as `m → ∞`.  At `θ = 0` the coset sums vanish
(`currentWindowSymbol_zero`), and so does the limit.

At `θ ≠ 0` the coset sums are, at the labels of the momentum of `θ`, the means of one integrand
(`exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean`), which
converge along the chain (`IsInfiniteVolumeIntegrand.tendsto_atMomentum_torusChain`). -/
theorem tendsto_currentWindowSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j m₀ : ℕ,
      ∀ θ : Site ((P.chainScales j m₀).cellNum (j + 1)),
        Tendsto (fun m ↦ P.currentWindowSymbol j m (momentum θ)) atTop
          (𝓝 (P.currentTermSymbol j (momentum θ))) := by
  filter_upwards [exists_isInfiniteVolumeIntegrand_planeWaveSymbol_windowCurrentTerm_eq_torusMean
    hsimple] with P hP j m₀ θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · -- no cosets are formed at the momentum `0`
    have h0 : momentum (0 : Site ((P.chainScales j m₀).cellNum (j + 1))) = 0 :=
      momentum_eq_zero_iff.2 rfl
    simp only [h0, currentWindowSymbol_zero, currentTermSymbol_zero]
    exact tendsto_const_nhds
  obtain ⟨M, hM, hMeq⟩ := hP j
  have hθd := momentumDist_torusMomentum_pos_iff.2 hθ
  have h : Tendsto (fun m ↦ P.currentWindowSymbol j m (momentum θ)) atTop
      (𝓝 (infiniteVolumeIntegral M (torusMomentum θ))) := by
    refine hM.tendsto_atMomentum_torusChain (by norm_num) hθ ?_
    filter_upwards [hMeq] with m hm q hq
    have hq0 : q ≠ 0 := momentumDist_torusMomentum_pos_iff.1 (hq ▸ hθd)
    simp only [hq0, ↓reduceIte]
    rw [hm q hq0, hq]
  rwa [currentTermSymbol, h.limUnder_eq]

end ZeroCouplingSetting

end CoreLean.WilsonLoop

import CoreLean.WilsonLoop.Core.WindowLevelLift

/-!
# The omitted points of the levels and the convergence at the aliases

Supplement `S-prop:one-loop-window`, Step 2: "the sum over the cosets of `T^{(k)}` is the sum over
`l` of the sums of the level at the external momentum `p₀ + l`, over the quasi-momenta of the level
which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`.  Besides `ℤ(p₀ + l)` these sums omit
a set of points which does not depend on `m` and avoids the singular points of the integrands of
the level … By `S-lem:infinite-volume`, as `m → ∞` these sums converge to the alias sums of the
symbols".

The functionals of the levels formed with the cosets of `p` are in `Core/WindowLevelLift.lean`.
This file proves, for each of the two parts:

* **the omitted points**: at the aliases of `p` the symbols of these functionals differ from the
  coset sums of the level, formed with the cosets of the alias, by terms which tend to `0` along
  the chain; the coset sums of the level `j + 1` are those of the torus `𝕋_{m+n-j}` of the chain of
  the step `j + 1`, which has the same lattice `T^{(j+1)}` (`Scales.cellNum_torusChain_add_sub`),
  and those of the level `0` are those of the bare torus.  Both are proved from the exact form of
  the symbols as sums over the fibres above the cosets `𝒪 ≠ ℤp`: the difference is a sum over the
  fibres above `ℤp` outside `ℤx`, which lie on a lattice independent of `m`, at which the
  integrands are bounded, and which therefore do not contribute to the limit
  (`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`).  At the level `0` the exact form is
  `planeWaveSymbol_windowBareLevelFunctional_eq_sum`; at the levels `j + 1` it is
  `eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`, and the bound of the integrand is
  `exists_norm_levelCurrentFibreIntegrand_le` (both **sorried**);
* **the convergence**: the coset sums of the levels converge (`tendsto_currentWindowSymbol`,
  `tendsto_bareCosetSymbol`), so that the symbols of the levels converge at the aliases
  (`tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`), and so do the forms
  (`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`).

## Main statements

* `planeWaveSymbol_windowBareLevelFunctional_eq_sum`: the symbols of the bare level on the cosets
  of `p` are sums over the fibres above the cosets `𝒪 ≠ ℤp`.
* `planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional`: on each torus they differ
  from the coset sums of the bare torus by the fibres above `ℤp` outside `ℤθ`.
* `tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`: the omitted points at the level `0`.
* `eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`: the symbols of the level `j + 1` on
  the cosets of `p` are sums over the fibres above the cosets `𝒪 ≠ ℤp` (**sorried**);
  `exists_norm_levelCurrentFibreIntegrand_le`: the integrand is bounded at the momenta off `ℤp`
  (**sorried**).
* `tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`: the omitted points at the levels
  `j + 1`, from the two statements above.
* `tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`: the symbols of the levels converge at the
  aliases.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:infinite-volume`.
-/

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The omitted points -/

open scoped Classical in
/-- **The symbols of the level `j + 1` on the cosets of `p` are sums over the fibres of the level
above the cosets `𝒪 ≠ ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level
decompose under the translations of `T^{(k)}` … each coset of `T^{(k)}` is a union of fibres of that
level, and the sum over the cosets of `T^{(k)}` is the sum over `l` of the sums of the level at the
external momentum `p₀ + l`, over the quasi-momenta of the level which lie above the quasi-momenta
of `T^{(k)}` outside `ℤp₀`"; the analogue at the levels `j + 1` of
`planeWaveSymbol_windowBareLevelFunctional_eq_sum`): in the regime, for every step `n + 1` and
level `j ≤ n`, on the tori `𝕋_m` of the chain of the step `n + 1`, `m` large, at a label `q ≠ 0` of
`T^{(n+1)}` and a label `θ` of `T^{(j+1)}` above it (`ψ_θ ∘ L^{n-j} = ψ_q`,
`levelTranslationHom`), the symbol at `θ` of `windowLevelCurrentTerm` is
`K⁻⁴ Σ_{χ ∘ L^{n-j} ∉ ℤψ_q} 𝓜_𝒥(θ, χ)`, `K` the side of `T^{(j+1)}`, with the integrand
`𝓜_𝒥 = levelCurrentFibreIntegrand` of the term of the current on the torus `𝕋_{m+n-j}` of the
chain of the step `j + 1`, which has the same lattice `T^{(j+1)}`
(`Scales.cellNum_torusChain_add_sub`; the labels and the characters are transported along that
equality).  The fibres `χ` are those of `T^{(j+1)}` which lie above the cosets `𝒪 ≠ ℤp`.

The integrand is that of the coset sums `currentWindowSymbol` of the level
(`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`).  That theorem makes canonical only its sum
over all the fibres off `ℤψ_θ`; the statement needs more, that its sums over the fibres of each
pair of cosets of `ℤψ_θ` above the cosets `𝒪 ≠ ℤp` are the symbols of the restrictions of
`𝒥^{(j)}` to the pairs (the pair-by-pair canonicity of the integrand).  This is part of what is
sorried.

The planned proof follows that of the level `0`
(`planeWaveSymbol_windowBareLevelFunctional_eq_sum`):
* the symbol at `θ` is that of the function at the average over the translations `T_θ`
  (`planeWaveSymbol_comp_planeWaveAverage`);
* the change of chain: the configuration `U^L_{j+1}` of the level in the Landau gauge on `𝕋_m` of
  the step `n + 1` is the configuration of the window on `𝕋_{m+n-j}` of the step `j + 1`,
  transported along the equality of the sizes (`eventually_levelLandauConfig_eq_cast`, the
  analogue of `levelMinimiser_eq_cast`), and the functionals of the level are transported with it
  (as in `levelFunction_eq_comp`);
* at the fields invariant under `T_θ` the configuration is invariant under `T_θ`, since it commutes
  with the translations of `T^{(j+1)}` (`levelLandauConfig_translate`), so that the operators of
  the level commute with `T_θ`; each coarse Bloch block of the cosets of `p` is spanned by the fine
  blocks of `T^{(j+1)}` above it (`Representation.blochBlock_comp`), each invariant under these
  operators;
* the coarse coset sum is then the sum over the fine pairs above the cosets `𝒪 ≠ ℤp` of the
  restrictions of `𝒥^{(j)}` to the pairs, and the symbol of each restriction is the sum of the
  integrand over the fibres of the pair (the per-pair fibre sums).

**Sorried**: the restriction of the symbols of `𝒥^{(j)}` to the pairs with their per-pair fibre
sums, and the pair-by-pair canonicity of the integrand.  The proof also uses the change of chain
for the configuration in the Landau gauge, `eventually_levelLandauConfig_eq_cast`, which is
sorried separately. -/
theorem eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ᶠ m in atTop,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1)))
        (θ : Site ((P.chainScales n m).cellNum (j + 1))), q ≠ 0 →
        (planeWave θ).compAddMonoidHom (P.levelTranslationHom n m j) = planeWave q →
        planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ =
          (((P.chainScales n m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
            ∑ χ : AddChar (Site ((P.chainScales n m).cellNum (j + 1))) ℂ with
                χ.compAddMonoidHom (P.levelTranslationHom n m j) ∉
                  AddSubgroup.zmultiples (planeWave q),
              P.levelCurrentFibreIntegrand j (m + (n - j))
                (θ.cast (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm) (Fin.last j)
                (χ.compAddMonoidHom (Site.castAddEquiv
                  (Scales.cellNum_torusChain_add_sub hj (j + 1))).toAddMonoidHom) := by
  have _ := @eventually_levelLandauConfig_eq_cast
  have _ := @levelLandauConfig_translate
  have _ := @levelFunction_eq_comp
  have _ := @planeWaveSymbol_comp_planeWaveAverage.{0}
  have _ := @Representation.blochBlock_comp.{0, 0, 0}
  have _ := @eventually_hasPlaneWaveFibreSum_windowCurrentTerm
  sorry

open scoped Matrix.Norms.L2Operator in
/-- **The integrands of the terms of the current are bounded at the momenta off `ℤp`** (Supplement
`S-prop:one-loop-window`, Step 2: the omitted points avoid "the singular points of the integrands
of the level, where these integrands are therefore bounded"; `S-sec:symbols`, "Symbols": "for `N`
larger than the ranges of the local operators the fibre of each operator at `U = 1` is its
infinite-volume symbol"): in the regime, for every level `j` and momenta `x`, `y`, there is a
bound `C` of the integrand `levelCurrentFibreIntegrand` of the term of the current, on the tori
`𝕋_m` of the chain of the step `j + 1`, `m` large, at every label `θ ≠ 0` of `T^{(j+1)}` of momentum
`x` and every character `ψ_s` of momentum `y`, `s ∉ ℤθ`.

The singular points `p' ≡ 0, ∓x` of the integrand lie in `ℤx + 2πℤ^4`, the momenta of the labels
of `ℤθ`, so that the labels `s ∉ ℤθ` are regular points.  The planned proof: at `U = 1` the
operators of the level commute with the translations of `T^{(j+1)}`, and for `m` large their
fibres at a fixed momentum are the symbols of kernels of finite range, which do not depend on `m`,
invertible off the singular points; so the integrand at the fixed momenta `(y, x)` is eventually
constant.  The representative with a symbol of
`exists_isTorusSymbolAlong_sum_eq_sum_levelCurrentFibreIntegrand` does not give the bound: its
sums agree with those of this integrand only over all the fibres off `ℤψ_θ`, while the omitted
fibres are some of them.  **Sorried**: the symbols of the fibres of the operators of the levels
along the chain are not yet connected to this integrand. -/
theorem exists_norm_levelCurrentFibreIntegrand_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ, ∀ x y : EuclideanSpace ℝ (Fin 4),
      ∃ C : ℝ, ∀ᶠ m in atTop, ∀ θ s : Site ((P.chainScales j m).cellNum (j + 1)), θ ≠ 0 →
        s ∉ AddSubgroup.zmultiples θ → torusMomentum θ = x → torusMomentum s = y →
          ‖P.levelCurrentFibreIntegrand j m θ (Fin.last j) (planeWave s)‖ ≤ C := by
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeInvariantHessian_one
  sorry

open scoped Classical Matrix.Norms.L2Operator in
/-- **The symbols of the level `j + 1` on the cosets of `p` are the coset sums of the level, up to
the omitted points** (Supplement `S-prop:one-loop-window`, Step 2: "the sum over the cosets of
`T^{(k)}` is the sum over `l` of the sums of the level at the external momentum `p₀ + l`, over the
quasi-momenta of the level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`.  Besides
`ℤ(p₀ + l)` these sums omit a set of points which does not depend on `m` and avoids the singular
points of the integrands of the level, where these integrands are therefore bounded"): in the
regime, for every step `n + 1`, level `j ≤ n`, momentum `p ≢ 0`, `2p ≢ 0` modulo `2π` of a label
of `T^{(n+1)}` on a torus of the chain, and alias `p + 2πl`, at the momentum
`x = L^{-(n-j)}(p + 2πl)` (reduced into `(-π, π]^4`) of `T^{(j+1)}`,
the symbol on the torus `𝕋_m` of the chain of the step `n + 1` of the term of the current on the
cosets of `p`, read on the level `j + 1` (`windowLevelCurrentSymbol`), minus the coset sum of the
level at `x` on the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`, which has the same lattice
`T^{(j+1)}` (`Scales.cellNum_torusChain_add_sub`; `currentWindowSymbol`), tends to `0` as `m → ∞`.

Both are `|T^{(j+1)}|⁻¹` times sums of the one-loop integrand of the level at the external
momentum `x` over the quasi-momenta of `T^{(j+1)}`: the first omits those above `ℤp`, the second
those of `ℤx`.  At the momenta `x` which are not aliases of `p` the statement would be false: `-x`
is then not above `ℤp`.  The momentum `p` must be that of a label (so in `(-π, π]^4`): for
`p + 2πe` the symbols on the left vanish, while the alias `l = -e` of `p + 2πe` is the alias `0` of
`p` (`reducedAliasMomentum_shift`).

The proof: on the torus `𝕋_m`, `m ≥ m₀`, with labels `q` of momentum `p` and `θ` of momentum `x`
above it (the alias label of `q`, `castHom_aliasLabel`), the first symbol is the sum of the
integrand over the fibres above the cosets `𝒪 ≠ ℤp`
(`eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`, **sorried**), the second its sum over
the fibres off `ℤψ_θ` (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`, transported along
`sum_not_mem_zmultiples_planeWave_cast`); the difference is minus the sum over the fibres above
`ℤψ_q` outside `ℤψ_θ` (`AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem`), at which the
integrand is bounded (`exists_norm_levelCurrentFibreIntegrand_le`, **sorried**), and which do not
contribute to the limit (`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`). -/
theorem tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p → ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)),
        momentum q₀ = p → ∀ l : Fin 4 → ℤ,
        Tendsto (fun m ↦ P.windowLevelCurrentSymbol n m j hj p
              (reducedAliasMomentum (Blocks.half L (n - j)) p l) -
            P.currentWindowSymbol j (m + (n - j))
              (reducedAliasMomentum (Blocks.half L (n - j)) p l)) atTop (𝓝 0) := by
  filter_upwards [eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum,
    exists_norm_levelCurrentFibreIntegrand_le, eventually_hasPlaneWaveFibreSum_windowCurrentTerm]
    with P hlev hbd hwin n j hj p hp m₀ q₀ hq₀ l
  set x := reducedAliasMomentum (Blocks.half L (n - j)) p l
  have e (m : ℕ) : (P.chainScales n m).cellNum (j + 1) =
      (P.chainScales j (m + (n - j))).cellNum (j + 1) :=
    (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm
  -- on the tori `m ≥ m₀`, a label `q m` of momentum `p`, and its alias `θ m` of momentum `x`
  obtain ⟨q, hq⟩ := P.exists_forall_momentum_eq_chainScales n (n + 1) q₀
  set θ := fun m ↦ aliasLabel ((P.chainScales n m).cellNum (j + 1)) (q m) l
  have hθq (m : ℕ) : (planeWave (θ m)).compAddMonoidHom
      ((P.chainScales n m).cellCentreHom (Nat.succ_le_succ hj)
        (P.succ_le_chainScales_k m (Fin.last n))) = planeWave (q m) := by
    rw [Scales.planeWave_comp_cellCentreHom]
    exact congrArg planeWave (funext (castHom_aliasLabel _ (q m) l))
  have hθx (m : ℕ) (hm : m₀ ≤ m) : momentum (θ m) = x := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum _ (Nat.succ_le_succ hj)
      (Nat.le_add_left _ _), hq m hm, hq₀, P.chainScales_L, Nat.succ_sub_succ]
  have hθ0 (m : ℕ) (hm : m₀ ≤ m) : θ m ≠ 0 :=
    aliasLabel_ne_zero (Scales.cellNum_dvd_cellNum _ (Nat.succ_le_succ hj) (Nat.le_add_left _ _))
      (hp.label_ne_zero ((hq m hm).trans hq₀)) l
  -- the integrand of the level, read on the labels of `T^{(j+1)}` of `𝕋_m`
  set g := fun m (s : Site ((P.chainScales n m).cellNum (j + 1))) ↦
    P.levelCurrentFibreIntegrand j (m + (n - j)) ((θ m).cast (e m)) (Fin.last j)
      (planeWave (s.cast (e m)))
  have hg (y : EuclideanSpace ℝ (Fin 4)) : ∃ C, ∀ᶠ m in atTop, ∀ s,
      planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) → torusMomentum s = y →
        ‖g m s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbd j (WithLp.toLp 2 x) y
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop m₀, (tendsto_add_atTop_nat (n - j)).eventually hC]
      with m hm hCm s hs hsy
    refine hCm ((θ m).cast (e m)) (Site.cast (e m) s) ((Site.castAddEquiv (e m)).map_ne_zero_iff.2
      (hθ0 m hm)) ?_ (by rw [Site.torusMomentum_cast, ← toLp_momentum, hθx m hm])
      (by rw [Site.torusMomentum_cast, hsy])
    rwa [Site.cast_mem_zmultiples_cast_iff, ← planeWave_mem_zmultiples_iff]
  have h := (Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain (𝕜 := ℂ)
    (Nat.succ_le_succ hj) le_rfl q θ hθq (m₀ := m₀) ?_ g hg).neg
  · rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m₀, hlev n j hj, (tendsto_add_atTop_nat (n - j)).eventually
      (Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
        (n := j) (e := P.e))] with m hm hlevm hstep
    have e₁ : P.windowLevelCurrentSymbol n m j hj p x =
        planeWaveSymbol (P.windowLevelCurrentTerm n m (q m) j hj) (θ m) := by
      rw [← hθx m hm, ← hq₀, ← hq m hm, windowLevelCurrentSymbol_momentum]
    have e₂ : P.currentWindowSymbol j (m + (n - j)) x =
        (((P.chainScales j (m + (n - j))).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave ((θ m).cast (e m))),
            P.levelCurrentFibreIntegrand j (m + (n - j)) ((θ m).cast (e m)) (Fin.last j) χ := by
      have h0 : (θ m).cast (e m) ≠ 0 := (Site.castAddEquiv (e m)).map_ne_zero_iff.2 (hθ0 m hm)
      rw [← hθx m hm, ← Site.momentum_cast (e m), currentWindowSymbol, atMomentum_momentum]
      simp only [h0, ↓reduceIte]
      exact (hwin j (m + (n - j)) hstep ((θ m).cast (e m)) (Fin.last j)).planeWaveSymbol_eq
    have hφ := P.levelTranslationHom_of_le (m := m) hj
    have hK : (((P.chainScales j (m + (n - j))).cellNum (j + 1) : ℂ) ^ 4)⁻¹ =
        (((P.chainScales n m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ := by
      rw [e m]
    have hθφ :
        (planeWave (θ m)).compAddMonoidHom (P.levelTranslationHom n m j) = planeWave (q m) := by
      rw [hφ]
      exact hθq m
    rw [e₁, e₂, hlevm (q m) (θ m) (hp.label_ne_zero ((hq m hm).trans hq₀)) hθφ,
      sum_not_mem_zmultiples_planeWave_cast (e m) (θ m), hK, ← smul_sub, hφ,
      AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem _ (hθq m), smul_neg,
      sum_filter_planeWave]
    simp only [g, planeWave_cast_eq_compAddMonoidHom]
  · filter_upwards [eventually_ge_atTop m₀] with m hm
    rw [← toLp_momentum, ← toLp_momentum, hθx m hm, hθx m₀ le_rfl]

open scoped Classical in
/-- **The symbols of `-F_0` on the cosets of `p`, read on the bare level, are sums over the fibres
above the cosets `𝒪 ≠ ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level
decompose under the translations of `T^{(k)}` … the sum over the cosets of `T^{(k)}` is the sum
over `l` of the sums of the level at the external momentum `p₀ + l`, over the quasi-momenta of the
level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`"; `S-prop:bare-polarisation`,
Steps 1–2, on each coset): for every setting, on the torus `𝕋_m` of the chain of the step `n + 1`,
of fine side `K`, at a label `q` of `T^{(n+1)}` and a label `θ` of the fine lattice above it
(`ψ_θ ∘ L^{n+1} = ψ_q`, `fineTranslationHom`), the symbol at `θ` of `windowBareLevelFunctional` is
`K⁻⁴ Σ_{χ ∘ L^{n+1} ∉ ℤψ_q} 𝓜_θ(χ)`, with the integrand `𝓜_θ` of the bare functional through the
Feynman gauge determinant (`bareFeynmanGaugeIntegrand`) at `θ`: the fibres `χ` of the fine lattice
which lie above the cosets `𝒪 ≠ ℤp`.  The source works in the regime and at `p ≠ 0`; the identity
uses neither, and is stated for every setting and every label.

The symbol at `θ` is that of
the function at the average `P_θ B` over the translations `T_θ` of the fine lattice
(`planeWaveSymbol_comp_planeWaveAverage`; the function is analytic at `0`,
`analyticAt_windowBareLevelFunctional`).  There the configuration is fixed by `T_θ`, which contain
the translations `T_p` read on the fine lattice, and each coarse real Bloch block is spanned by the
fine blocks above it, each invariant under the operators of the level `0`: the functional of a
coarse pair is the sum of the functionals of the fine pairs above it
(`windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq`, from
`Representation.IsKerIntertwining.det_blochBlockMap_comp`).  So the function is, near `0`, the bare
functional at `θ` on the fine pairs above the cosets `𝒪 ≠ ℤp` (`bareCosetFunctionalOn`), whose
symbol is `K⁻⁴` times the sum of `𝓜_θ` over the fibres of these pairs
(`hasPlaneWaveFibreSum_bareCosetFunctionalOn`); these fibres are the `χ` with
`χ ∘ L^{n+1} ∉ ℤψ_q` (`AddChar.blochPair_mem_blochPairsAbove_nonzeroBlochPairs_iff`). -/
theorem planeWaveSymbol_windowBareLevelFunctional_eq_sum (P : ZeroCouplingSetting G L) (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (θ : Site ((P.chainScales n m).cellNum 0))
    (hθ : (planeWave θ).compAddMonoidHom (P.fineTranslationHom n m) = planeWave q) :
    planeWaveSymbol (P.windowBareLevelFunctional n m q) θ =
      (((P.chainScales n m).cellNum 0 : ℂ) ^ 4)⁻¹ •
        ∑ χ with χ.compAddMonoidHom (P.fineTranslationHom n m) ∉
            AddSubgroup.zmultiples (planeWave q),
          bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace θ χ := by
  have hs := AddChar.blochPairsAbove_nonzeroBlochPairs_subset (φ := P.fineTranslationHom n m)
    (ψ₀ := planeWave θ)
  rw [← planeWaveSymbol_comp_planeWaveAverage
      (P.analyticAt_windowBareLevelFunctional n m q).contDiffAt θ,
    ((hasPlaneWaveFibreSum_bareCosetFunctionalOn _ θ hs).congr
      (P.windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq n m hθ)).planeWaveSymbol_eq,
    AddChar.sum_indicator_blochPair_mem _ hs]
  refine congrArg _ (sum_congr (filter_congr fun χ _ ↦ ?_) fun _ _ ↦ rfl)
  rw [AddChar.blochPair_mem_blochPairsAbove_nonzeroBlochPairs_iff, hθ]

open scoped Classical in
/-- **On each torus, the symbols of the bare level on the cosets of `p` and the coset sums of the
bare torus differ by the fibres above `ℤp` outside `ℤθ`** (Supplement `S-prop:one-loop-window`,
Step 2: "besides `ℤ(p₀ + l)` these sums omit a set of points"): for every setting, on the torus
`𝕋_m` of the chain of the step `n + 1`, of fine side `K`, at a label `q` of `T^{(n+1)}` and a label
`θ` of the fine lattice above it, the symbol at `θ` of `windowBareLevelFunctional` minus that of
`bareCosetFunctional` is `-K⁻⁴ Σ_s 𝓜_θ(ψ_s)` over the labels `s` with `ψ_s ∉ ℤψ_θ` and
`ψ_s ∘ L^{n+1} ∈ ℤψ_q`: the first symbol omits the fibres above `ℤψ_q`
(`planeWaveSymbol_windowBareLevelFunctional_eq_sum`), the second those of `ℤψ_θ`
(`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`), which lie above `ℤψ_q`. -/
theorem planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional
    (P : ZeroCouplingSetting G L) (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (θ : Site ((P.chainScales n m).cellNum 0))
    (hθ : (planeWave θ).compAddMonoidHom (P.fineTranslationHom n m) = planeWave q) :
    planeWaveSymbol (P.windowBareLevelFunctional n m q) θ -
        planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace θ) θ =
      -((((P.chainScales n m).cellNum 0 : ℂ) ^ 4)⁻¹ •
        ∑ s with planeWave s ∉ AddSubgroup.zmultiples (planeWave θ) ∧
            (planeWave s).compAddMonoidHom (P.fineTranslationHom n m) ∈
              AddSubgroup.zmultiples (planeWave q),
          bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace θ (planeWave s)) := by
  rw [P.planeWaveSymbol_windowBareLevelFunctional_eq_sum n m q θ hθ,
    (hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge _ θ).planeWaveSymbol_eq, ← smul_sub,
    AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem _ hθ, smul_neg, sum_filter_planeWave]

open scoped Matrix.Norms.L2Operator in
/-- **The symbols of the bare level on the cosets of `p` are the coset sums of the bare tori, up to
the omitted points** (Supplement `S-prop:one-loop-window`, Step 2, at the level `0`; as
`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`): in the regime, for every step `n + 1`,
momentum `p ≢ 0`, `2p ≢ 0` modulo `2π` of a label of `T^{(n+1)}` on a torus of the chain, and
alias `p + 2πl`, at the momentum `x = L^{-(n+1)}(p + 2πl)` (reduced into `(-π, π]^4`) of the
fine lattice, the symbol on the torus `𝕋_m` of the chain of the step `n + 1` of `-F_0` on the
cosets of `p`, read on the bare level (`windowBareLevelSymbol`), minus the coset sum `Ψ^{(K)}_0(x)`
of the bare torus of the same side `K` (`bareCosetSymbol`), tends to `0` as `m → ∞`: the first
omits the quasi-momenta above `ℤp`, the
second those of `ℤx`, and the singular points `0, -x` of the bare integrand lie in both.  As in
`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`, `p` must be the momentum of a label.

The proof: on the torus `𝕋_m`, `m ≥ m₀`, with labels `q` of momentum `p` and `θ` of momentum `x`
above it (the alias label of `q`, `castHom_aliasLabel`), the difference is
`-K⁻⁴ Σ_s 𝓜_θ(ψ_s)` over the labels `s` above `ℤψ_q` outside `ℤψ_θ`
(`planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional`).  For `K` large the
integrand at these labels is the symbol `M(p_s, x)` of the integrand
(`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`), so that it is bounded at each momentum, and
such labels do not contribute to the limit
(`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`). -/
theorem tendsto_windowBareLevelSymbol_sub_bareCosetSymbol [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ, IsWindowMomentum p →
      ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p →
        ∀ l : Fin 4 → ℤ,
        Tendsto (fun m ↦ P.windowBareLevelSymbol n m p
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l) -
            bareCosetSymbol G ((P.chainScales n m).cellNum 0)
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l))
          atTop (𝓝 0) := by
  classical
  obtain ⟨M, hM⟩ := exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace
  refine .of_forall fun P n p hp m₀ q₀ hq₀ l ↦ ?_
  set x := reducedAliasMomentum (Blocks.half L (n + 1)) p l
  -- on the tori `m ≥ m₀`, a label `q m` of momentum `p`, and its alias `θ m` of momentum `x`
  obtain ⟨q, hq⟩ := P.exists_forall_momentum_eq_chainScales n (n + 1) q₀
  set θ := fun m ↦ aliasLabel ((P.chainScales n m).cellNum 0) (q m) l
  have hθq (m : ℕ) :
      (planeWave (θ m)).compAddMonoidHom (P.fineTranslationHom n m) = planeWave (q m) := by
    rw [Scales.planeWave_comp_cellCentreHom]
    exact congrArg planeWave (funext (castHom_aliasLabel _ (q m) l))
  have hθx (m : ℕ) (hm : m₀ ≤ m) : momentum (θ m) = x := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum (P.chainScales n m) (k := n + 1)
      (Nat.zero_le _) (Nat.le_add_left _ _), hq m hm, hq₀, P.chainScales_L, Nat.sub_zero]
  have hθ0 (m : ℕ) (hm : m₀ ≤ m) : θ m ≠ 0 :=
    aliasLabel_ne_zero (Scales.cellNum_dvd_cellNum _ (Nat.zero_le (n + 1)) (Nat.le_add_left _ _))
      (hp.label_ne_zero ((hq m hm).trans hq₀)) l
  -- for `K` large the integrand at the fibres off `ℤψ_θ` is the symbol `M`
  have hg (y : EuclideanSpace ℝ (Fin 4)) : ∃ C, ∀ᶠ m in atTop, ∀ s,
      planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) → torusMomentum s = y →
        ‖bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace (θ m) (planeWave s)‖ ≤ C := by
    refine ⟨‖M y (WithLp.toLp 2 x)‖, ?_⟩
    filter_upwards [eventually_ge_atTop m₀, (Scales.tendsto_pnat_cellNum_torusChain (L := L)
      (hL := P.odd_L) (h3 := P.three_le_L) (n := n) (e := P.e) 0).eventually
        hM.eventually_apply_torusMomentum] with m hm hMm s hs hsy
    calc ‖bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace (θ m) (planeWave s)‖
        = ‖M (torusMomentum s) (torusMomentum (θ m))‖ :=
          congrArg _ (hMm (θ m) (hθ0 m hm) s fun h' ↦ hs (planeWave_mem_zmultiples_iff.2 h')).symm
      _ = ‖M y (WithLp.toLp 2 x)‖ := by rw [hsy, ← toLp_momentum, hθx m hm]
      _ ≤ _ := le_rfl
  have h := (Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain (𝕜 := ℂ)
    (Nat.zero_le (n + 1)) le_rfl q θ hθq (m₀ := m₀) ?_
    (fun m s ↦ bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace (θ m) (planeWave s)) hg).neg
  · rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have e₁ : P.windowBareLevelSymbol n m p x =
        planeWaveSymbol (P.windowBareLevelFunctional n m (q m)) (θ m) := by
      rw [← hθx m hm, ← (hq m hm).trans hq₀, windowBareLevelSymbol_momentum]
    have e₂ : bareCosetSymbol G ((P.chainScales n m).cellNum 0) x =
        planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace (θ m)) (θ m) := by
      rw [← hθx m hm, bareCosetSymbol, atMomentum_momentum]
      exact ite_eq_right_of_eq_false _ _ (eq_false (hθ0 m hm))
    rw [e₁, e₂, P.planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional n m (q m) (θ m)
      (hθq m)]
  · filter_upwards [eventually_ge_atTop m₀] with m hm
    rw [← toLp_momentum, ← toLp_momentum, hθx m hm, hθx m₀ le_rfl]

/-! ### The convergence at the aliases -/

/-- **The symbols of the level `j + 1` on the cosets of `p` converge at the aliases** (Supplement
`S-prop:one-loop-window`, Step 2: "by `S-lem:infinite-volume`, as `m → ∞` these sums converge to
the alias sums of the symbols of `S-prop:current-terms`"): in the regime, for every step `n + 1`,
level `j ≤ n`, momentum `p ≢ 0`, `2p ≢ 0` modulo `2π` of a label of `T^{(n+1)}` on a torus of the
chain, and alias `p + 2πl`, the symbols of the term of the current on the cosets of `p`, read on
the level `j + 1`, tend to `Π^{(j)}_𝒥(x)` at the momentum `x = L^{-(n-j)}(p + 2πl)` of the alias:
they are the coset sums of the level up to the omitted points
(`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`), which converge along the chain of the
step `j + 1` (`tendsto_currentWindowSymbol`), `x` being the momentum of the label of the alias on
the lattice `T^{(j+1)}`, the top lattice of a torus of that chain
(`Scales.cellNum_torusChain_add_sub`). -/
theorem tendsto_windowLevelCurrentSymbol_reducedAliasMomentum
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p → ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)),
        momentum q₀ = p → ∀ l : Fin 4 → ℤ,
          Tendsto (fun m ↦ P.windowLevelCurrentSymbol n m j hj p
              (reducedAliasMomentum (Blocks.half L (n - j)) p l)) atTop
            (𝓝 (P.currentTermSymbol j (reducedAliasMomentum (Blocks.half L (n - j)) p l))) := by
  filter_upwards [tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol,
    tendsto_currentWindowSymbol hsimple] with P hb hc n j hj p hp m₀ q₀ hq₀ l
  -- the alias is the momentum of a label of the top lattice of a torus of the chain of `j + 1`
  have hx : momentum (aliasLabel ((P.chainScales n m₀).cellNum (j + 1)) q₀ l) =
      reducedAliasMomentum (Blocks.half L (n - j)) p l := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum _ (Nat.succ_le_succ hj)
      (Nat.le_add_left _ _), hq₀, P.chainScales_L, Nat.succ_sub_succ]
  have h := (hc j (m₀ + (n - j)) ((aliasLabel ((P.chainScales n m₀).cellNum (j + 1)) q₀ l).cast
    (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm)).comp (tendsto_add_atTop_nat (n - j))
  rw [Site.momentum_cast, hx] at h
  simpa using (hb n j hj p hp m₀ q₀ hq₀ l).add h

/-- **The symbols of the bare level on the cosets of `p` converge at the aliases** (Supplement
`S-prop:one-loop-window`, Step 2, at the level `0`: the sums "converge to the alias sums of the
symbols of `S-prop:bare-polarisation`"): in the regime, for every step `n + 1`, momentum `p ≢ 0`,
`2p ≢ 0` modulo `2π` of a label of `T^{(n+1)}` on a torus of the chain, and alias `p + 2πl`, the
symbols of `-F_0` on the cosets of `p`, read on the bare level, tend to `Ψ_0(x)` at the momentum
`x = L^{-(n+1)}(p + 2πl)` of the alias: they are the coset sums of the bare tori up to the omitted
points (`tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`), which converge as the sides of the
fine lattices of the chain grow through the sides of the tori of which `x` is a momentum
(`tendsto_bareCosetSymbol`, `Scales.tendsto_cellNum_torusChain_torusSides`). -/
theorem tendsto_windowBareLevelSymbol_reducedAliasMomentum
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ, IsWindowMomentum p →
      ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p →
        ∀ l : Fin 4 → ℤ,
          Tendsto (fun m ↦ P.windowBareLevelSymbol n m p
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l)) atTop
            (𝓝 (bareSymbol G (reducedAliasMomentum (Blocks.half L (n + 1)) p l))) := by
  filter_upwards [tendsto_windowBareLevelSymbol_sub_bareCosetSymbol] with P hb n p hp m₀ q₀ hq₀ l
  -- the alias is the momentum of a label of the fine lattice of a torus of the chain
  have hx : momentum (aliasLabel ((P.chainScales n m₀).cellNum 0) q₀ l) =
      reducedAliasMomentum (Blocks.half L (n + 1)) p l := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum (P.chainScales n m₀) (k := n + 1)
      (Nat.zero_le _) (Nat.le_add_left _ _), hq₀, P.chainScales_L, Nat.sub_zero]
  have hK := Scales.tendsto_cellNum_torusChain_torusSides (n := n) (e := P.e) (hL := P.odd_L)
    (h3 := P.three_le_L) 0 m₀ (aliasLabel ((P.chainScales n m₀).cellNum 0) q₀ l)
  rw [← toLp_momentum, hx] at hK
  have h := (tendsto_bareCosetSymbol G _).comp hK
  rw [← zero_add (bareSymbol G _)]
  exact ((hb n p hp m₀ q₀ hq₀ l).add h).congr fun m ↦ sub_add_cancel _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop

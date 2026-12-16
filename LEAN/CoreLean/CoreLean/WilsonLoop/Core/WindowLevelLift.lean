import CoreLean.WilsonLoop.Core.AliasForm
import CoreLean.WilsonLoop.Core.BarePolarisation
import CoreLean.WilsonLoop.Core.CurrentWindowLimit

/-!
# The terms of the current and the bare part of the window identity, read on their levels

Supplement `S-prop:one-loop-window`, Step 2: "`𝒥^{(j)}` and `-F_0` are functionals of the fields
of the levels `j + 1` and `0` … by `S-lem:level-lift`(iv) their coefficients of the second order
along `U(τ)` are the forms of the second order of their levels evaluated on the lifts
`a_{j+1} Q_{j+1} H_k B` and `a_0 H_k B`, whose quasi-momenta are the aliases `p₀ + l` of `p₀`.
The fields of a level decompose under the translations of `T^{(k)}` … and the sum over the cosets
of `T^{(k)}` is the sum over `l` of the sums of the level at the external momentum `p₀ + l`, over
the quasi-momenta of the level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`.
Besides `ℤ(p₀ + l)` these sums omit a set of points which does not depend on `m` and avoids the
singular points of the integrands of the level … By `S-lem:infinite-volume`, as `m → ∞` these
sums converge to the alias sums of the symbols".

This file splits the argument, for each of the two parts, into the steps of the source:

* **the lift** (`S-lem:level-lift`(iv) on the cosets): on the torus `𝕋_m` of the chain of the step
  `k = n + 1`, the symbol at the plane wave of `q` of the coset sum is `|T^{(k)}|⁻¹` times the form
  of the level on the field `V` of the level which the plane wave induces (`levelField`), with
  the symbols of the functionals of the level formed with the cosets of `p`
  (`windowLevelCurrentTerm`, `windowBareLevelFunctional`); **sorried**;
* **the omitted points**: at the aliases of `p` these symbols differ from the coset sums of the
  level, formed with the cosets of the alias, by terms which tend to `0` along the chain; the coset
  sums of the level `j + 1` are those of the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`,
  which has the same lattice `T^{(j+1)}` (`Scales.cellNum_torusChain_add_sub`), and those of the
  level `0` are those of the bare torus; **sorried**;
* **the convergence**: the coset sums of the levels converge (`tendsto_currentWindowSymbol`,
  `tendsto_bareCosetSymbol`), so that the symbols of the levels converge at the aliases
  (`tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`), and so do the forms
  (`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`).

## Main definitions

* `ZeroCouplingSetting.windowLevelCurrentTerm P n m q j hj`:
  `B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U_{j+1}(e^{iB'}))` on the fields of `T^{(j+1)}`;
  `windowLevelCurrentSymbol P n m j hj p x`: its symbol at the momentum `x` of `T^{(j+1)}`, for the
  label of momentum `p`.
* `ZeroCouplingSetting.windowBareLevelFunctional P n m q`: `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{iB'})` on
  the fields of the fine lattice; `windowBareLevelSymbol P n m p x`: its symbol at the momentum
  `x`.

## Main statements

* `polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge`: `S-lem:level-lift`(iv)
  for the functionals invariant only under the gauge transformations which commute with the
  translations `T_p`, at the average over `T_p` as in the configuration of the window; **sorried**.
* `star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq`,
  `star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq`: the lifts; **sorried**.
* `tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`,
  `tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`: the omitted points; **sorried**.
* `tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`: the symbols of the levels converge at the
  aliases.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-lift`(iv), `S-lem:infinite-volume`,
  `S-prop:current-total` ("The lift"), `S-prop:bare-from-top` ("The lift").
-/

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The momentum of a transported label** is its momentum. -/
@[simp]
theorem Site.momentum_cast {n n' : ℕ} (h : n = n') (x : Site n) :
    momentum (x.cast h) = momentum x := by
  subst h
  rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

section Level

variable (P : ZeroCouplingSetting G L)

/-! ### The functionals of the levels on the cosets of `p` -/

/-- **The term `𝒥^{(j)}` of the current on the cosets of `p`, read on the level `j + 1`**
(Supplement `S-prop:one-loop-window`, Step 2, with `S-lem:level-lift`(iv):
`𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))`): on the torus `𝕋_m` of the chain of the step `n + 1`, for a
label `q` of `T^{(n+1)}` and a level `j ≤ n`, the function
`B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U_{j+1}(e^{iB'}))` of the fields `B'` of `T^{(j+1)}`: the coset sum
`windowCurrentTerm` with the cosets of the characters of `T^{(n+1)}`, at the moved minimiser of
the level (`levelMinimiser`) in place of the configuration of the window. -/
def windowLevelCurrentTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
      (planeWave q) (P.levelMinimiser n m j hj B) j O

/-- **The symbol of the term of the current on the cosets of `p`, read on the level `j + 1`**: the
symbol of `windowLevelCurrentTerm` at the plane wave of the label of momentum `x` of `T^{(j+1)}`,
for the label of momentum `p` of `T^{(n+1)}`; `0` at the momenta of no label. -/
def windowLevelCurrentSymbol (n m j : ℕ) (hj : j ≤ n) (p x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ atMomentum (fun θ ↦ planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ)
    x) p

@[simp]
theorem windowLevelCurrentSymbol_momentum (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (θ : Site ((P.chainScales n m).cellNum (j + 1))) :
    P.windowLevelCurrentSymbol n m j hj (momentum q) (momentum θ) =
      planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ := by
  simp only [windowLevelCurrentSymbol, atMomentum_momentum]

/-- **The functional `-F_0` on the cosets of `p`, read on the bare level** (Supplement
`S-prop:one-loop-window`, Step 2, with `S-lem:level-lift`(iv) at `j = 0`:
`𝔣_0(B') = F(e^{iB'})`): on the torus `𝕋_m` of the chain of the step `n + 1`, for a label `q` of
`T^{(n+1)}`, the function `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{iB'})` of the fields `B'` of the fine
lattice: the coset sum `windowBareFunctional` with the cosets of the characters of `T^{(n+1)}`, at
the configuration `e^{iB'}` in place of the configuration of the window. -/
def windowBareLevelFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  -∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochFunctional n m (P.towerTranslationHom n m) (planeWave q)
      (expField G.lieInput_of_compactSpace 1 B).toConfig 0 O

/-- **The symbol of `-F_0` on the cosets of `p`, read on the bare level**: the symbol of
`windowBareLevelFunctional` at the plane wave of the label of momentum `x` of the fine lattice, for
the label of momentum `p` of `T^{(n+1)}`; `0` at the momenta of no label. -/
def windowBareLevelSymbol (n m : ℕ) (p x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ atMomentum (fun θ ↦ planeWaveSymbol (P.windowBareLevelFunctional n m q) θ)
    x) p

@[simp]
theorem windowBareLevelSymbol_momentum (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (θ : Site ((P.chainScales n m).cellNum 0)) :
    P.windowBareLevelSymbol n m (momentum q) (momentum θ) =
      planeWaveSymbol (P.windowBareLevelFunctional n m q) θ := by
  simp only [windowBareLevelSymbol, atMomentum_momentum]

end Level

/-! ### The lifts -/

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
(`polarisationForm_bondField_eq_symbolForm`). -/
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
  sorry

/-- **The bare part, read on the bare level** (Supplement `S-prop:one-loop-window`, Step 2: "by
`S-lem:level-lift`(iv) their coefficients of the second order along `U(τ)` are the forms of the
second order of their levels evaluated on the lifts … `a_0 H_k B`"; `S-prop:bare-from-top`, "The
lift"): in the regime, on every torus `𝕋_m` of the chain which admits the step `n + 1`, at every
label `q ≠ 0` of `T^{(n+1)}` and for every amplitude `c`,
`c^* Π̂_{-F_0}(q) c = |T^{(n+1)}|⁻¹ R_0(V_0)`, with the form `R_0` (`symbolForm`) of the symbols of
`-F_0` on the cosets of `p`, read on the bare level (`windowBareLevelFunctional`), and the field
`V_0 = a_0 H_k B` of the plane wave `c e^{ip·y}` (`levelField` at the level `0`).

The planned proof: at the level `0` the lift is exact, the configuration of the window being
`U(B) = e^{ia₀𝓗_{n+1}(B)}` with `D(a₀𝓗_{n+1})(0) B = a₀ A_* + dω`
(`exists_piExtend_linearFineLift_planeWaveField`); `-F_0` on the cosets of `p` has a vanishing
derivative at `U = 1` and a polarisation which vanishes on the gradients invariant under `T_p`
(as `fderiv_bareCosetFunctional`, `vanishesOnGradients_bareCosetFunctional` on the bare torus), and
it is invariant under the translations of the fine lattice, so that its polarisation is the form of
its symbol (`polarisationForm_bondField_eq_symbolForm`). -/
theorem star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
              symbolForm (fun θ ↦ planeWaveSymbol (P.windowBareLevelFunctional n m q) θ)
                (levelField (P.chainScales n m) (n + 1) 0 q c) := by
  have _ := @exists_piExtend_linearFineLift_planeWaveField
  have _ := @vanishesOnGradients_bareCosetFunctional
  have _ := @polarisationForm_bondField_eq_symbolForm.{0}
  sorry

/-! ### The omitted points -/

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
those of `ℤx`.  The two sets of omitted points have numbers independent of `m`, and their
difference avoids the singular points `0, -x`, both of which lie in `ℤx` and above `ℤp` (`x` being
an alias of `p`); so the difference is `O(|T^{(j+1)}|⁻¹)`.  At the momenta `x` which are not
aliases of `p` the statement would be false: `-x` is then not above `ℤp`.  The momentum `p` must be
that of a label (so in `(-π, π]^4`): for `p + 2πe` the symbols on the left vanish, while the
alias `l = -e` of `p + 2πe` is the alias `0` of `p` (`reducedAliasMomentum_shift`).

Besides the omitted points, the statement contains an exact comparison of the two sides on each
torus, which the planned proof makes first: the symbol on the left is that of the function
`B' ↦ 𝒥^{(j)}(U_{j+1}(e^{iB'}))` of the level of the chain of the step `n + 1` (the minimiser of
the level, `levelMinimiser`), the coset sum on the right that of the configuration of the window
of the chain of the step `j + 1` (its Landau configuration at the average of the plane wave); they
are related by the change of units between the two chains (`levelMinimiser_eq_cast`,
`levelFunction_eq_comp`, `isDilation_torus_toSeqDom_torusChain`), a gauge transformation and the
averaging of the plane wave.  Stating that exact part on its own needs the Bloch decomposition of
the chain of the step `j + 1` under the translations of the coarser lattice `T^{(n+1)}`, which is
not yet defined. -/
theorem tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p → ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)),
        momentum q₀ = p → ∀ l : Fin 4 → ℤ,
        Tendsto (fun m ↦ P.windowLevelCurrentSymbol n m j hj p
              (reducedAliasMomentum (Blocks.half L (n - j)) p l) -
            P.currentWindowSymbol j (m + (n - j))
              (reducedAliasMomentum (Blocks.half L (n - j)) p l)) atTop (𝓝 0) := by
  have _ := @levelMinimiser_eq_cast
  have _ := @levelFunction_eq_comp
  have _ := @sum_not_mem_zmultiples_planeWave_eq_torusMean.{0}
  sorry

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
`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`, `p` must be the momentum of a label. -/
theorem tendsto_windowBareLevelSymbol_sub_bareCosetSymbol [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ, IsWindowMomentum p →
      ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p →
        ∀ l : Fin 4 → ℤ,
        Tendsto (fun m ↦ P.windowBareLevelSymbol n m p
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l) -
            bareCosetSymbol G ((P.chainScales n m).cellNum 0)
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l))
          atTop (𝓝 0) := by
  have _ := @exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean
  sorry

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

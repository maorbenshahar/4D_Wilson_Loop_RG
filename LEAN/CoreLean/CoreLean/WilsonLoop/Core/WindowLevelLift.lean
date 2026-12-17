import CoreLean.WilsonLoop.Core.AliasForm
import CoreLean.WilsonLoop.Core.BarePolarisation
import CoreLean.WilsonLoop.Core.CoarseCosetFunctional
import CoreLean.WilsonLoop.Core.CoarsePlaneWave
import CoreLean.WilsonLoop.Core.CurrentWindowLimit
import CoreLean.WilsonLoop.Core.LandauLift
import CoreLean.WilsonLoop.Core.OmittedMomenta
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict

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
  (`windowLevelCurrentTerm`, `windowBareLevelFunctional`); at the level `0` this is proved along
  the lift in the Landau gauge (`ZeroCouplingSetting.landauLift`, whose derivative
  `S-lem:level-lift`(ii) is sorried), at the levels `j + 1` it is **sorried**;
* **the omitted points**: at the aliases of `p` these symbols differ from the coset sums of the
  level, formed with the cosets of the alias, by terms which tend to `0` along the chain; the coset
  sums of the level `j + 1` are those of the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`,
  which has the same lattice `T^{(j+1)}` (`Scales.cellNum_torusChain_add_sub`), and those of the
  level `0` are those of the bare torus.  At the level `0` this is proved from the exact form of
  the symbols as sums over the fibres above the cosets `𝒪 ≠ ℤp`
  (`planeWaveSymbol_windowBareLevelFunctional_eq_sum`): the omitted fibres lie on a
  lattice independent of `m` (`Scales.exists_torusMomentum_sub_zsmul_mem_torusMomenta`), so that
  they do not contribute to the limit
  (`tendsto_inv_pow_smul_sum_torusMomentum_of_mem_torusMomenta`); at the levels `j + 1` it is
  **sorried**;
* **the convergence**: the coset sums of the levels converge (`tendsto_currentWindowSymbol`,
  `tendsto_bareCosetSymbol`), so that the symbols of the levels converge at the aliases
  (`tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`), and so do the forms
  (`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`).

## Main definitions

* `ZeroCouplingSetting.windowLevelCurrentTerm P n m q j hj`:
  `B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U_{j+1}(e^{i⟨B'⟩_p}))` on the fields of `T^{(j+1)}`, `⟨B'⟩_p` the
  average over the translations `T_p` (`kerAverage`);
  `windowLevelCurrentSymbol P n m j hj p x`: its symbol at the momentum `x` of `T^{(j+1)}`, for the
  label of momentum `p`.
* `ZeroCouplingSetting.windowBareLevelFunctional P n m q`:
  `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{i⟨B'⟩_p})` on the fields of the fine lattice;
  `windowBareLevelSymbol P n m p x`: its symbol at the momentum `x`.
* `ZeroCouplingSetting.fineTranslationHom P n m`: the translations of `T^{(n+1)}` read on the fine
  lattice.

## Main statements

* `polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge`: `S-lem:level-lift`(iv)
  for the functionals invariant only under the gauge transformations which commute with the
  translations `T_p`, at the average over `T_p` as in the configuration of the window; **sorried**.
* `star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq`: the lift of the levels `j + 1`;
  **sorried**.
* `star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq`: the lift of the level `0`.
* `windowBareLevelFunctional_eq_bareKerFunctional`: the bare level is `bareKerFunctional` along
  `fineTranslationHom`.
* `windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq`: on the fields invariant under the
  translations of a plane wave `θ` above `p`, the bare level is the bare functional at `θ` on the
  fine pairs above the cosets `𝒪 ≠ ℤp`; `analyticAt_windowBareLevelFunctional`: it is analytic.
* `planeWaveSymbol_windowBareLevelFunctional_eq_sum`: the symbols of the bare level on the cosets
  of `p` are sums over the fibres above the cosets `𝒪 ≠ ℤp`.
* `planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional`: on each torus they differ
  from the coset sums of the bare torus by the fibres above `ℤp` outside `ℤθ`.
* `tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`: the omitted points at the level `0`.
* `tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`: the omitted points at the levels
  `j + 1`; **sorried**.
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

/-- **The translations of `T^{(n+1)}` read on the fine lattice** of the torus `𝕋_m` of the chain of
the step `n + 1`: the centres `a ↦ L^{n+1} a` of the cells (`Scales.cellCentreHom_apply`). -/
abbrev fineTranslationHom (n m : ℕ) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+ Site ((P.chainScales n m).cellNum 0) :=
  (P.chainScales n m).cellCentreHom (Nat.zero_le (n + 1)) (P.succ_le_chainScales_k m (Fin.last n))

/-- **The translations of `T^{(n+1)}` on the lattice of the tower at the level `0` are those on the
fine lattice**: `towerTranslationHom n m 0`, which reads the centres of the cells on the lattice
`levelSize n m 0` of upstream's tower, is `fineTranslationHom n m` followed by the identification
of the fine lattice of the chain with that lattice (`Site.castAddEquiv`); the pointwise form through
the centres of the cells is `towerTranslationHom_zero`. -/
theorem towerTranslationHom_zero_eq_comp (n m : ℕ) :
    P.towerTranslationHom n m 0 =
      (Site.castAddEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.zero_le (n + 1))))
        ).toAddMonoidHom.comp (P.fineTranslationHom n m) :=
  dite_eq_left (Nat.zero_le _)

/-- **A label of momentum `p` on every later torus of the chain**: for `m₀ ≤ m` and a label `q₀` of
the lattice `T^{(i)}` of `𝕋_{m₀}`, some label of `T^{(i)}` of `𝕋_m` has the momentum of `q₀`
(`Scales.exists_torusMomentum_eq_torusChain_of_le`). -/
theorem exists_momentum_eq_chainScales_of_le (n i : ℕ) {m₀ m : ℕ} (h : m₀ ≤ m)
    (q₀ : Site ((P.chainScales n m₀).cellNum i)) :
    ∃ q : Site ((P.chainScales n m).cellNum i), momentum q = momentum q₀ :=
  let ⟨q, hq⟩ := Scales.exists_torusMomentum_eq_torusChain_of_le i h q₀
  ⟨q, congrArg WithLp.ofLp hq⟩

/-- **The term `𝒥^{(j)}` of the current on the cosets of `p`, read on the level `j + 1`**
(Supplement `S-prop:one-loop-window`, Step 2, with `S-lem:level-lift`(iv):
`𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))`): on the torus `𝕋_m` of the chain of the step `n + 1`, for a
label `q` of `T^{(n+1)}` and a level `j ≤ n`, the function
`B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U_{j+1}(e^{i⟨B'⟩_p}))` of the fields `B'` of `T^{(j+1)}`: the coset sum
`windowCurrentTerm` with the cosets of the characters of `T^{(n+1)}`, at the moved minimiser of
the level (`levelMinimiser`) in place of the configuration of the window, read at the average
`⟨B'⟩_p` of `B'` over the translations `T_p` of `T^{(n+1)}` with `e^{ip·τ} = 1`, read on the level
(`kerAverage`).

The source evaluates the functionals of the level only on the configurations which the window
induces, which are invariant under `T_p`; there the Bloch blocks of the cosets of `p` are
invariant subspaces of the operators of the level.  The average makes the function see only the
fields `⟨B'⟩_p` invariant under `T_p`, as the average over `T_p` in the configuration of the window
does (`windowConfig`); it fixes the plane waves above `p`, so that it does not change their symbols
(`planeWaveSymbol_comp_kerAverage`).  The configuration `U_{j+1}(e^{i⟨B'⟩_p})` itself
(`levelMinimiser`, in the axial gauge) is invariant under `T_p` only up to a gauge transformation:
the covariance of the minimiser under the translations is open
(`polarisationForm_comp_chainMinimiser_planeWaveField_of_periodicGauge`), and the regularity of
the function at `0`, which its symbols read, rests on it as well. -/
def windowLevelCurrentTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
      (planeWave q)
      (P.levelMinimiser n m j hj (kerAverage _ (P.levelTranslationHom n m j) (planeWave q) B)) j O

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
`T^{(n+1)}`, the function `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{i⟨B'⟩_p})` of the fields `B'` of the fine
lattice: the coset sum `windowBareFunctional` with the cosets of the characters of `T^{(n+1)}`, at
the configuration `e^{i⟨B'⟩_p}` in place of the configuration of the window, `⟨B'⟩_p` the average of
`B'` over the translations `T_p` of `T^{(n+1)}` with `e^{ip·τ} = 1`, read on the fine lattice
(`kerAverage` along `fineTranslationHom`).

As for `windowLevelCurrentTerm`, the average restricts the function to the configurations
invariant under `T_p`, which are those the window induces; off them the Bloch blocks of the cosets
of `p` are not invariant under the Hessian `h(U)`, whose kernel changes at `U = 1`, and the
function need not be of class `C²` at `0`. -/
def windowBareLevelFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  -∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochFunctional n m (P.towerTranslationHom n m) (planeWave q)
      (expField G.lieInput_of_compactSpace 1
        (kerAverage _ (P.fineTranslationHom n m) (planeWave q) B)).toConfig 0 O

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

/-- **The bare level on the cosets of `p` is the functional of the level `0` of the fine lattice**:
the functional of the level `0` of the chain is that of the fine lattice of the tower
(`levelBlochFunctional_zero`), whose translations of `T^{(n+1)}` are those of `fineTranslationHom`
read through the identification of the fine lattice with the lattice `T^{(0)}` of the tower
(`towerTranslationHom_zero_eq_comp`, `blochLevelFunctional_zero_cast`). -/
theorem windowBareLevelFunctional_eq (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace) :
    P.windowBareLevelFunctional n m q B =
      -∑ O ∈ (planeWave q).nonzeroBlochPairs,
        blochLevelFunctional
          (fun _ ↦ bondTranslationRep (P.fineTranslationHom n m) G.lieInput_of_compactSpace)
          (fun _ ↦ siteTranslationRep (P.fineTranslationHom n m) G.lieInput_of_compactSpace)
          (planeWave q)
          (gaugeInvariantHessian G.lieInput_of_compactSpace (expField G.lieInput_of_compactSpace 1
            (kerAverage _ (P.fineTranslationHom n m) (planeWave q) B)).toConfig)
          (fun _ ↦ covariantDerivative G.lieInput_of_compactSpace 1
            (expField G.lieInput_of_compactSpace 1
              (kerAverage _ (P.fineTranslationHom n m) (planeWave q) B)).toConfig)
          (fun _ ↦ LinearMap.id) 0 O := by
  rw [windowBareLevelFunctional]
  refine congrArg Neg.neg (sum_congr rfl fun O _ ↦ ?_)
  refine (P.levelBlochFunctional_zero n m _ _ _ O).trans ?_
  rw [towerTranslationHom_zero_eq_comp]
  exact blochLevelFunctional_zero_cast _ _ _ _ _ _ _ _

/-- **The bare level on the cosets of `p` is the bare functional of the cosets of `ψ_q`, the
translations of `T^{(n+1)}` acting on the fine lattice through `fineTranslationHom`**
(`windowBareLevelFunctional_eq`, `bareKerFunctional`). -/
theorem windowBareLevelFunctional_eq_bareKerFunctional (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.windowBareLevelFunctional n m q =
      bareKerFunctional G.lieInput_of_compactSpace (P.fineTranslationHom n m) (planeWave q) := by
  funext B
  rw [windowBareLevelFunctional_eq]
  rfl

/-- **The bare level on the cosets of `p` is real analytic at `0`**
(`windowBareLevelFunctional_eq_bareKerFunctional`, `analyticAt_bareKerFunctional`). -/
theorem analyticAt_windowBareLevelFunctional (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    AnalyticAt ℝ (P.windowBareLevelFunctional n m q) 0 := by
  rw [windowBareLevelFunctional_eq_bareKerFunctional]
  exact analyticAt_bareKerFunctional _ _ _

/-- **On the fields invariant under the translations `T_θ` of a plane wave above `p`, the bare level
on the cosets of `p` is the bare functional on the fine pairs above the cosets `𝒪 ≠ ℤp`**
(Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union of fibres of that
level"): if `ψ_θ ∘ L^{n+1} = ψ_q`, near `0`, the bare level at the average `P_θ B` over `T_θ` is
`bareCosetFunctionalOn` at `θ` on the pairs of cosets of `ℤψ_θ` above the pairs `𝒪 ≠ ℤψ_q`
(`AddChar.blochPairsAbove`).  The average over `T_p` fixes `P_θ B` (`kerAverage_planeWaveAverage`),
the configuration `e^{i P_θ B}` is fixed by `T_θ` (`translate_bareCosetConfig`), and near `0` the
blocks of `Dᵀ D` and `h + D Dᵀ` on the pairs `𝒪' ≠ ℤψ_θ` are invertible
(`det_blochBlockMap_ne_zero_of_isUnit`), so that each coarse functional is the sum of the fine
functionals above it (`sum_blochLevelFunctional_zero_comp_eq_sum`). -/
theorem windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq (n m : ℕ)
    {q : Site ((P.chainScales n m).cellNum (n + 1))} {θ : Site ((P.chainScales n m).cellNum 0)}
    (hθ : (planeWave θ).compAddMonoidHom (P.fineTranslationHom n m) = planeWave q) :
    P.windowBareLevelFunctional n m q ∘ planeWaveAverage _ θ =ᶠ[𝓝 0]
      bareCosetFunctionalOn G.lieInput_of_compactSpace θ
        (AddChar.blochPairsAbove (P.fineTranslationHom n m) (planeWave θ)
          ((planeWave θ).compAddMonoidHom (P.fineTranslationHom n m)).nonzeroBlochPairs) := by
  set hG := G.lieInput_of_compactSpace
  have hΔ₀ := isCosetOperator_cosetFeynmanOperator hG (AddMonoidHom.id _) (planeWave θ)
  have hΓ₀ := isCosetOperator_cosetGhostOperator hG (AddMonoidHom.id _) (planeWave θ)
  filter_upwards [hΔ₀.eventually_isUnit_bareCosetConfig hG θ,
    hΓ₀.eventually_isUnit_bareCosetConfig hG θ] with x hΔ hu
  have hV := fun y (hy : y ∈ (planeWave θ).ker) ↦ translate_bareCosetConfig hG θ hy x
  rw [Function.comp_apply, windowBareLevelFunctional_eq, kerAverage_planeWaveAverage hθ,
    bareCosetFunctionalOn]
  refine congrArg Neg.neg ?_
  generalize planeWave q = ψ at hθ ⊢
  subst hθ
  exact sum_blochLevelFunctional_zero_comp_eq_sum hG _ hV _ _ fun j' hj' ↦
    det_blochBlockMap_ne_zero_of_isUnit hG hV hu hΔ ((planeWave θ).mem_nonzeroBlochPairs.1
      (AddChar.blochPairsAbove_nonzeroBlochPairs_subset hj')).1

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
`exists_fderiv_landauLift_eq_piExtend`, `S-lem:level-lift`(ii), sorried); the gradient drops out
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
`B' ↦ 𝒥^{(j)}(U_{j+1}(e^{i⟨B'⟩_p}))` of the level of the chain of the step `n + 1` (the minimiser
of the level, `levelMinimiser`), the coset sum on the right that of the configuration of the window
of the chain of the step `j + 1` (its Landau configuration at the average of the plane wave); they
are related by the change of units between the two chains (`levelMinimiser_eq_cast`,
`levelFunction_eq_comp`, `isDilation_torus_toSeqDom_torusChain`), a gauge transformation and the
averaging of the plane wave.  The planned proof follows that of the level `0`
(`tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`): the coarse Bloch blocks of the cosets of
`p` are spanned by the fine blocks of `T^{(j+1)}` above them (`Representation.blochBlock_comp`),
the fibres above `ℤp` outside `ℤx` have momenta on a lattice independent of `m`
(`Scales.exists_torusMomentum_sub_zsmul_mem_torusMomenta` along `T^{(n+1)} → T^{(j+1)}`), and such
fibres do not contribute to the limit
(`tendsto_inv_pow_smul_sum_torusMomentum_of_mem_torusMomenta`; for the coset sums written as the
means `torusMean` of one integrand, `tendsto_torusMean_sub_torusMean`).  Not yet in the library:
the exact form of the symbols of the level `j + 1` as sums over the fibres (the analogue of
`planeWaveSymbol_windowBareLevelFunctional_eq_sum`, through the change of chain), and a symbol of
the integrand of the current terms on the momenta (`IsTorusSymbolOf`, as
`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand` for the bare functional). -/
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
  have _ := @Representation.blochBlock_comp.{0, 0, 0}
  have _ := @Scales.exists_torusMomentum_sub_zsmul_mem_torusMomenta
  have _ := @tendsto_inv_pow_smul_sum_torusMomentum_of_mem_torusMomenta.{0, 0, 0, 0}
  have _ := @tendsto_torusMean_sub_torusMean.{0, 0, 0}
  sorry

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
    ← smul_neg]
  refine congrArg _ ?_
  -- the fibres above the cosets `𝒪 ≠ ℤp` lie outside `ℤψ_θ`
  have hsub : (univ.filter fun χ : AddChar (Site ((P.chainScales n m).cellNum 0)) ℂ ↦
      χ.compAddMonoidHom (P.fineTranslationHom n m) ∉ AddSubgroup.zmultiples (planeWave q)) ⊆
      univ.filter fun χ ↦ χ ∉ AddSubgroup.zmultiples (planeWave θ) := fun χ ↦ by
    simp only [mem_filter, mem_univ, true_and]
    exact fun h hχ ↦ h (hθ ▸ AddChar.compAddMonoidHom_mem_zmultiples _ _ hχ)
  rw [← sum_sdiff hsub, sub_add_cancel_right]
  refine congrArg Neg.neg (sum_equiv planeWaveAddEquiv.toEquiv (fun s ↦ ?_) fun _ _ ↦ rfl).symm
  simp only [mem_filter, mem_univ, true_and, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    planeWaveAddEquiv_apply]
  exact ⟨fun h ↦ mem_sdiff.2 (by simpa using h), fun h ↦ by simpa using mem_sdiff.1 h⟩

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
(`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`), and their momenta are `k x` modulo
`(2π/L^{n+1})ℤ^4` (`Scales.exists_torusMomentum_sub_zsmul_mem_torusMomenta`), so that they lie on
the momenta of the fine lattice of `𝕋_{m₀}`, a lattice independent of `m`; so the difference
tends to `0` (`tendsto_inv_pow_smul_sum_torusMomentum_of_mem_torusMomenta`). -/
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
  -- the alias of a label of momentum `p` has the momentum `x` on the fine lattice
  have hx (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (hq : momentum q = p) :
      momentum (aliasLabel ((P.chainScales n m).cellNum 0) q l) = x := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum (P.chainScales n m) (k := n + 1)
      (Nat.zero_le _) (Nat.le_add_left _ _), hq, P.chainScales_L, Nat.sub_zero]
  -- on the tori `m ≥ m₀`, a label `q m` of momentum `p`, and its alias `θ m` of momentum `x`
  have hlabel (m : ℕ) :
      ∃ q : Site ((P.chainScales n m).cellNum (n + 1)), m₀ ≤ m → momentum q = p := by
    by_cases hm : m₀ ≤ m
    · obtain ⟨q, hq⟩ := P.exists_momentum_eq_chainScales_of_le n (n + 1) hm q₀
      exact ⟨q, fun _ ↦ hq.trans hq₀⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose q hq using hlabel
  set θ := fun m ↦ aliasLabel ((P.chainScales n m).cellNum 0) (q m) l
  have hθq (m : ℕ) :
      (planeWave (θ m)).compAddMonoidHom (P.fineTranslationHom n m) = planeWave (q m) := by
    rw [Scales.planeWave_comp_cellCentreHom]
    exact congrArg planeWave (funext (castHom_aliasLabel _ (q m) l))
  have hθx (m : ℕ) (hm : m₀ ≤ m) : torusMomentum (θ m) = WithLp.toLp 2 x := by
    rw [← toLp_momentum, hx m (q m) (hq m hm)]
  -- the sides of the fine lattices
  set K : ℕ → ℕ+ := fun m ↦ ⟨(P.chainScales n m).cellNum 0, NeZero.pos _⟩
  have hK : Tendsto K atTop atTop := tendsto_atTop.2 fun b ↦
    (tendsto_atTop.1 (Scales.tendsto_cellNum_torusChain (hL := P.odd_L) (h3 := P.three_le_L)
      (n := n) (e := P.e) 0) b).mono fun m hm ↦ (PNat.coe_le_coe _ _).1 hm
  -- the labels omitted on one side only have momenta on the lattice of the fine lattice of `𝕋_{m₀}`
  have hD : ∀ᶠ m in atTop, ∀ s ∈ (univ.filter fun s : Site ((P.chainScales n m).cellNum 0) ↦
      planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) ∧
        (planeWave s).compAddMonoidHom (P.fineTranslationHom n m) ∈
          AddSubgroup.zmultiples (planeWave (q m))),
      torusMomentum s ∈ torusMomenta (Fin 4) ((P.chainScales n m₀).cellNum 0) := by
    filter_upwards [eventually_ge_atTop m₀] with m hm s hs
    obtain ⟨k, hk⟩ := (P.chainScales n m).exists_torusMomentum_sub_zsmul_mem_torusMomenta
      (Nat.zero_le _) (P.succ_le_chainScales_k m (Fin.last n)) (s := s) (θ := θ m)
      (by rw [hθq]; exact (mem_filter.1 hs).2.2)
    have hL : (P.chainScales n m).L ^ (n + 1 - 0) ∣ (P.chainScales n m₀).cellNum 0 := by
      have h := (P.chainScales n m₀).L_pow_sub_mul_cellNum (Nat.zero_le (n + 1))
        ((P.succ_le_chainScales_k m₀ (Fin.last n)).trans (Nat.le_add_left _ _))
      rw [P.chainScales_L] at h ⊢
      exact Dvd.intro _ h
    have hx₀ : WithLp.toLp 2 x ∈ torusMomenta (Fin 4) ((P.chainScales n m₀).cellNum 0) := by
      rw [← hx m₀ q₀ hq₀, toLp_momentum]
      exact torusMomentum_mem_torusMomenta _
    have h := add_mem (torusMomenta_le_of_dvd hL hk) (zsmul_mem hx₀ k)
    rwa [hθx m hm, sub_add_cancel] at h
  have h := (tendsto_inv_pow_smul_sum_torusMomentum_of_mem_torusMomenta (𝕜 := ℂ) hK _ hD
    fun y ↦ M y (WithLp.toLp 2 x)).neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop m₀, hK.eventually hM.eventually_apply_torusMomentum]
    with m hm hMm
  have hq0 : q m ≠ 0 := hp.label_ne_zero (hq m hm)
  have hθ0 : θ m ≠ 0 := aliasLabel_ne_zero (Scales.cellNum_dvd_cellNum _ (Nat.zero_le (n + 1))
    ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))) hq0 l
  have e₁ : P.windowBareLevelSymbol n m p x =
      planeWaveSymbol (P.windowBareLevelFunctional n m (q m)) (θ m) := by
    rw [← hq m hm, ← hx m (q m) (hq m hm), windowBareLevelSymbol_momentum]
  have e₂ : bareCosetSymbol G ((P.chainScales n m).cellNum 0) x =
      planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace (θ m)) (θ m) := by
    rw [← hx m (q m) (hq m hm), bareCosetSymbol, atMomentum_momentum]
    exact ite_eq_right_of_eq_false _ _ (eq_false hθ0)
  rw [e₁, e₂, P.planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional n m (q m) (θ m)
    (hθq m), Fintype.card_fin]
  refine congrArg Neg.neg (congrArg _ (sum_congr rfl fun s hs ↦ ?_))
  rw [← hθx m hm]
  refine hMm (θ m) hθ0 s fun h' ↦ (mem_filter.1 hs).2.1 ?_
  exact planeWave_mem_zmultiples_iff.2 h'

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

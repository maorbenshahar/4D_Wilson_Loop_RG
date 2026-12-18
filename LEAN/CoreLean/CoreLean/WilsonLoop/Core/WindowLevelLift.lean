import CoreLean.WilsonLoop.Core.AliasForm
import CoreLean.WilsonLoop.Core.BarePolarisation
import CoreLean.WilsonLoop.Core.CoarseCosetFunctional
import CoreLean.WilsonLoop.Core.CoarsePlaneWave
import CoreLean.WilsonLoop.Core.CurrentWindowLimit
import CoreLean.WilsonLoop.Core.OmittedMomenta
import CoreLean.WilsonLoop.Core.PlaneWaveLift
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
  (`windowLevelCurrentTerm`, `windowBareLevelFunctional`); this step is in
  `Core/WindowLift.lean`;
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
  `B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U^L_{j+1}(⟨B'⟩_p))` on the fields of `T^{(j+1)}`, with the
  configuration `U^L_{j+1}` of the level in the Landau gauge (`levelLandauConfig`; the moved
  minimiser of the level in the axial gauge is written `U_{j+1}(e^{iB'})`) and the average
  `⟨B'⟩_p` over the translations `T_p` (`kerAverage`);
  `windowLevelCurrentSymbol P n m j hj p x`: its symbol at the momentum `x` of `T^{(j+1)}`, for the
  label of momentum `p`.
* `ZeroCouplingSetting.windowBareLevelFunctional P n m q`:
  `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{i⟨B'⟩_p})` on the fields of the fine lattice;
  `windowBareLevelSymbol P n m p x`: its symbol at the momentum `x`.
* `ZeroCouplingSetting.fineTranslationHom P n m`: the translations of `T^{(n+1)}` read on the fine
  lattice.

## Main statements

* `isLevelFunction_windowLevelCurrentTerm`: the term of the current, read on the level `j + 1`, is
  a function of the level which its symbols read (`IsLevelFunction`), from its regularity, its
  invariance under the constant gauge transformations, the vanishing of its polarisation on the
  gradients and its translation invariance (`contDiffAt_windowLevelCurrentTerm`,
  `windowLevelCurrentTerm_comp_adField`, `vanishesOnGradients_windowLevelCurrentTerm`,
  `isTranslationInvariantCoeff_windowLevelCurrentTerm`; all four **sorried**).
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

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-lift`(iv), `S-lem:infinite-volume`.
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
`B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U^L_{j+1}(⟨B'⟩_p))` of the fields `B'` of `T^{(j+1)}`: the coset sum
`windowCurrentTerm` with the cosets of the characters of `T^{(n+1)}`, at the configuration
`U^L_{j+1}(⟨B'⟩_p)` in the Landau gauge of the data `e^{i⟨B'⟩_p}` of the level
(`levelLandauConfig`) in place of the configuration of the window, `⟨B'⟩_p` the average of `B'`
over the translations `T_p` of `T^{(n+1)}` with `e^{ip·τ} = 1`, read on the level (`kerAverage`).
At the last level `j = n` the configuration is that of the window (`chainLandauConfig`).

The source reads `F` at the moved minimiser `U_{j+1}(e^{iB'})` of the level in the axial gauge, of
which `U^L_{j+1}(B')` is a transform by a gauge transformation with values in `G`
(`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`), and `F` is invariant under these
in the source.  The coset sums are invariant only under the gauge transformations which commute
with `T_p`, and the configuration in the Landau gauge, unlike the minimiser in the axial gauge,
commutes with the translations of `T^{(j+1)}` (`levelLandauConfig_translate`), so that it is
invariant under `T_p` at the fields invariant under `T_p`, as the configuration of the window is
(`S-lem:top-taylor`(i)).  The source evaluates the functionals of the level only on the
configurations which the window induces, which are invariant under `T_p`; there the Bloch blocks of
the cosets of `p` are invariant subspaces of the operators of the level.  The average makes the
function see only the fields `⟨B'⟩_p` invariant under `T_p`, as the average over `T_p` in the
configuration of the window does (`windowConfig`); it fixes the plane waves above `p`, so that it
does not change their symbols (`planeWaveSymbol_comp_kerAverage`). -/
def windowLevelCurrentTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
      (planeWave q)
      (P.levelLandauConfig n m j hj (kerAverage _ (P.levelTranslationHom n m j) (planeWave q) B))
      j O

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

/-! ### The term of the current, a function of the level which its symbols read -/

/-- **The term of the current, read on the level `j + 1`, is of class `C²` at `0`** (Supplement
`S-prop:current-total`, "The lift", and `S-lem:level-lift`(iv), the hypothesis that `𝔣_{j+1}` is
twice continuously differentiable near `0`): in the regime, on every torus of the chain which admits
the step `n + 1`, at every label `q` of `T^{(n+1)}` and every level `j ≤ n`.

**Sorried.**  The planned proof is that of the window (`contDiffAt_windowCurrentTerm`), at the
configuration of the level `U^L_{j+1}(⟨B'⟩_p)` in place of `U(⟨B⟩_p)`: each term is
`log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` (`levelBlochCurrentTerm_eq`), the logarithms of the
normalisations are analytic at `0` (`analyticAt_levelBlochLogNormalisation`, the configuration
being `1` at `0`, analytic, and with values in `G` near `0`:
`eventually_isGField_levelLandauConfig`)
and so are the closed forms of the functionals of the levels on the cosets `𝒪 ≠ ℤp`, the
operators of the levels commuting with `T_p` (`eventually_act_levelLandauConfig_eq_self`).  Not
yet in the library: the analyticity of `U^L_{j+1}(B')` at `0` and the analyticity of the closed
forms at it, which are stated for the last level (`eventually_analyticAt_chainLandauConfig`,
`eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`). -/
theorem contDiffAt_windowLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
          ContDiffAt ℝ 2 (P.windowLevelCurrentTerm n m q j hj) 0 := by
  sorry

/-- **The term of the current, read on the level `j + 1`, is invariant under the constant gauge
transformations** (Supplement `S-prop:current-total`, "The lift": "the functional `𝒥^{(j)}` is
invariant under the gauge transformations with values in `G`"; with step (c) of the proof of
`S-prop:current-terms`, so that its derivative at `0` vanishes): in the regime, on every torus of
the chain which admits the step `n + 1`, at every label `q` of `T^{(n+1)}`, every level `j ≤ n` and
every `w ∈ G`, `𝔣_{j+1}(Ad_w B') = 𝔣_{j+1}(B')` for `B'` near `0`.

**Sorried.**  The planned proof: the average over `T_p` commutes with `Ad_w`; the configuration of
the level in the Landau gauge is covariant, `U^L_{j+1}(Ad_w B') = U^L_{j+1}(B')^w` near `0` (Core
`thm:background-field` at the trivial base, its uniqueness clause with
`RetainedVariational.exists_trivialLandauField_spec`, as `levelMinimiserField_adField` for the
minimiser); and the coset sums of `𝒥^{(j)}` are invariant under the gauge transformations which
commute with `T_p` (Supplement `S-eq:current-term-determinant`, the operators of the levels at
`U^w` being conjugate to those at `U` by `Ad_w`, which commutes with `T_p` and so preserves the
Bloch blocks of the cosets, as for `bareLevelFunctional_toConfig_gauge`). -/
theorem windowLevelCurrentTerm_comp_adField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n)
          (w : G.carrier),
          P.windowLevelCurrentTerm n m q j hj ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
            P.windowLevelCurrentTerm n m q j hj := by
  sorry

/-- **The polarisation of the term of the current, read on the level `j + 1`, vanishes on the
gradients** (Supplement `S-prop:current-total`, "The lift": "its polarisation has the symbol
`Π^{(j)}_𝒥`, which annihilates the pure gauge fields, by steps (e) and (f)" of the proof of
`S-prop:current-terms`; `S-lem:level-lift`(iv), the hypothesis `Π_j(dλ, ·) = 0`): in the regime,
for a simple group, on every torus of the chain which admits the step `n + 1`, at every label `q`
of `T^{(n+1)}` and every level `j ≤ n`.

**Sorried.**  The planned proof is that of the bare level (`vanishesOnGradients_bareKerFunctional`):
the Ward identity for the subgroup `T_p` (`polarisation_bondGradient_eq_zero_of_gauge`), from the
invariance of the coset sums of `𝒥^{(j)}` at `U^L_{j+1}(⟨B'⟩_p)` under the gauge transformations of
the level which commute with `T_p`, and the vanishing of the derivative at `0`
(`windowLevelCurrentTerm_comp_adField`, `fderiv_eq_zero_of_comp_adField`).  Not yet in the library:
the covariance of `U^L_{j+1}` under the gauge transformations of the data of the level, and the
invariance of the coset sums of the current. -/
theorem vanishesOnGradients_windowLevelCurrentTerm [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
          VanishesOnGradients (P.windowLevelCurrentTerm n m q j hj) := by
  sorry

/-- **The coefficients of the term of the current, read on the level `j + 1`, are translation
invariant** (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level decompose under
the translations of `T^{(k)}`", and `S-sec:symbols`, where the polarisation of a level is
represented by its symbol): in the regime, on every torus of the chain which admits the step
`n + 1`, at every label `q` of `T^{(n+1)}` and every level `j ≤ n`, the function `𝔣_{j+1}` is
invariant near `0` under the translations of `T^{(j+1)}`.

**Sorried.**  The planned proof is that of the bare level
(`isTranslationInvariantCoeff_bareKerFunctional`): the average over `T_p` commutes with the
translations (`kerAverage_fieldEquiv_translation`), the configuration of the level commutes with
them near `0` (`levelLandauConfig_translate`), and the coset sums of `𝒥^{(j)}` are invariant under
the translations of the configuration, which commute with `T_p` and conjugate the operators of the
levels (as `bareLevelFunctional_translate`, through `sumBlochLevelFunctional_of_isometry`).  Not
yet in the library: the translation covariance of the operators of all the levels of the chain and
the invariance of the coset sums of the current under it. -/
theorem isTranslationInvariantCoeff_windowLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
          IsTranslationInvariantCoeff (P.windowLevelCurrentTerm n m q j hj) := by
  sorry

/-- **The term of the current, read on the level `j + 1`, is a function of the level which its
symbols read** (Supplement `S-prop:current-total`, "The lift", the hypotheses of
`S-lem:level-lift`(iv); `IsLevelFunction`): in the regime, for a simple group, on every torus of the
chain which admits the step `n + 1`, at every label `q` of `T^{(n+1)}` and every level `j ≤ n`
(`contDiffAt_windowLevelCurrentTerm`, `windowLevelCurrentTerm_comp_adField`,
`vanishesOnGradients_windowLevelCurrentTerm`,
`isTranslationInvariantCoeff_windowLevelCurrentTerm`). -/
theorem isLevelFunction_windowLevelCurrentTerm [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
          IsLevelFunction (P.windowLevelCurrentTerm n m q j hj) := by
  filter_upwards [contDiffAt_windowLevelCurrentTerm, windowLevelCurrentTerm_comp_adField,
    vanishesOnGradients_windowLevelCurrentTerm hsimple,
    isTranslationInvariantCoeff_windowLevelCurrentTerm] with P hC hinv hgrad hT n m hm q j hj
  exact ⟨hC n m hm q j hj, hinv n m hm q j hj, hgrad n m hm q j hj, hT n m hm q j hj⟩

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
`B' ↦ 𝒥^{(j)}(U^L_{j+1}(⟨B'⟩_p))` of the level of the chain of the step `n + 1` (the configuration
of the level in the Landau gauge, `levelLandauConfig`), the coset sum on the right that of the
configuration of the window of the chain of the step `j + 1` (its Landau configuration at the
average of the plane wave); they are related by the change of units between the two chains (as
for the minimisers: `levelMinimiser_eq_cast`, `levelFunction_eq_comp`,
`isDilation_torus_toSeqDom_torusChain`) and the averaging of the plane wave.  The planned proof
follows that of the level `0`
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

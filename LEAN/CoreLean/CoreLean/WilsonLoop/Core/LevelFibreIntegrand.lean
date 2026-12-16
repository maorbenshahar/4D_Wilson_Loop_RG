import CoreLean.WilsonLoop.Core.BlochFibreIntegrand
import CoreLean.WilsonLoop.Core.FieldComplexification
import CoreLean.WilsonLoop.Core.LevelCosetOperators

/-!
# The one-loop integrand of the functionals of the levels

Supplement `S-sec:symbols` ("Symbols") and `S-prop:top-level`: on the torus `𝕋_m` of the chain of
the step `n + 1`, at the label `q` of a momentum `p` of the top lattice `T^{(n+1)}`, the coset sum
of the functional of the level `j ≤ n + 1`, `Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(B))` at the configuration
`U(B)` in the Landau gauge (`chainLandauConfig`) of the fields `B` averaged over `T_p`, is near
`B = 0` the combination

`-½ Σ_{𝒪 ≠ ℤp} log det S̃_j(U(B))_𝒪 - ½ Σ_{𝒪 ≠ ℤp} log det Γ̃_j(U(B))_𝒪`

of coset sums of `log det` of the covariance and the ghost operator of the cosets
(`cosetLevelCovariance`, `cosetLevelGhost`, `levelBlochFeynmanFunctional_eq_log_det`).  Both are
analytic families of operators of `B`, invertible at `B = 0`, which commute with `T_p` at the
fields fixed by `T_p`.  For such a family the coset sum of `log det` has its one-loop integrand as
sum over the fibres (`hasPlaneWaveFibreSum_sum_log_det_chainLandauFamily`, from
`hasPlaneWaveFibreSum_sum_log_det_of_isUnit`).  So the coset sum of the functional of the level `j`
has the sum over the fibres `χ ∉ ℤψ_q` of the combination `levelFibreIntegrand` of the integrands
of the two families (`eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional`): the
symbol of `S-sec:symbols`, `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, with an explicit integrand.

## Main definitions

* `ZeroCouplingSetting.chainLandauFamily P n m A B`: the family `B ↦ A(U(B))` of an operator `A`
  of the configurations of the chain.
* `ZeroCouplingSetting.levelCovarianceFamily`, `ZeroCouplingSetting.levelGhostFamily`: the
  families of the covariance and the ghost operator of the cosets of the level `j`.
* `ZeroCouplingSetting.levelFibreIntegrand P n m q j χ`: the one-loop integrand of the functional
  of the level `j` at the fibre `χ`.

## Main statements

* `ZeroCouplingSetting.hasPlaneWaveFibreSum_sum_log_det_chainLandauFamily`: the coset
  sum of `log det` of the family of an operator which is analytic at `U(0) = 1`, invertible there
  and commutes with `T_p` at the configurations fixed by `T_p` has its one-loop integrand as sum
  over the fibres.
* `ZeroCouplingSetting.eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional`:
  **`Π̂_{F_j}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_j(χ)`** for the coset sum of the functional of the level
  `j`, `𝓜_j = levelFibreIntegrand`.

## Implementation notes

* `levelFibreIntegrand` is read off the Bloch forms of the representative `S̃_j`, `Γ̃_j` of the
  closed form `S-eq:two-brackets`, not symmetrised.  It is not the source's integrand fibre by
  fibre.  By a hand estimate, not checked in Lean: the block of `Γ̃_j(1)` vanishes to order `4`
  at the fibre `p' → 0` (the block of `S̃_j(1)⁻¹` is of order `|p'|²` and that of `D̄_j(1)` of
  order `|p'|`), while the first derivative `D̄¹[B]ω(c) = i[B(c), ω(c₊)]` of `D̄_j` contains no
  difference, so that the vertex and the bubble of `Γ̃_j` carry the terms
  `D̄¹ᵀ (S̃⁻¹ - S̃⁻¹ D̄ Γ̃⁻¹ D̄ᵀ S̃⁻¹) D̄¹` against `Γ̃_j(1)⁻¹`, of order `|p'|⁻⁴`, which need not
  cancel fibre by fibre.  The source's integrand (from
  `S-eq:top-split` of `S-prop:top-level`, on the fixed transverse space `T₀ = (ran D̄₀)^⊥`, where
  the coarse term is `-Tr(P_T D̄¹ (D̄₀ᵀ D̄₀)⁻¹ D̄¹ᵀ P_T)`) has the same sum over the fibres and
  singularities of degree at most `2`, so the statements about the means over the momenta are
  about the sums, as for the bare functional (`Core/BareFibreIntegrand.lean`).

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:two-brackets`, `S-prop:top-level`,
  `S-prop:one-loop-window` (Step 1), `S-lem:infinite-volume`.
-/

open Filter Finset LinearMap Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The families of the top lattice -/

/-- **The family of an operator of the configurations of the chain along the fields of the top
lattice**: `B ↦ A(U(B))`, the operator `A` at the configuration `U(B)` in the Landau gauge of the
top level (`chainLandauConfig`), as a continuous linear map.  The covariance and the ghost
operator of the cosets of the levels give the families of the functionals of the levels
(`levelCovarianceFamily`, `levelGhostFamily`); this is the analogue on the chain of `bareFamily`. -/
def chainLandauFamily {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (n m : ℕ) (A : Config N (P.chainScales n m).size → Module.End ℝ V)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (A (P.chainLandauConfig n m B))

variable {P}

/-- **A coset sum of `log det` of the family of an operator of the chain has its one-loop
integrand as sum over the fibres** (Supplement `S-sec:symbols`, "Cosets" and "Symbols"): on a
torus of the chain where `U(0) = 1` and `U(B)` is fixed by the translations of `T^{(n+1)}` which
fix `B`, for `B` near `0`, at a label `q` of `T^{(n+1)}`, for an operator `A` of the
configurations which is analytic along `U(B)` at `B = 0`, invertible at `U = 1` and commutes with
`T_p` at the configurations fixed by the translations of `T_p`,
`B ↦ Σ_{𝒪 ≠ ℤp} log det A(U(P_q B))_𝒪` is of class `C²` at `0` and its symbol at `q` is
`K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_A(χ)` (`hasPlaneWaveFibreSum_sum_log_det_of_isUnit`).  In the regime the
two conditions on `U` hold (`eventually_analyticAt_chainLandauConfig`,
`eventually_act_levelLandauConfig_eq_self`). -/
theorem hasPlaneWaveFibreSum_sum_log_det_chainLandauFamily {n m : ℕ}
    (h1 : P.chainLandauConfig n m 0 = 1)
    (hinv : ∀ᶠ B in 𝓝 0, ∀ a : Site ((P.chainScales n m).cellNum (n + 1)),
      (LatticeSymm.translation a).fieldEquiv (LieSpace G.lieInput_of_compactSpace) B = B →
        P.IsTopTranslationInvariant n m (P.chainLandauConfig n m B) a)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    {ρ : Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) V}
    {σ : Representation ℂ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) W}
    {e : RealForm V W} (hρσ : e.IsComplexification ρ σ)
    {A : Config N (P.chainScales n m).size → Module.End ℝ V}
    (hA : ∀ f, AnalyticAt ℝ (fun B ↦ A (P.chainLandauConfig n m B) f) 0) (hu : IsUnit (A 1))
    (hk : ∀ U, (∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m U y) →
      ρ.IsKerIntertwining ρ (planeWave q) (A U)) :
    HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
      Real.log (LinearMap.det (blochBlockMap ρ ρ (planeWave q)
        (P.chainLandauFamily n m A (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B) :
          V →ₗ[ℝ] V) O))) q
      (blochFibreIntegrand σ e (Ring.inverse (P.chainLandauFamily n m A 0))
        (P.chainLandauFamily n m A) q) := by
  have hP : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  refine hasPlaneWaveFibreSum_sum_log_det_of_isUnit hρσ
    (analyticAt_toContinuousLinearMap_iff.2 hA).contDiffAt ?_ ?_
  · filter_upwards [hP.eventually hinv] with B hB
    exact hk _ fun y hy ↦ hB y (fieldEquiv_translation_planeWaveAverage hy B)
  · change IsUnit (LinearMap.toContinuousLinearMap (A (P.chainLandauConfig n m 0)))
    rw [h1]
    exact hu.map (Module.End.toContinuousLinearMap V)

/-- **The family of an operator invertible at `U = 1` stays invertible at `U(P_q B)` for `B` near
`0`** (`eventually_isUnit_of_analyticAt`), when it is analytic along `U(B)` at `B = 0` and
`U(0) = 1`. -/
theorem eventually_isUnit_chainLandauConfig_planeWaveAverage {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n m : ℕ}
    (h1 : P.chainLandauConfig n m 0 = 1) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    {A : Config N (P.chainScales n m).size → Module.End ℝ V}
    (hA : ∀ f, AnalyticAt ℝ (fun B ↦ A (P.chainLandauConfig n m B) f) 0) (hu : IsUnit (A 1)) :
    ∀ᶠ B in 𝓝 0, IsUnit (A (P.chainLandauConfig n m
      (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B))) :=
  eventually_isUnit_of_analyticAt
    (fun f ↦ (hA f).comp_of_eq
      ((planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).analyticAt 0) (map_zero _))
    (by rwa [map_zero, h1])

/-! ### The families of the levels -/

variable (P)

/-- **The covariance family of the level `j` at `q`**: `B ↦ S̃_j(U(B))`, the family
(`chainLandauFamily`) of the covariance of the cosets of the plane wave of `q`
(`cosetLevelCovariance`). -/
abbrev levelCovarianceFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  P.chainLandauFamily n m (P.cosetLevelCovariance n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The ghost family of the level `j` at `q`**: `B ↦ Γ̃_j(U(B))`, the family
(`chainLandauFamily`) of the ghost operator of the cosets of the plane wave of `q`
(`cosetLevelGhost`). -/
abbrev levelGhostFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  P.chainLandauFamily n m (P.cosetLevelGhost n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The one-loop integrand of the functional of the level `j`** at the plane wave of `q` and
the fibre `χ` (Supplement `S-sec:symbols`, "Symbols", `S-eq:two-brackets`):
`-½ 𝓜_{S̃_j}(χ) - ½ 𝓜_{Γ̃_j}(χ)`, the combination of the one-loop integrands
(`blochFibreIntegrand`) of the covariance and ghost families of the level `j`, with the inverses of
their values at `B = 0` as block inverses, on the complex fields of the level `j` with the
translations `ψ_j` of `T^{(n+1)}`.

It is the integrand of the representative `S̃_j`, `Γ̃_j` of `S-eq:two-brackets`, not symmetrised;
only its sum over the fibres `χ ∉ ℤψ_q` is canonical (see the implementation notes of the
module). -/
def levelFibreIntegrand (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • blochFibreIntegrand
      (complexBondTranslationRep ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _))
        G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelCovarianceFamily n m q j 0)) (P.levelCovarianceFamily n m q j) q χ +
    (-1 / 2 : ℝ) • blochFibreIntegrand
      (complexSiteTranslationRep ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _))
        G.lieInput_of_compactSpace)
      (RealForm.piLp (fun _ : Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace) 2)
      (Ring.inverse (P.levelGhostFamily n m q j 0)) (P.levelGhostFamily n m q j) q χ

/-- **The coset sum of the functional of a level has its one-loop integrand as sum over the
fibres** (Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`, for the
functionals of the levels of `S-eq:two-brackets`): in the regime, on every torus of the chain which
admits the step `n + 1`, at every label `q` of `T^{(n+1)}` and every level `j ≤ n + 1`,
`B ↦ Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(P_q B))`, with `F_{j,𝒪}` in the closed form
`-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)` (`levelBlochFeynmanFunctional`), is of class `C²` at
`0` and its symbol at `q` is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_j(χ)` for `𝓜_j = levelFibreIntegrand`.

Near `0` it is `-½ Σ_𝒪 log det S̃_{j,𝒪} - ½ Σ_𝒪 log det Γ̃_{j,𝒪}` at `U(P_q B)`
(`levelBlochFeynmanFunctional_eq_log_det`, the operators of the cosets being invertible near `0`,
`eventually_isUnit_chainLandauConfig_planeWaveAverage`), and both families have their integrands
as sums over the fibres (`hasPlaneWaveFibreSum_sum_log_det_chainLandauFamily`). -/
theorem eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          HasPlaneWaveFibreSum (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
            P.levelBlochFeynmanFunctional n m
              (fun j ↦ (P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) (planeWave q)
              (P.chainLandauConfig n m
                (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B)) j O) q
            (P.levelFibreIntegrand n m q j) := by
  filter_upwards [eventually_analyticAt_chainLandauConfig, eventually_act_levelLandauConfig_eq_self,
    eventually_surjective_seqComp_chainLevelStep_chainLandauConfig]
    with P hA hinv hsurj n m hm q j hj
  set θ := AddMonoidHom.id (Site ((P.chainScales n m).cellNum (n + 1)))
  have h1 := (hA n m).1
  have hV := (hA n m).2
  have hQ : Function.Surjective (seqComp (P.chainLevelStep n m 1) j) := by
    simpa only [h1] using (hsurj n m hm).self_of_nhds j hj
  -- the two families have their integrands as sums over the fibres
  have hi : ∀ᶠ B in 𝓝 0, ∀ a, (LatticeSymm.translation a).fieldEquiv
      (LieSpace G.lieInput_of_compactSpace) B = B →
        P.IsTopTranslationInvariant n m (P.chainLandauConfig n m B) a :=
    hinv n m hm n le_rfl
  have hS := hasPlaneWaveFibreSum_sum_log_det_chainLandauFamily h1 hi q
    (isComplexification_bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace)
    (analyticAt_cosetLevelCovariance_apply θ (planeWave q) hV h1 hj)
    (isUnit_cosetLevelCovariance_one θ (planeWave q) hQ)
    fun U hU ↦ isKerIntertwining_cosetLevelCovariance (θ := θ) hU hj
  have hΓ := hasPlaneWaveFibreSum_sum_log_det_chainLandauFamily h1 hi q
    (isComplexification_siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace)
    (analyticAt_cosetLevelGhost_apply θ (planeWave q) hV h1 hj hQ)
    (isUnit_cosetLevelGhost_one θ (planeWave q) hj hQ)
    fun U hU ↦ isKerIntertwining_cosetLevelGhost (θ := θ) hU hj
  refine ((hS.const_mul (-1 / 2)).add (hΓ.const_mul (-1 / 2))).congr ?_
  -- near `0`, the functional is the combination of the two coset sums
  have hP : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [hP.eventually hi,
    eventually_isUnit_chainLandauConfig_planeWaveAverage h1 q
      (A := P.chainCosetGhostOperator n m θ (planeWave q))
      (analyticAt_chainCosetGhostOperator_apply θ (planeWave q) hV)
      (isUnit_chainCosetGhostOperator_one θ (planeWave q)),
    eventually_isUnit_chainLandauConfig_planeWaveAverage h1 q
      (A := P.chainCosetFeynmanOperator n m θ (planeWave q))
      (analyticAt_chainCosetFeynmanOperator_apply θ (planeWave q) hV h1)
      (isUnit_chainCosetFeynmanOperator_one θ (planeWave q)),
    eventually_isUnit_chainLandauConfig_planeWaveAverage h1 q
      (A := (P.cosetLevelCovariance n m θ (planeWave q) · j))
      (analyticAt_cosetLevelCovariance_apply θ (planeWave q) hV h1 hj)
      (isUnit_cosetLevelCovariance_one θ (planeWave q) hQ)] with B hB hu hΔ hSu
  have hU : ∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m
      (P.chainLandauConfig n m (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B))
      (θ y) :=
    fun y hy ↦ hB y (fieldEquiv_translation_planeWaveAverage hy B)
  rw [Finset.sum_congr rfl fun O hO ↦ levelBlochFeynmanFunctional_eq_log_det hU hj hu hΔ hSu
    ((planeWave q).mem_nonzeroBlochPairs.1 hO).1]
  simp only [Pi.add_apply, chainLandauFamily, LinearMap.coe_toContinuousLinearMap, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun O _ ↦ by ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop

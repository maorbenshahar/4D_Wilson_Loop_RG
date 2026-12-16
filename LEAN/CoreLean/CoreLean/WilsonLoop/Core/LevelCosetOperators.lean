import CoreLean.WilsonLoop.Core.CosetOperators
import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
import CoreLean.WilsonLoop.Core.LevelLinearSetting
import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The operators of the cosets of the levels of the chain

Supplement `S-sec:symbols`, "Cosets", and `S-eq:two-brackets`: on a coset `𝒪 ≠ ℤp` of a momentum
`p` of the top lattice `T^{(n+1)}`, at configurations `U` near `1` invariant under the translations
`T_p`, the functional of the level `j ≤ n + 1` is the second bracket of `S-eq:two-brackets`,

`F_{j,𝒪} = -½ log det S_𝒪 - ½ log det(D̄_{j,𝒪}ᵀ S_𝒪⁻¹ D̄_{j,𝒪})`,  `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`

(`eventually_levelBlochFunctional_chainLandauConfig_eq`), a function of the blocks of `D`, `h`,
`Q_j` and `D̄_j`.  As in `Core/CosetOperators.lean` for the bare level, neither `S` nor
`D̄_jᵀ S⁻¹ D̄_j` is an analytic family of operators on the whole space near `U = 1`: the Feynman
form `h + D Dᵀ` is not invertible at `U = 1`, and `D̄_j(1)` has the constants as kernel.  Both
defects sit on the coset `ℤp`.  This file defines operators on the fields of the level `j` which
are analytic near `U = 1`, invertible at `U = 1`, commute with `T_p` at the configurations fixed by
`T_p`, and have the blocks of `S` and of `D̄_jᵀ S⁻¹ D̄_j` on the cosets `𝒪 ≠ ℤp`:

* the covariance of the cosets `S̃_j = Q_j Δ̃⁻¹ Q_jᵀ` (`cosetLevelCovariance`), `Δ̃` the Feynman
  operator of the cosets on the fine lattice (`cosetFeynmanOperator`);
* the ghost operator of the cosets `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` (`cosetLevelGhost`), `P₀` the
  real Bloch projection onto the `0`-forms of the coset `ℤp` of the level `j`.

So `F_{j,𝒪} = -½ log det S̃_{j,𝒪} - ½ log det Γ̃_{j,𝒪}`
(`levelBlochFeynmanFunctional_eq_log_det`), the form in which the coset sums of the functionals of
the levels are coset sums of `log det` of analytic families (`Core/LevelFibreIntegrand.lean`).

## Main definitions

* `ZeroCouplingSetting.chainCosetFeynmanOperator`: the Feynman operator of the cosets `Δ̃(U)` on
  the fine lattice of the chain.
* `ZeroCouplingSetting.cosetLevelCovariance`: `S̃_j(U) = Q_j Δ̃⁻¹ Q_jᵀ`.
* `ZeroCouplingSetting.cosetLevelGhost`: `Γ̃_j(U) = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀`.

## Main statements

* `isPositive_cosetFeynmanOperator_one`: the Feynman operator of the cosets is positive at
  `U = 1`.
* `ZeroCouplingSetting.isKerIntertwining_cosetLevelCovariance`,
  `ZeroCouplingSetting.isKerIntertwining_cosetLevelGhost`: they commute with `T_p` at the
  configurations fixed by `T_p`.
* `ZeroCouplingSetting.isUnit_cosetLevelCovariance_one`,
  `ZeroCouplingSetting.isUnit_cosetLevelGhost_one`: they are invertible at `U = 1`, `Q_j(1)` being
  onto; so are the Feynman and ghost operators of the cosets of the chain
  (`isUnit_chainCosetFeynmanOperator_one`, `isUnit_chainCosetGhostOperator_one`).
* `ZeroCouplingSetting.analyticAt_cosetLevelCovariance_apply`,
  `ZeroCouplingSetting.analyticAt_cosetLevelGhost_apply`: they are analytic along analytic
  families of configurations through `1`.
* `ZeroCouplingSetting.blochBlockMap_cosetLevelCovariance`,
  `ZeroCouplingSetting.blochBlockMap_cosetLevelGhost`: their blocks on `𝒪 ≠ ℤp` are `S_𝒪` and
  `D̄_{j,𝒪}ᵀ S_𝒪⁻¹ D̄_{j,𝒪}`.
* `ZeroCouplingSetting.levelBlochFeynmanFunctional_eq_log_det`: **`F_{j,𝒪} = -½ log det S̃_{j,𝒪} -
  ½ log det Γ̃_{j,𝒪}`**.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-eq:linear-setting`,
  `S-prop:top-level`, `S-prop:one-loop-window` (Step 1).
-/

open Filter LinearMap Representation
open scoped RealInnerProductSpace Ring Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

/-- **The Feynman operator of the cosets is positive at `U = 1`**: it is the sum of
`(1 - Π̃)ᵀ 𝐇(1) (1 - Π̃)`, `𝐇(1)` being positive (`isPositive_levelHessian_one`), of `D Dᵀ` and of
the real Bloch projection `Q₀`, a symmetric idempotent. -/
theorem isPositive_cosetFeynmanOperator_one {N : ℕ} [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) {n : ℕ} [NeZero n] {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site n) (ψ₀ : AddChar H ℂ) :
    (cosetFeynmanOperator hG φ ψ₀ (1 : Config N n)).IsPositive := by
  have hQ : ((bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)).IsPositive :=
    (((bondTranslationRep φ hG).completeOrthogonalIdempotents_realBlochProj ψ₀).idem
      _).isPositive_iff_isSymmetric.2
      (isUnitary_bondTranslationRep.isSymmetric_realBlochProj ψ₀ _)
  exact (((isPositive_levelHessian_one hG).adjoint_conj _).add
    (isPositive_self_comp_adjoint _)).add hQ

/-- **An analytic family of operators invertible at a point is invertible near it**: the units of
the operators of a finite-dimensional space are open. -/
theorem eventually_isUnit_of_analyticAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : E → Module.End ℝ V}
    {t₀ : E} (hA : ∀ v, AnalyticAt ℝ (fun t ↦ A t v) t₀) (hu : IsUnit (A t₀)) :
    ∀ᶠ t in 𝓝 t₀, IsUnit (A t) := by
  have := FiniteDimensional.completeSpace ℝ V
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  filter_upwards [(analyticAt_toContinuousLinearMap_iff.2 hA).continuousAt.eventually
    (Units.isOpen.mem_nhds (hu.map e))] with t ht
  exact (isUnit_map_iff e _).1 ht

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {H : Type*} [AddCommGroup H] [Fintype H]

/-! ### The operators -/

/-- **The Feynman operator of the cosets on the fine lattice of the chain** (Supplement
`S-eq:two-brackets`, `S-sec:symbols`, "Cosets"): `Δ̃(U) = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` at the
configuration `U` read on the tower (`cosetFeynmanOperator`), for the translations `ψ_0 ∘ θ` of the
top lattice on the fine lattice and the character `ψ₀`.  On the blocks `𝒪 ≠ ℤp` it is the Feynman
form `h + D Dᵀ`. -/
abbrev chainCosetFeynmanOperator (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  cosetFeynmanOperator G.lieInput_of_compactSpace ((P.towerTranslationHom n m 0).comp θ) ψ₀
    (P.towerConfig n m U)

/-- **The ghost operator of the cosets on the fine lattice of the chain**: `Dᵀ D + P₀` at the
configuration `U` read on the tower (`cosetGhostOperator`).  Where it is invertible, the projection
of the cosets in `Δ̃` is the projection onto the range of `D` on the blocks `𝒪 ≠ ℤp`. -/
abbrev chainCosetGhostOperator (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))) :=
  cosetGhostOperator G.lieInput_of_compactSpace ((P.towerTranslationHom n m 0).comp θ) ψ₀
    (P.towerConfig n m U)

/-- **The covariance of the cosets of the level `j`** (Supplement `S-eq:two-brackets`, the
covariance `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ` of the average, on the cosets as in `S-sec:symbols`):
`S̃_j(U) = Q_j Δ̃(U)⁻¹ Q_jᵀ`, with the Feynman operator of the cosets `Δ̃`
(`chainCosetFeynmanOperator`) and the composite `Q_j` of the steps of the levels at `U`.  On the
blocks `𝒪 ≠ ℤp` it is `S` (`blochBlockMap_cosetLevelCovariance`), and it is invertible at `U = 1`
(`isUnit_cosetLevelCovariance_one`). -/
def cosetLevelCovariance (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  seqComp (P.chainLevelStep n m U) j ∘ₗ (P.chainCosetFeynmanOperator n m θ ψ₀ U)⁻¹ʳ ∘ₗ
    (seqComp (P.chainLevelStep n m U) j).adjoint

/-- **The ghost operator of the cosets of the level `j`** (Supplement `S-eq:two-brackets`, the
operator `D̄_jᵀ S⁻¹ D̄_j`, on the cosets as in `S-sec:symbols`):
`Γ̃_j(U) = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀`, with the covariance of the cosets `S̃_j`
(`cosetLevelCovariance`), the coarse gauge action `D̄_j` at `U` and the real Bloch projection `P₀`
onto the `0`-forms of the level `j` of the coset `ℤp`.  On the blocks `𝒪 ≠ ℤp` it is
`D̄_jᵀ S⁻¹ D̄_j` (`blochBlockMap_cosetLevelGhost`), and it is invertible at `U = 1`
(`isUnit_cosetLevelGhost_one`). -/
def cosetLevelGhost (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :=
  (P.chainLevelGaugeAction n m U j).adjoint ∘ₗ (P.cosetLevelCovariance n m θ ψ₀ U j)⁻¹ʳ ∘ₗ
      P.chainLevelGaugeAction n m U j +
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace).realBlochProj ψ₀ (ψ₀.blochPair 0)

variable {P} {n m : ℕ} {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

/-! ### The translations -/

omit [Fintype H] in
/-- **`Q_j` at an invariant configuration commutes with `T_p`**, `j ≤ n + 1`
(`isKerIntertwining_chainLevelStep` along the steps). -/
theorem isKerIntertwining_seqComp_chainLevelStep
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (seqComp (P.chainLevelStep n m U) j) :=
  isIntertwiningMap_seqComp (ρ := fun i ↦ (bondTranslationRep
    ((P.towerTranslationHom n m i).comp θ) G.lieInput_of_compactSpace).comp
      ψ₀.ker.subtype.toMultiplicative) fun i hi ↦ P.isKerIntertwining_chainLevelStep hU (by omega)

/-- **The Feynman operator of the cosets at an invariant configuration commutes with `T_p`**
(`isKerIntertwining_cosetFeynmanOperator`). -/
theorem isKerIntertwining_chainCosetFeynmanOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) :
    (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.chainCosetFeynmanOperator n m θ ψ₀ U) :=
  isKerIntertwining_cosetFeynmanOperator _ fun y hy ↦
    P.translate_towerConfig_towerTranslationHom (hU y hy)

/-- **The covariance of the cosets at an invariant configuration commutes with `T_p`**: `Q_j`,
`Δ̃` and their adjoints and inverses do. -/
theorem isKerIntertwining_cosetLevelCovariance
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) :=
  have hQ := isKerIntertwining_seqComp_chainLevelStep hU hj
  IsIntertwiningMap.comp hQ (IsIntertwiningMap.comp
    (IsIntertwiningMap.ringInverse (isKerIntertwining_chainCosetFeynmanOperator hU))
    (IsKerIntertwining.adjoint hQ isUnitary_bondTranslationRep isUnitary_bondTranslationRep))

/-- **The ghost operator of the cosets of the level `j` at an invariant configuration commutes
with `T_p`**: `D̄_j`, `S̃_j` and the real Bloch projection do. -/
theorem isKerIntertwining_cosetLevelGhost
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.cosetLevelGhost n m θ ψ₀ U j) :=
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU hj
  IsIntertwiningMap.add (IsIntertwiningMap.comp (IsKerIntertwining.adjoint hD
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep)
    (IsIntertwiningMap.comp (IsIntertwiningMap.ringInverse
      (isKerIntertwining_cosetLevelCovariance hU hj)) hD))
    ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _)

/-! ### Invertibility at `U = 1` -/

variable (P θ ψ₀) in
/-- **The covariance of the cosets is positive at `U = 1`**: `Q_j Δ̃(1)⁻¹ Q_jᵀ` with `Δ̃(1)`
positive (`isPositive_cosetFeynmanOperator_one`). -/
theorem isPositive_cosetLevelCovariance_one (j : ℕ) :
    (P.cosetLevelCovariance n m θ ψ₀ 1 j).IsPositive := by
  rw [cosetLevelCovariance, chainCosetFeynmanOperator, towerConfig, Config.cast_one]
  exact (isPositive_cosetFeynmanOperator_one _ _ ψ₀).ringInverse.conj_adjoint _

variable (θ ψ₀) in
/-- **The Feynman operator of the cosets of the chain is invertible at `U = 1`**
(`isUnit_cosetFeynmanOperator_one`). -/
theorem isUnit_chainCosetFeynmanOperator_one : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ 1) := by
  rw [chainCosetFeynmanOperator, towerConfig, Config.cast_one]
  exact isUnit_cosetFeynmanOperator_one _ _ ψ₀

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the chain is invertible at `U = 1`**
(`isUnit_cosetGhostOperator_one`). -/
theorem isUnit_chainCosetGhostOperator_one : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ 1) := by
  rw [chainCosetGhostOperator, towerConfig, Config.cast_one]
  exact isUnit_cosetGhostOperator_one _ _ ψ₀

variable (θ ψ₀) in
/-- **The covariance of the cosets is invertible at `U = 1`**, where `Q_j` is onto: `Δ̃(1)` is
positive definite (`isPositive_cosetFeynmanOperator_one`, `isUnit_cosetFeynmanOperator_one`), and
so is `Q_j Δ̃(1)⁻¹ Q_jᵀ` (`LinearMap.IsPositive.isUnit_comp_ringInverse_comp_adjoint`). -/
theorem isUnit_cosetLevelCovariance_one {j : ℕ}
    (hQ : Function.Surjective (seqComp (P.chainLevelStep n m 1) j)) :
    IsUnit (P.cosetLevelCovariance n m θ ψ₀ 1 j) := by
  rw [cosetLevelCovariance, chainCosetFeynmanOperator, towerConfig, Config.cast_one]
  exact (isPositive_cosetFeynmanOperator_one _ _ ψ₀).isUnit_comp_ringInverse_comp_adjoint
    (isUnit_cosetFeynmanOperator_one _ _ ψ₀) hQ

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the level `j` is invertible at `U = 1`**, where `Q_j` is
onto: `⟪ω, Γ̃_j ω⟫ = ⟪D̄_j ω, S̃_j⁻¹ D̄_j ω⟫ + ‖P₀ ω‖²`, with `S̃_j⁻¹` positive definite
(`isUnit_cosetLevelCovariance_one`); if it vanishes, `D̄_j(1) ω = 0`, so `ω` is translation
invariant (`chainLevelGaugeAction_one`, `ker_compressForm01L2_D0L_one_le_invariants`) and fixed
by `P₀`, and `P₀ ω = 0`. -/
theorem isUnit_cosetLevelGhost_one {j : ℕ} (hj : j ≤ n + 1)
    (hQ : Function.Surjective (seqComp (P.chainLevelStep n m 1) j)) :
    IsUnit (P.cosetLevelGhost n m θ ψ₀ 1 j) := by
  set D := P.chainLevelGaugeAction n m 1 j
  set S := P.cosetLevelCovariance n m θ ψ₀ 1 j
  set P₀ := (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
    G.lieInput_of_compactSpace).realBlochProj ψ₀ (ψ₀.blochPair 0)
  have hSu := isUnit_cosetLevelCovariance_one θ ψ₀ hQ
  have hSi : S⁻¹ʳ.IsPositive := (isPositive_cosetLevelCovariance_one P θ ψ₀ j).ringInverse
  refine isUnit_of_forall_inner_self_pos fun f hf ↦ ?_
  have h : ⟪f, P.cosetLevelGhost n m θ ψ₀ 1 j f⟫ = ⟪D f, S⁻¹ʳ (D f)⟫ + ‖P₀ f‖ ^ 2 := by
    rw [cosetLevelGhost, LinearMap.add_apply, inner_add_right, LinearMap.comp_apply,
      LinearMap.comp_apply, adjoint_inner_right,
      isUnitary_siteTranslationRep.inner_realBlochProj_self]
  rw [h]
  have hD₀ := hSi.inner_nonneg_right (D f)
  have hP₀ := sq_nonneg ‖P₀ f‖
  refine (add_nonneg hD₀ hP₀).lt_of_ne fun h0 ↦ hf ?_
  have hP : P₀ f = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
  have hD : D f = 0 := by
    have h1 : S⁻¹ʳ (D f) = 0 := hSi.apply_eq_zero_of_inner_self_eq_zero (by linarith)
    have h2 := congrArg S h1
    rwa [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hSu, one_apply_eq_self, map_zero] at h2
  -- `D̄_j(1) f = 0`: `f` is translation invariant, and fixed by `P₀`
  have hD' : covariantDerivative G.lieInput_of_compactSpace (((L : ℝ) ^ j : ℝ) : ℂ) 1 f = 0 := by
    rw [← P.chainLevelGaugeAction_one hj m]
    exact hD
  have hL : ((L : ℝ) ^ j : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne')
  have hfi := ker_compressForm01L2_D0L_one_le_invariants G.lieInput_of_compactSpace hL
    ((P.towerTranslationHom n m j).comp θ) (mem_ker.2 hD')
  rwa [realBlochProj_apply_of_mem_invariants hfi, ite_eq_left rfl] at hP

/-! ### Analyticity -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → Config N (P.chainScales n m).size} {p₀ : E}

variable (P) in
/-- An analytic family of configurations of the chain is analytic when read on the tower. -/
theorem analyticAt_towerConfig_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (σ : Fin 4)
    (w : Site (P.levelSize n m 0)) :
    AnalyticAt ℝ (fun p ↦ ((P.towerConfig n m (V p) σ w : GLN) : Mat)) p₀ := by
  simp only [towerConfig, Config.cast_apply]
  exact hV σ _

variable (θ ψ₀) in
/-- **The Feynman operator of the cosets of the chain is analytic** along analytic families of
configurations through `1` (`analyticAt_cosetFeynmanOperator_apply`). -/
theorem analyticAt_chainCosetFeynmanOperator_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.chainCosetFeynmanOperator n m θ ψ₀ (V p) f) p₀ :=
  analyticAt_cosetFeynmanOperator_apply _ _ ψ₀ (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) f

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the chain is analytic** along analytic families of
configurations (`analyticAt_cosetGhostOperator_apply`). -/
theorem analyticAt_chainCosetGhostOperator_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.chainCosetGhostOperator n m θ ψ₀ (V p) f) p₀ :=
  analyticAt_cosetGhostOperator_apply _ _ ψ₀ (P.analyticAt_towerConfig_apply hV) f

variable (θ ψ₀) in
/-- **The covariance of the cosets is analytic** along analytic families of configurations
through `1`: `Q_j` is (`analyticAt_seqComp_levelStep_apply`), and so is `Δ̃`
(`analyticAt_chainCosetFeynmanOperator_apply`), invertible at `U = 1`
(`isUnit_chainCosetFeynmanOperator_one`). -/
theorem analyticAt_cosetLevelCovariance_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelCovariance n m θ ψ₀ (V p) j f) p₀ := by
  have hQ := analyticAt_seqComp_levelStep_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m hj)
  have hΔ := AnalyticAt.linearMap_ringInverse
    (analyticAt_chainCosetFeynmanOperator_apply θ ψ₀ hV h1)
    (by rw [h1]; exact isUnit_chainCosetFeynmanOperator_one θ ψ₀)
  exact AnalyticAt.linearMap_comp hQ (AnalyticAt.linearMap_comp hΔ
    (AnalyticAt.linearMap_adjoint hQ)) f

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the level `j` is analytic** along analytic families of
configurations through `1`, where `Q_j(1)` is onto: `D̄_j` is
(`analyticAt_levelGaugeAction_apply`), and so is `S̃_j`
(`analyticAt_cosetLevelCovariance_apply`), invertible at `U = 1`
(`isUnit_cosetLevelCovariance_one`). -/
theorem analyticAt_cosetLevelGhost_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1) (hQ : Function.Surjective (seqComp (P.chainLevelStep n m 1) j))
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelGhost n m θ ψ₀ (V p) j f) p₀ := by
  have hD := analyticAt_levelGaugeAction_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m hj)
  have hS := AnalyticAt.linearMap_ringInverse
    (analyticAt_cosetLevelCovariance_apply θ ψ₀ hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelCovariance_one θ ψ₀ hQ)
  simp only [cosetLevelGhost, LinearMap.add_apply]
  exact (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD)
    (AnalyticAt.linearMap_comp hS hD) f).add analyticAt_const

end Analytic

/-! ### The blocks -/

/-- **On a block `𝒪 ≠ ℤp` the covariance of the cosets is `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`**
(`feynmanAverageCovariance` of the blocks), at a configuration fixed by `T_p` where the Feynman
and ghost operators of the cosets are invertible: there the block of `Δ̃` is the Feynman form
`h_𝒪 + D_𝒪 D_𝒪ᵀ` (`blochBlockMap_cosetFeynmanOperator`), and the blocks of composites, adjoints
and inverses of maps commuting with `T_p` are the composites, adjoints and inverses of the
blocks. -/
theorem blochBlockMap_cosetLevelCovariance
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace)
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) O =
    feynmanAverageCovariance
      (blochBlockMap (siteTranslationRep ((P.towerTranslationHom n m 0).comp θ)
          G.lieInput_of_compactSpace)
        (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
        (P.chainLevelGaugeAction n m U 0) O)
      (blochBlockMap (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
          G.lieInput_of_compactSpace)
        (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace) ψ₀
        (P.chainGaugeInvariantHessian n m U) O)
      (blochBlockMap (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
          G.lieInput_of_compactSpace)
        (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
        (seqComp (P.chainLevelStep n m U) j) O) := by
  have hQ := isKerIntertwining_seqComp_chainLevelStep hU hj
  have hΔk := isKerIntertwining_chainCosetFeynmanOperator hU
  have hQa := IsKerIntertwining.adjoint hQ isUnitary_bondTranslationRep isUnitary_bondTranslationRep
  have hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate (P.towerConfig n m U)
      (((P.towerTranslationHom n m 0).comp θ) y) = P.towerConfig n m U :=
    fun y hy ↦ P.translate_towerConfig_towerTranslationHom (hU y hy)
  have hΔb := blochBlockMap_cosetFeynmanOperator G.lieInput_of_compactSpace hV hu hO
  rw [cosetLevelCovariance, IsKerIntertwining.blochBlockMap_comp
      (IsIntertwiningMap.comp (IsIntertwiningMap.ringInverse hΔk) hQa),
    IsKerIntertwining.blochBlockMap_comp hQa, hΔk.blochBlockMap_ringInverse hΔ,
    ← adjoint_blochBlockMap, hΔb, chainLevelGaugeAction, levelGaugeAction_zero]
  rfl

/-- **On a block `𝒪 ≠ ℤp` the ghost operator of the cosets of the level `j` is
`D̄_{j,𝒪}ᵀ S̃_{j,𝒪}⁻¹ D̄_{j,𝒪}`**, at a configuration fixed by `T_p` where `S̃_j` is invertible: the
real Bloch projection vanishes on the block (`blochBlockMap_realBlochProj_of_ne`). -/
theorem blochBlockMap_cosetLevelGhost
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace)
      (siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.cosetLevelGhost n m θ ψ₀ U j) O =
    (blochBlockMap (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace)
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.chainLevelGaugeAction n m U j) O).adjoint ∘ₗ
    (blochBlockMap (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace)
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) O)⁻¹ʳ ∘ₗ
    blochBlockMap (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace)
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.chainLevelGaugeAction n m U j) O := by
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU hj
  have hSk := isKerIntertwining_cosetLevelCovariance hU hj
  rw [cosetLevelGhost, blochBlockMap_add, blochBlockMap_realBlochProj_of_ne hO, add_zero,
    IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp
      (IsIntertwiningMap.ringInverse hSk) hD),
    IsKerIntertwining.blochBlockMap_comp hD, hSk.blochBlockMap_ringInverse hS,
    ← adjoint_blochBlockMap]

/-- **The functional of the level `j` on a coset `𝒪 ≠ ℤp` is
`-½ log det S̃_{j,𝒪} - ½ log det Γ̃_{j,𝒪}`** (Supplement `S-eq:two-brackets`, the second bracket,
on the cosets of `S-sec:symbols`): the closed form `levelBlochFeynmanFunctional` at a configuration
fixed by `T_p` where the Feynman and ghost operators of the cosets and the covariance of the cosets
are invertible (`blochBlockMap_cosetLevelCovariance`, `blochBlockMap_cosetLevelGhost`). -/
theorem levelBlochFeynmanFunctional_eq_log_det
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    P.levelBlochFeynmanFunctional n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ U j O =
      -Real.log (LinearMap.det (blochBlockMap (bondTranslationRep
          ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
        (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
        (P.cosetLevelCovariance n m θ ψ₀ U j) O)) / 2 -
      Real.log (LinearMap.det (blochBlockMap (siteTranslationRep
          ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
        (siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
        (P.cosetLevelGhost n m θ ψ₀ U j) O)) / 2 := by
  rw [blochBlockMap_cosetLevelGhost hU hj hS hO, blochBlockMap_cosetLevelCovariance hU hj hu hΔ hO]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop

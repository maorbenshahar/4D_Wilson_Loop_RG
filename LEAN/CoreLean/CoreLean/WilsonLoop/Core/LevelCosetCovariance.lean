import CoreLean.WilsonLoop.Core.ConfigFamily
import CoreLean.WilsonLoop.Core.LevelCurrentCovariance
import CoreLean.WilsonLoop.Core.LevelLandauConfig
import CoreLean.WilsonLoop.Core.LevelTopSplit

/-!
# The operators of the cosets of the levels of the chain are covariant under the translations

Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of
the background".  On the torus `𝕋_m` of the chain for the step `n + 1`, the translations of the
top lattice `T^{(n+1)}` act on the fine lattice by the centres of the cells
(`chainFineTranslationHom`), which is how the lift of a translation moves a fine configuration
(`liftTranslate_eq_translate_chainFineTranslationHom`), and on the forms of the level `j` by `ψ_j`
(`towerTranslationHom`).  The operators of the levels at a configuration `U` are covariant: for the
translations `θ g` of `T^{(n+1)}`,
`A(θ_{-θ g} U) = ψ_j(θ g) A(U) ψ_j(θ g)⁻¹` for every `U` (`IsTranslationCovariant`), from the
covariance of the data of the levels (`isTranslationCovariant_levelStep`,
`isTranslationCovariant_levelGaugeAction`, `isTranslationCovariant_cosetFeynmanOperator`) and the
closure of the covariant families under the operations which build the operators of the cosets.
The real Bloch projections `P₀` onto the coset `ℤp` and the projection `Q(1)` at the trivial
configuration commute with the translations.

## Main definitions

* `ZeroCouplingSetting.chainFineTranslationHom n m`: the translations of `T^{(n+1)}` on the fine
  lattice of the torus of the chain.

## Main statements

* `IsTranslationCovariant.regularisedSchurComplement`: regularised Schur complements of
  covariant families are covariant.
* `ZeroCouplingSetting.liftTranslate_eq_translate_chainFineTranslationHom`: the lift of a
  translation of `T^{(n+1)}` translates the fine configuration.
* `ZeroCouplingSetting.IsTranslationCovariant.comp_towerConfig`: a covariant family of the
  configurations of the tower, read on the configurations of the chain.
* `ZeroCouplingSetting.isTranslationCovariant_seqComp_chainLevelStep`,
  `isTranslationCovariant_chainLevelGaugeAction`, `isTranslationCovariant_cosetLevelCovariance`,
  `isTranslationCovariant_cosetLevelGhostOperator`, `isTranslationCovariant_cosetLevelLaplacian`,
  `isTranslationCovariant_cosetLevelRangeProj`, `isTranslationCovariant_cosetLevelTransverseForm`,
  `isTranslationCovariant_cosetLevelSplitForm`, `isTranslationCovariant_cosetLevelSplitProj`: the
  operators of the levels and of their cosets are covariant.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-prop:top-level` (a),
  `S-eq:top-split`, `S-lem:top-taylor` (i).
* Core `lem:average`(iv).
-/

open Filter LinearMap Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension MultiscaleAverages

/-! ### Regularised Schur complements of covariant families -/

section Schur

variable {N n : ℕ} {H : Type*} [AddCommGroup H] {φ : H →+ Site n} {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ (Multiplicative H) E} {σ : Representation ℝ (Multiplicative H) V}

/-- **The regularised Schur complement of covariant families is covariant**:
`M - M D (Dᵀ M D + P)⁻¹ Dᵀ M` (`LinearMap.regularisedSchurComplement`), for unitary translations
(`IsTranslationCovariant.adjoint`, `.comp`, `.ringInverse`). -/
theorem IsTranslationCovariant.regularisedSchurComplement {M : Config N n → Module.End ℝ E}
    {D : Config N n → V →ₗ[ℝ] E} {P : Config N n → Module.End ℝ V}
    (hM : IsTranslationCovariant φ ρ ρ M) (hD : IsTranslationCovariant φ σ ρ D)
    (hP : IsTranslationCovariant φ σ σ P) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    IsTranslationCovariant φ ρ ρ fun U ↦ regularisedSchurComplement (M U) (D U) (P U) :=
  have hDa := hD.adjoint hσ hρ
  hM.sub (hM.comp (hD.comp ((((hDa.comp (hM.comp hD)).add hP).ringInverse).comp (hDa.comp hM))))

end Schur

/-! ### Families along covariant maps into the configurations -/

section Family

variable {N n : ℕ} {H : Type*} [AddCommGroup H] {φ : H →+ Site n} {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {τ : Representation ℝ (Multiplicative H) E} {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℝ (Multiplicative H) W}

/-- **The family of a covariant map along a covariant map into the configurations is covariant**
(`Representation.IsCovariantNear`): if `A(θ_{-φ g} U) = σ(g) A(U) ρ(g)⁻¹` and
`c(τ_g x) = θ_{-φ g} c(x)` near `x₀`, then `x ↦ A(c(x))` (`configFamily`) is covariant near
`x₀`. -/
theorem IsTranslationCovariant.isCovariantNear_configFamily {A : Config N n → V →ₗ[ℝ] W}
    (hA : IsTranslationCovariant φ ρ σ A) {c : E → Config N n} {x₀ : E}
    (hc : ∀ g, ∀ᶠ x in 𝓝 x₀, c (τ g x) = translate (c x) (-φ g.toAdd)) :
    τ.IsCovariantNear ρ σ (configFamily c A) x₀ :=
  fun g ↦ (hc g).mono fun x hx ↦ by
    rw [coe_configFamily, coe_configFamily, hx]
    exact hA.apply_translate g _

end Family

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The translations of the top lattice on the fine lattice -/

/-- **The translations of the top lattice `T^{(n+1)}` on the fine lattice of the torus of the
chain**: `ψ_0` (`towerTranslationHom`), the centre of the cell of the vector, read on the sites of
the configurations of the chain, `Site size`.  `ZeroCouplingSetting.fineTranslationHom`
(`Core/WindowLevelLift.lean`) is the same map read on `Site (cellNum 0)`. -/
def chainFineTranslationHom (n m : ℕ) :
    Site ((P.chainScales n m).cellNum (n + 1)) →+ Site (P.chainScales n m).size :=
  (Site.castAddEquiv (P.chainScales n m).size_eq_nn).symm.toAddMonoidHom.comp
    (P.towerTranslationHom n m 0)

/-- **A translate by `ψ_0` read on the tower is the translate by `ψ_0` of the configuration of the
tower** (`Config.cast_translate`). -/
theorem towerConfig_translate_chainFineTranslationHom {n m : ℕ}
    (U : Config N (P.chainScales n m).size) (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.towerConfig n m (translate U (P.chainFineTranslationHom n m a)) =
      translate (P.towerConfig n m U) (P.towerTranslationHom n m 0 a) := by
  rw [towerConfig, Config.cast_translate, towerConfig, chainFineTranslationHom]
  congr 1
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Site.castAddEquiv_symm,
    Site.castAddEquiv_apply, Site.cast_cast_symm]

/-- **The lift of a translation of `T^{(n+1)}` translates the fine configuration** by
`chainFineTranslationHom` (`towerConfig_liftTranslate`). -/
theorem liftTranslate_eq_translate_chainFineTranslationHom {n m : ℕ}
    (hJ : n + 1 ≤ (P.chainScales n m).k) (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (U : Config N (P.chainScales n m).size) :
    P.liftTranslate n m hJ a U = translate U (P.chainFineTranslationHom n m a) := by
  have h : P.towerConfig n m (P.liftTranslate n m hJ a U) =
      P.towerConfig n m (translate U (P.chainFineTranslationHom n m a)) := by
    rw [towerConfig_liftTranslate, towerConfig_translate_chainFineTranslationHom,
      towerTranslationHom_eq_towerCentreHom]
  simpa only [towerConfig, Config.cast_cast, Config.cast_rfl] using
    congrArg (Config.cast (P.chainScales n m).size_eq_nn.symm) h

section Landau

attribute [local instance] AddAction.prodSnd

/-- **The configuration in the Landau gauge of a translated field is the translate**
(Supplement `S-sec:symbols`: `U(τ_a B)` is the lift of the translation of `U(B)`;
`levelLandauConfig_translate`): in the regime, on every torus of the chain and for every
translation `g` of the top lattice `T^{(n+1)}`, near `B = 0` the configuration `U(B)` of the
translated field `B(g + ·)` is `U(B)` translated by `-ψ_0 g` on the fine lattice
(`liftTranslate_eq_translate_chainFineTranslationHom`). -/
theorem eventually_chainLandauConfig_translation [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))),
        ∀ᶠ B in 𝓝 0, P.chainLandauConfig n m
            (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
              (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
          StraightExtension.translate (P.chainLandauConfig n m B)
            (-P.chainFineTranslationHom n m g.toAdd) := by
  filter_upwards [levelLandauConfig_translate] with P hP n m g
  filter_upwards [hP n m n le_rfl (-g.toAdd)] with B hB
  have hτ : translation ℝ (LieSpace G.lieInput_of_compactSpace) _
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B =
      (LatticeSymm.translation (-g.toAdd)).fieldEquiv _ B := by
    funext b
    have hs : (translateBond (-g.toAdd)).symm b = (b.1, b.2 - -g.toAdd) := by
      rw [sub_eq_neg_add]
      rfl
    simp only [translation_apply, LatticeSymm.fieldEquiv_translation, permField_apply,
      Pi.one_apply, Units.val_one, one_smul, hs, sub_neg_eq_add, add_comm b.2]
    rfl
  rw [hτ, chainLandauConfig, hB, ← map_neg (P.chainFineTranslationHom n m),
    ← P.liftTranslate_eq_translate_chainFineTranslationHom (P.chainScales_k n m).ge]
  rfl

end Landau

/-! ### Covariant families of the configurations of the chain -/

variable {n m : ℕ} {H : Type*} [AddCommGroup H]
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))

variable {P} in
/-- **A covariant family of the configurations of the tower, read on the configurations of the
chain, is covariant** under the translations of the fine lattice by `ψ_0`
(`towerConfig_translate_chainFineTranslationHom`). -/
theorem IsTranslationCovariant.comp_towerConfig {W W' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] {ρ : Representation ℝ (Multiplicative H) W}
    {σ : Representation ℝ (Multiplicative H) W'} {A : Config N (P.levelSize n m 0) → W →ₗ[ℝ] W'}
    (hA : IsTranslationCovariant ((P.towerTranslationHom n m 0).comp θ) ρ σ A) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) ρ σ
      fun U ↦ A (P.towerConfig n m U) :=
  ⟨fun g U ↦ by
    rw [AddMonoidHom.comp_apply, ← map_neg, towerConfig_translate_chainFineTranslationHom, map_neg]
    exact hA.apply_translate g _⟩

/-- **`Q_j = Q̃_{j-1} ⋯ Q̃_0` is covariant** under the translations of the top lattice, for
`j ≤ n + 1` (`isTranslationCovariant_seqComp_levelStep`, `up_towerTranslationHom`). -/
theorem isTranslationCovariant_seqComp_chainLevelStep {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ 0)
      (P.levelBondRep n m θ j) fun U ↦ seqComp (P.chainLevelStep n m U) j :=
  IsTranslationCovariant.comp_towerConfig θ
    (isTranslationCovariant_seqComp_levelStep G.lieInput_of_compactSpace (P.le_chainScales_k m hj)
      (fun i ↦ (P.towerTranslationHom n m i).comp θ)
      fun i hi a ↦ P.up_towerTranslationHom (by omega) (θ a))

/-- **`D̄_j` is covariant** under the translations of the top lattice, for `j ≤ n + 1`
(`isTranslationCovariant_levelGaugeAction`, `up_towerTranslationHom`). -/
theorem isTranslationCovariant_chainLevelGaugeAction {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelSiteRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.chainLevelGaugeAction n m U j :=
  IsTranslationCovariant.comp_towerConfig θ
    (isTranslationCovariant_levelGaugeAction G.lieInput_of_compactSpace
      (P.le_chainScales_k m hj) (fun i ↦ (P.towerTranslationHom n m i).comp θ)
      fun i hi a ↦ P.up_towerTranslationHom (by omega) (θ a))

variable [Fintype H] (ψ₀ : AddChar H ℂ)

/-- **The Feynman operator of the cosets of the chain is covariant** under the translations of
the top lattice (`isTranslationCovariant_cosetFeynmanOperator`). -/
theorem isTranslationCovariant_chainCosetFeynmanOperator :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ 0)
      (P.levelBondRep n m θ 0) fun U ↦ P.chainCosetFeynmanOperator n m θ ψ₀ U :=
  IsTranslationCovariant.comp_towerConfig θ
    (isTranslationCovariant_cosetFeynmanOperator G.lieInput_of_compactSpace _ ψ₀)

/-- **The covariance of the cosets `S̃_j = Q_j Δ̃⁻¹ Q_jᵀ` is covariant**, for `j ≤ n + 1`. -/
theorem isTranslationCovariant_cosetLevelCovariance {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelCovariance n m θ ψ₀ U j :=
  have hQ := P.isTranslationCovariant_seqComp_chainLevelStep θ hj
  hQ.comp ((P.isTranslationCovariant_chainCosetFeynmanOperator θ ψ₀).ringInverse.comp
    (hQ.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep))

/-- **The ghost operator of the cosets `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` is covariant**, for
`j ≤ n + 1`: `P₀` commutes with the translations (`isIntertwiningMap_realBlochProj`). -/
theorem isTranslationCovariant_cosetLevelGhostOperator {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelSiteRep n m θ j)
      (P.levelSiteRep n m θ j) fun U ↦ P.cosetLevelGhostOperator n m θ ψ₀ U j :=
  have hD := P.isTranslationCovariant_chainLevelGaugeAction θ hj
  ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp
    ((P.isTranslationCovariant_cosetLevelCovariance θ ψ₀ hj).ringInverse.comp hD)).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The Laplacian of the cosets `Γ₀ = D̄_jᵀ D̄_j + P₀` is covariant**, for `j ≤ n + 1`. -/
theorem isTranslationCovariant_cosetLevelLaplacian {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelSiteRep n m θ j)
      (P.levelSiteRep n m θ j) fun U ↦ P.cosetLevelLaplacian n m θ ψ₀ U j :=
  have hD := P.isTranslationCovariant_chainLevelGaugeAction θ hj
  ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp hD).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The projection of the cosets onto the gauge directions `Q = D̄_j Γ₀⁻¹ D̄_jᵀ` is
covariant**, for `j ≤ n + 1`. -/
theorem isTranslationCovariant_cosetLevelRangeProj {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelRangeProj n m θ ψ₀ U j :=
  have hD := P.isTranslationCovariant_chainLevelGaugeAction θ hj
  hD.comp ((P.isTranslationCovariant_cosetLevelLaplacian θ ψ₀ hj).ringInverse.comp
    (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

/-- **The transverse form of the cosets `Δ̃_j`, the regularised Schur complement of `S̃_j⁻¹` on the
range of `D̄_j`, is covariant**, for `j ≤ n + 1`. -/
theorem isTranslationCovariant_cosetLevelTransverseForm {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelTransverseForm n m θ ψ₀ U j :=
  (P.isTranslationCovariant_cosetLevelCovariance θ ψ₀ hj).ringInverse.regularisedSchurComplement
    (P.isTranslationCovariant_chainLevelGaugeAction θ hj)
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _)) isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep

/-- **The transverse form of the split `P_T Δ̃_j P_T + Q(1)` is covariant**, for `j ≤ n + 1`:
`P_T = 1 - Q(1)` and `Q(1)` commute with the translations, `1` being fixed by them
(`IsTranslationCovariant.isIntertwiningMap_apply_one`). -/
theorem isTranslationCovariant_cosetLevelSplitForm {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelSplitForm n m θ ψ₀ U j :=
  have hR := (P.isTranslationCovariant_cosetLevelRangeProj θ ψ₀ hj).isIntertwiningMap_apply_one
  have hT : IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun _ ↦ 1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j :=
    (IsTranslationCovariant.one _ _).sub (.const hR)
  (hT.comp ((P.isTranslationCovariant_cosetLevelTransverseForm θ ψ₀ hj).comp hT)).add (.const hR)

/-- **The transverse projection of the split `P_T (1 - Q) P_T + Q(1)` is covariant**, for
`j ≤ n + 1`. -/
theorem isTranslationCovariant_cosetLevelSplitProj {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelSplitProj n m θ ψ₀ U j :=
  have hR := (P.isTranslationCovariant_cosetLevelRangeProj θ ψ₀ hj).isIntertwiningMap_apply_one
  have hT : IsTranslationCovariant ((P.chainFineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun _ ↦ 1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j :=
    (IsTranslationCovariant.one _ _).sub (.const hR)
  (hT.comp (((IsTranslationCovariant.one _ _).sub
    (P.isTranslationCovariant_cosetLevelRangeProj θ ψ₀ hj)).comp hT)).add (.const hR)

end ZeroCouplingSetting

end CoreLean.WilsonLoop

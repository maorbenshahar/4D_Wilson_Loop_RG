import CoreLean.WilsonLoop.Core.BareFamilyCovariance
import CoreLean.WilsonLoop.Core.LevelCurrentCovariance
import CoreLean.WilsonLoop.Core.LevelLandauConfig
import CoreLean.WilsonLoop.Core.LevelTopSplit

/-!
# The operators of the cosets of the levels of the chain are covariant under the translations

Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of
the background".  On the torus `𝕋_m` of the chain for the step `n + 1`, the translations of the
top lattice `T^{(n+1)}` act on the fine lattice by the centres of the cells
(`fineTranslationHom`), which is how the lift of a translation moves a fine configuration
(`liftTranslate_eq_translate_fineTranslationHom`), and on the forms of the level `j` by `ψ_j`
(`towerTranslationHom`).  The operators of the levels at a configuration `U` are covariant: for the
translations `θ g` of `T^{(n+1)}`,
`A(θ_{-θ g} U) = ψ_j(θ g) A(U) ψ_j(θ g)⁻¹` for every `U` (`IsTranslationCovariant`), from the
covariance of the data of the levels (`isTranslationCovariant_levelStep`,
`isTranslationCovariant_levelGaugeAction`, `isTranslationCovariant_cosetFeynmanOperator`) and the
closure of the covariant families under the operations which build the operators of the cosets.
The real Bloch projections `P₀` onto the coset `ℤp` and the projection `Q(1)` at the trivial
configuration commute with the translations.

## Main statements

* `IsTranslationCovariant.regularisedSchurComplement`: regularised Schur complements of
  covariant families are covariant.
* `ZeroCouplingSetting.liftTranslate_eq_translate_fineTranslationHom`: the lift of a
  translation of `T^{(n+1)}` translates the fine configuration.
* `ZeroCouplingSetting.towerConfig_translate_fineTranslationHom`: the translates by `ψ_0` read
  on the tower.
* `IsTranslationCovariant.comp_towerConfig`: a covariant family of the configurations of the
  tower, read on the configurations of the chain.
* `ZeroCouplingSetting.eventually_chainLandauConfig_translation`: the configuration in the Landau
  gauge of a translated field is the translate.
* `IsTranslationCovariant.splitCompress`: `(1 - Q(1)) X (1 - Q(1)) + Q(1)` of a covariant family
  is covariant.
* `ZeroCouplingSetting.isTranslationCovariant_seqComp_chainLevelStep`,
  `isTranslationCovariant_chainLevelGaugeAction`, `isTranslationCovariant_cosetLevelCovariance`,
  `isTranslationCovariant_cosetLevelGhostOperator`, `isTranslationCovariant_cosetLevelLaplacian`,
  `isTranslationCovariant_cosetLevelRangeProj`, `isTranslationCovariant_cosetLevelTransverseForm`,
  `isTranslationCovariant_cosetLevelSplitForm`, `isTranslationCovariant_cosetLevelSplitProj`,
  `isTranslationCovariant_chainCosetFeynmanOperator`: the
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


namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-! ### The translations of the top lattice on the fine lattice -/

/-- **A translate by `ψ_0` read on the tower is the translate by `ψ_0` of the configuration of the
tower** (`Config.cast_translate`). -/
theorem towerConfig_translate_fineTranslationHom {n m : ℕ}
    (U : Config N (P.chainScales n m).size) (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.towerConfig n m (translate U (P.fineTranslationHom n m a)) =
      translate (P.towerConfig n m U) (P.towerTranslationHom n m 0 a) := by
  refine (Config.cast_translate (P.chainScales n m).size_eq_nn U
    (P.fineTranslationHom n m a)).trans (congrArg _ ?_)
  rw [towerTranslationHom_zero_eq_comp, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Site.castAddEquiv_apply]
  rfl

/-- **The lift of a translation of `T^{(n+1)}` translates the fine configuration** by
`fineTranslationHom` (`towerConfig_liftTranslate`). -/
theorem liftTranslate_eq_translate_fineTranslationHom {n m : ℕ}
    (hJ : n + 1 ≤ (P.chainScales n m).k) (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (U : Config N (P.chainScales n m).size) :
    P.liftTranslate n m hJ a U = translate U (P.fineTranslationHom n m a) := by
  have h : P.towerConfig n m (P.liftTranslate n m hJ a U) =
      P.towerConfig n m (translate U (P.fineTranslationHom n m a)) := by
    rw [towerConfig_liftTranslate, towerConfig_translate_fineTranslationHom,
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
(`liftTranslate_eq_translate_fineTranslationHom`). -/
theorem eventually_chainLandauConfig_translation [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))),
        ∀ᶠ B in 𝓝 0, P.chainLandauConfig n m
            (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
              (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
          StraightExtension.translate (P.chainLandauConfig n m B)
            (-P.fineTranslationHom n m g.toAdd) := by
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
  rw [hτ, chainLandauConfig, hB, ← map_neg (P.fineTranslationHom n m),
    ← P.liftTranslate_eq_translate_fineTranslationHom (P.chainScales_k n m).ge]
  rfl

/-- **A family covariant at every configuration is covariant along `U(B)` near `B = 0`**
(Supplement `S-lem:top-taylor` (i): the operators at `U(τ)` "commute with the translations of
`T^{(k)}`"; `S-sec:symbols`, "Cosets"): in the regime, on every torus of the chain, if a map `A`
of the configurations is covariant under the translations `ψ_0` of the top lattice on the fine
lattice (`IsTranslationCovariant`), then its family along the configuration `U(B)` in the Landau
gauge (`configFamily`, `chainLandauConfig`) is covariant near `B = 0` under all the translations
of the fields `B` (`eventually_chainLandauConfig_translation`,
`IsTranslationCovariant.isCovariantNear_configFamily`). -/
theorem eventually_isCovariantNear_chainConfigFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        [NormedAddCommGroup W] [NormedSpace ℝ W]
        {ρ : Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) V}
        {σ : Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) W}
        {A : Config N (P.chainScales n m).size → V →ₗ[ℝ] W},
        IsTranslationCovariant ((P.fineTranslationHom n m).comp (AddMonoidHom.id _)) ρ σ A →
          (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
            (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear ρ σ
            (configFamily (P.chainLandauConfig n m) A) 0 := by
  filter_upwards [eventually_chainLandauConfig_translation] with P hP n m V W _ _ _ _ _ ρ σ A hA
  exact hA.isCovariantNear_configFamily (hP n m)

end Landau

/-! ### Covariant families of the configurations of the chain -/

variable {n m : ℕ} {H : Type*} [AddCommGroup H]
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))

variable {P} in
/-- **A covariant family of the configurations of the tower, read on the configurations of the
chain, is covariant** under the translations of the fine lattice by `ψ_0`
(`towerConfig_translate_fineTranslationHom`). -/
theorem _root_.CoreLean.WilsonLoop.IsTranslationCovariant.comp_towerConfig {W W' : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    {ρ : Representation ℝ (Multiplicative H) W}
    {σ : Representation ℝ (Multiplicative H) W'} {A : Config N (P.levelSize n m 0) → W →ₗ[ℝ] W'}
    (hA : IsTranslationCovariant ((P.towerTranslationHom n m 0).comp θ) ρ σ A) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) ρ σ
      fun U ↦ A (P.towerConfig n m U) :=
  ⟨fun g U ↦ by
    have h := P.towerConfig_translate_fineTranslationHom U (θ (-g.toAdd))
    simp only [map_neg] at h
    have h₂ := hA.apply_translate g (P.towerConfig n m U)
    simp only [AddMonoidHom.comp_apply] at h₂
    exact (congrArg A h).trans h₂⟩

/-- **`Q_j = Q̃_{j-1} ⋯ Q̃_0` is covariant** under the translations of the top lattice, for
`j ≤ n + 1` (Supplement `S-sec:symbols`, "Cosets"; `isTranslationCovariant_seqComp_levelStep`,
`up_towerTranslationHom`). -/
theorem isTranslationCovariant_seqComp_chainLevelStep {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ 0)
      (P.levelBondRep n m θ j) fun U ↦ seqComp (P.chainLevelStep n m U) j :=
  (isTranslationCovariant_seqComp_levelStep G.lieInput_of_compactSpace (P.le_chainScales_k m hj)
    (fun i ↦ (P.towerTranslationHom n m i).comp θ)
    fun i hi a ↦ P.up_towerTranslationHom (by omega) (θ a)).comp_towerConfig θ

/-- **`D̄_j` is covariant** under the translations of the top lattice, for `j ≤ n + 1`
(Supplement `S-sec:symbols`, "Cosets"; `isTranslationCovariant_levelGaugeAction`,
`up_towerTranslationHom`). -/
theorem isTranslationCovariant_chainLevelGaugeAction {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelSiteRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.chainLevelGaugeAction n m U j :=
  (isTranslationCovariant_levelGaugeAction G.lieInput_of_compactSpace (P.le_chainScales_k m hj)
    (fun i ↦ (P.towerTranslationHom n m i).comp θ)
    fun i hi a ↦ P.up_towerTranslationHom (by omega) (θ a)).comp_towerConfig θ

variable [Fintype H] (ψ₀ : AddChar H ℂ)

/-- **The Feynman operator of the cosets of the chain is covariant** under the translations of
the top lattice (Supplement `S-sec:symbols`, "Cosets";
`isTranslationCovariant_cosetFeynmanOperator`). -/
theorem isTranslationCovariant_chainCosetFeynmanOperator :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ 0)
      (P.levelBondRep n m θ 0) fun U ↦ P.chainCosetFeynmanOperator n m θ ψ₀ U :=
  (isTranslationCovariant_cosetFeynmanOperator G.lieInput_of_compactSpace _ ψ₀).comp_towerConfig θ

/-- **The covariance of the cosets `S̃_j = Q_j Δ̃⁻¹ Q_jᵀ` is covariant**, for `j ≤ n + 1`
(Supplement `S-sec:symbols`, "Cosets"). -/
theorem isTranslationCovariant_cosetLevelCovariance {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelCovariance n m θ ψ₀ U j :=
  have hQ := P.isTranslationCovariant_seqComp_chainLevelStep θ hj
  hQ.comp ((P.isTranslationCovariant_chainCosetFeynmanOperator θ ψ₀).ringInverse.comp
    (hQ.adjoint isUnitary_bondTranslationRep isUnitary_bondTranslationRep))

/-- **The ghost operator of the cosets `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` is covariant**, for
`j ≤ n + 1` (Supplement `S-sec:symbols`, "Cosets"): `P₀` commutes with the translations
(`isIntertwiningMap_realBlochProj`). -/
theorem isTranslationCovariant_cosetLevelGhostOperator {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelSiteRep n m θ j)
      (P.levelSiteRep n m θ j) fun U ↦ P.cosetLevelGhostOperator n m θ ψ₀ U j :=
  have hD := P.isTranslationCovariant_chainLevelGaugeAction θ hj
  ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp
    ((P.isTranslationCovariant_cosetLevelCovariance θ ψ₀ hj).ringInverse.comp hD)).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The Laplacian of the cosets `Γ₀ = D̄_jᵀ D̄_j + P₀` is covariant**, for `j ≤ n + 1`
(Supplement `S-sec:symbols`, "Cosets"): `P₀` commutes with the translations
(`isIntertwiningMap_realBlochProj`). -/
theorem isTranslationCovariant_cosetLevelLaplacian {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelSiteRep n m θ j)
      (P.levelSiteRep n m θ j) fun U ↦ P.cosetLevelLaplacian n m θ ψ₀ U j :=
  have hD := P.isTranslationCovariant_chainLevelGaugeAction θ hj
  ((hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep).comp hD).add
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _))

/-- **The projection of the cosets onto the gauge directions `Q = D̄_j Γ₀⁻¹ D̄_jᵀ` is
covariant**, for `j ≤ n + 1` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem isTranslationCovariant_cosetLevelRangeProj {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelRangeProj n m θ ψ₀ U j :=
  have hD := P.isTranslationCovariant_chainLevelGaugeAction θ hj
  hD.comp ((P.isTranslationCovariant_cosetLevelLaplacian θ ψ₀ hj).ringInverse.comp
    (hD.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

/-- **The transverse form of the cosets `Δ̃_j`, the regularised Schur complement of `S̃_j⁻¹` on the
range of `D̄_j`, is covariant**, for `j ≤ n + 1` (Supplement `S-sec:symbols`, "Cosets";
`IsTranslationCovariant.regularisedSchurComplement`). -/
theorem isTranslationCovariant_cosetLevelTransverseForm {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelTransverseForm n m θ ψ₀ U j :=
  (P.isTranslationCovariant_cosetLevelCovariance θ ψ₀ hj).ringInverse.regularisedSchurComplement
    (P.isTranslationCovariant_chainLevelGaugeAction θ hj)
    (.const (isIntertwiningMap_realBlochProj _ ψ₀ _)) isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep

/-- **A family compressed to the transverse fields of the split is covariant**:
`(1 - Q(1)) X(U) (1 - Q(1)) + Q(1)` for a covariant family `X`, `Q(1)` commuting with the
translations, `1` being fixed by them (`IsTranslationCovariant.isIntertwiningMap_apply_one`;
Supplement `S-eq:top-split`). -/
theorem _root_.CoreLean.WilsonLoop.IsTranslationCovariant.splitCompress {j : ℕ} (hj : j ≤ n + 1)
    {X : Config N (P.chainScales n m).size →
      Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)))}
    (hX : IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) X) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) ∘ₗ X U ∘ₗ
        (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) + P.cosetLevelRangeProj n m θ ψ₀ 1 j :=
  have hR := (P.isTranslationCovariant_cosetLevelRangeProj θ ψ₀ hj).isIntertwiningMap_apply_one
  have hT : IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun _ ↦ 1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j :=
    (IsTranslationCovariant.one _ _).sub (.const hR)
  (hT.comp (hX.comp hT)).add (.const hR)

/-- **The transverse form of the split `P_T Δ̃_j P_T + Q(1)` is covariant**, for `j ≤ n + 1`
(Supplement `S-sec:symbols`, "Cosets"; `IsTranslationCovariant.splitCompress`). -/
theorem isTranslationCovariant_cosetLevelSplitForm {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelSplitForm n m θ ψ₀ U j :=
  (P.isTranslationCovariant_cosetLevelTransverseForm θ ψ₀ hj).splitCompress P θ ψ₀ hj

/-- **The transverse projection of the split `P_T (1 - Q) P_T + Q(1)` is covariant**, for
`j ≤ n + 1` (Supplement `S-sec:symbols`, "Cosets"; `IsTranslationCovariant.splitCompress`). -/
theorem isTranslationCovariant_cosetLevelSplitProj {j : ℕ} (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.cosetLevelSplitProj n m θ ψ₀ U j :=
  ((IsTranslationCovariant.one _ _).sub
    (P.isTranslationCovariant_cosetLevelRangeProj θ ψ₀ hj)).splitCompress P θ ψ₀ hj

end ZeroCouplingSetting

end CoreLean.WilsonLoop

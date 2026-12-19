import CoreLean.WilsonLoop.Core.GaugeWard
import CoreLean.WilsonLoop.Core.LevelCurrentCovariance
import CoreLean.WilsonLoop.Core.LevelLandauConfigMeans

/-!
# The terms of the current at the levels along the gauge transformations of the level

Supplement `S-prop:current-total`, "The lift": the term `𝒥^{(j)}` of the current read on the level
`j + 1` has a polarisation which "annihilates the pure gauge fields", from "the invariance of the
coset sums of `𝒥^{(j)}` at `U^L_{j+1}(⟨B'⟩_p)` under the gauge transformations of the level which
commute with `T_p`" and the Ward identity.  This file proves the invariance from two inputs:

* the covariance of the configuration `U^L_{j+1}(B')` of the level in the Landau gauge under the
  gauge transformations `g` of the level `T^{(j+1)}` near the identity: the field of the data
  `(e^{iB'})^g` gives `U^L_{j+1}(B')^u` for a gauge transformation `u` of the fine lattice whose
  conjugations are invariant under the lifts of the translations which fix `B'` and `g`
  (`eventually_levelLandauConfig_logField_gauge`, **sorried**: Core `lem:problem-covariance`
  with the uniqueness of `thm:minimiser`(ii) and of the Landau gauge);
* the invariance of the terms `𝒥^{(j)}_𝒪` under the gauge transformations of the fine lattice whose
  conjugations commute with `T_p` (`levelBlochCurrentTerm_gauge`).

The periodicity of the conjugations on the fine lattice is read on the levels of upstream's tower
through the centres of the cells (`Scales.ups_add_towerCentreHom`): the site `L^i y` of the fine
lattice of a site `y` of `T^{(i)}` moves by the centre of the cell of `a` when `y` moves by the
reading of `a` on `T^{(i)}`.

## Main statements

* `Scales.ups_add_towerCentreHom`: `L^i(y + a_i) = L^i y + a_0` for the readings `a_i` of a
  translation of a coarse lattice on the levels of the tower.
* `ZeroCouplingSetting.eventually_levelLandauConfig_logField_gauge`: **the configuration of the
  level in the Landau gauge is covariant under the gauge transformations of the level** (sorried).
* `ZeroCouplingSetting.eventually_isLocallyGaugeInvariantOn_levelBlochCurrentTerm`: **the terms
  of the current at `U^L_{j+1}` are locally gauge invariant on `T_p`**
  (`IsLocallyGaugeInvariantOn`), the input of the Ward identity
  `vanishesOnGradients_of_isLocallyGaugeInvariantOn`.

## References

* Supplement `S-prop:current-total` ("The lift"), `S-prop:current-terms` (steps (e), (f)),
  `S-sec:symbols` ("Cosets").
* Core `lem:problem-covariance`, `thm:minimiser`(ii), `thm:background-field`, `lem:ward`(ii).
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

/-! ### The translations of a coarse lattice on the fine lattice of the tower -/

namespace Scales

variable (S : Scales) {J : ℕ}

/-- **`L^i` carries the readings of a translation of `T^{(J)}` on the levels to its reading on the
fine lattice**: `L^i (y + a_i) = L^i y + a_0`, `i ≤ J`, `a_i = towerCentreHom i a`
(`up_towerCentreHom`, upstream's `LevelsBridge.up_add`). -/
theorem ups_add_towerCentreHom (hJ : J ≤ S.k) (a : Site (S.cellNum J)) :
    ∀ {i : ℕ}, i ≤ J → ∀ y : Site (nn S.blockRadius S.mT S.k i),
      SFCov.ups S.blockRadius S.mT S.k i (y + S.towerCentreHom hJ i a) =
        SFCov.ups S.blockRadius S.mT S.k i y + S.towerCentreHom hJ 0 a
  | 0, _, _ => rfl
  | i + 1, hi, y => by
    simp only [SFCov.ups]
    rw [LevelsBridge.up_add _ _ _ i (by omega), S.up_towerCentreHom hJ hi,
      ups_add_towerCentreHom hJ a (by omega)]

/-- **The reading of a translation of `T^{(J)}` on the fine lattice of the tower is the centre of
its cell** (`towerCentreHom_zero`, read back on the fine lattice). -/
@[simp]
theorem cast_towerCentreHom_zero (hJ : J ≤ S.k) (a : Site (S.cellNum J)) :
    (S.towerCentreHom hJ 0 a).cast S.size_eq_nn.symm = (S.cells J hJ).centre a := by
  rw [S.towerCentreHom_zero hJ, Site.cast_cast, Site.cast_rfl]

end Scales

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### Gauge transformations of the fine lattice periodic under the lifts of `T_p` -/

/-- **A gauge transformation whose conjugations are invariant under the fine translations by the
centres of the cells of `φ(ker ψ₀)` is invariant under them on every level of the tower**: the
hypothesis of `levelBlochCurrentTerm_gauge`, read through `L^i`
(`Scales.ups_add_towerCentreHom`). -/
theorem adHom_ups_towerTranslationHom {n m : ℕ} {H : Type*} [AddCommGroup H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
    {u : Site (P.chainScales n m).size → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ z, LieSpace.adHom G.lieInput_of_compactSpace
      (u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre (φ t))) =
        LieSpace.adHom G.lieInput_of_compactSpace (u z))
    {i : ℕ} (hi : i ≤ n + 1) (t : H) (ht : t ∈ ψ₀.ker) (x : Site (P.levelSize n m i)) :
    LieSpace.adHom G.lieInput_of_compactSpace (u ((SFCov.ups _ _ _ i
        (x + ((P.towerTranslationHom n m i).comp φ) t)).cast (P.chainScales n m).size_eq_nn.symm)) =
      LieSpace.adHom G.lieInput_of_compactSpace
        (u ((SFCov.ups _ _ _ i x).cast (P.chainScales n m).size_eq_nn.symm)) := by
  rw [AddMonoidHom.comp_apply, towerTranslationHom_eq_towerCentreHom,
    Scales.ups_add_towerCentreHom _ _ _ hi, Site.cast_add, Scales.cast_towerCentreHom_zero]
  exact hu t ht _

/-! ### The configuration of the level along the gauge transformations of the level -/

/-- **The configuration of the level in the Landau gauge is covariant under the gauge
transformations of the level** (Core `lem:problem-covariance` with the uniqueness clauses of
`thm:minimiser`(ii) and of the Landau gauge `thm:background-field`; Supplement
`S-prop:current-total`, "The lift"): in the regime, on every torus of the chain which admits the
step `n + 1`, at every level `j + 1 ≤ n + 1` and for every subgroup `S` of the translations of
`T^{(j+1)}`: for a field `B'` of the level near `0` and a gauge transformation `g` of the level
near the identity, both invariant under `S`, the configuration of the field of the data
`(e^{iB'})^g` is `U^L_{j+1}(B')^u`, for a gauge transformation `u` of the fine lattice with values
in `G` whose conjugations are invariant under the fine translations by the centres of the cells of
`S`.

**Sorried.**  The planned proof: near `0`, `U^L_{j+1}` is in the orbit of the minimal
configuration of its data (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`), which
is covariant under the gauge transformations of the fine lattice preserving the axial gauge
(`DomainSeq.stepBackgroundField_gauge`); the lift `ĝ` of `g` to the fine lattice in the axial gauge
(Core `lem:axial-representative`) carries the data `e^{iB'}` to `(e^{iB'})^g`, so that
`U^L_{j+1}((e^{iB'})^g) = U₁^{u₀}` for `U₁ = U^L_{j+1}(B')` and a gauge transformation `u₀`, unique
up to the stabiliser `Stab(U₁)`.  The lifts `τ_c` of the translations `c ∈ S` fix `B'`, `g` and the
construction, so `u₀ ∘ τ_c = u₀ · k_c` with `k_c ∈ Stab(U₁)`, a cocycle of `S` for the action
`c ⋆ h = k_c · (h ∘ τ_c)` of `S` on `Stab(U₁)`.  Normalise `u₀` near `1`, so that the `k_c` are
small; the small cocycle is trivialised by the centre of mass of the orbit of `1` under this
action of the finite group `S` (for a bi-invariant metric on `Stab(U₁)`): `u = u₀ h⁻¹` is then
even invariant under the `τ_c`, not only its conjugations, also at the degenerate backgrounds
where `Stab(U₁)` is larger than the centre.  Not yet in the library: the lift of the gauge
transformations of the level preserving the axial gauge, and the uniqueness of the Landau gauge
near `1`. -/
theorem eventually_levelLandauConfig_logField_gauge [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ (j : ℕ) (hj : j ≤ n)
        (S : AddSubgroup (Site ((P.chainScales n m).cellNum (j + 1)))),
        ∀ᶠ x in 𝓝 ((0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          (1 : Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier)),
          (∀ s ∈ S, ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
            x.1 (c.1, c.2 + s) = x.1 c) →
          (∀ s ∈ S, ∀ y, x.2 (y + s) = x.2 y) →
          ∃ u : Site (P.chainScales n m).size → G.carrier,
            (∀ s ∈ S, ∀ z, LieSpace.adHom G.lieInput_of_compactSpace
              (u (z + ((P.chainScales n m).cells (j + 1)
                (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)).centre s)) =
              LieSpace.adHom G.lieInput_of_compactSpace (u z)) ∧
            P.levelLandauConfig n m j hj
                (logField G.lieInput_of_compactSpace 1
                  ((expField G.lieInput_of_compactSpace 1 x.1).gauge x.2)) =
              (P.levelLandauConfig n m j hj x.1).gauge fun z ↦ (u z : GLN) := by
  sorry

/-- **The terms of the current at the configuration of the level are locally gauge invariant**
(Supplement `S-prop:current-total`, "The lift": "the invariance of the coset sums of `𝒥^{(j)}` at
`U^L_{j+1}(⟨B'⟩_p)` under the gauge transformations of the level which commute with `T_p`"): in
the regime, on every torus of the chain which admits the step `n + 1`, at every level `j ≤ n`, for
a group `H` of translations of `T^{(n+1)}` read through `φ` and a character `ψ₀`, the term
`𝒥^{(j)}_𝒪` at `U^L_{j+1}(B')` is locally gauge invariant on the readings of the translations of
`ker ψ₀` (`IsLocallyGaugeInvariantOn`), on every block `𝒪`.

The configuration of the transformed data is `U^L_{j+1}(B')^u` with `u` periodic under the lifts
of `T_p` (`eventually_levelLandauConfig_logField_gauge`), at which `𝒥^{(j)}_𝒪` is unchanged
(`levelBlochCurrentTerm_gauge`, `levelBlochLogNormalisation_gauge_of_add_centre`), the steps
reading means and the data of the step being in the real regime near `0`. -/
theorem eventually_isLocallyGaugeInvariantOn_levelBlochCurrentTerm
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ (j : ℕ) (hj : j ≤ n)
        {H : Type*} [AddCommGroup H] [Fintype H]
        (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
        (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)),
        IsLocallyGaugeInvariantOn G.lieInput_of_compactSpace
          (ψ₀.ker.map ((P.levelTranslationHom n m j).comp φ)) fun B ↦
            P.levelBlochCurrentTerm n m (fun i ↦ (P.levelTranslationHom n m i).comp φ)
              (fun i ↦ (P.towerTranslationHom n m i).comp φ) ψ₀
              (P.levelLandauConfig n m j hj B) j O := by
  filter_upwards [eventually_levelLandauConfig_logField_gauge,
    eventually_stepTransportsGood_levelLandauConfig,
    eventually_isRealRegime_levelUnitData_levelLandauConfig]
    with P hcov hS hR n m hm j hj H _ _ φ ψ₀ O
  have ht : Tendsto (Prod.fst : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace) × (Site ((P.chainScales n m).cellNum (j + 1)) →
        G.carrier) → _) (𝓝 (0, 1)) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  filter_upwards [hcov n m hm j hj (ψ₀.ker.map ((P.levelTranslationHom n m j).comp φ)),
    ht.eventually (hS n m j hj), ht.eventually (hR n m hm j hj)]
    with x hc hSx hRx hA hg
  obtain ⟨u, hu, he⟩ := hc hA hg
  -- the periodicity of `Ad_u` under the lifts of `T_p`
  have hu' : ∀ t ∈ ψ₀.ker, ∀ z, LieSpace.adHom G.lieInput_of_compactSpace
      (u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre (φ t))) =
      LieSpace.adHom G.lieInput_of_compactSpace (u z) :=
    fun t ht z ↦ by
      rw [← P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ (φ t)]
      exact hu _ (AddSubgroup.mem_map_of_mem _ ht) z
  rw [he]
  refine P.levelBlochCurrentTerm_gauge _ _ ψ₀ hj u hSx
    (fun i hi t ht x ↦ P.adHom_ups_towerTranslationHom φ ψ₀ hu' (by omega) t ht x) O ?_
  refine P.levelBlochLogNormalisation_gauge_of_add_centre hj _ ψ₀ u (fun t ht z ↦ ?_)
    hRx.hasMeanTransports O
  rw [AddMonoidHom.comp_apply, P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ (φ t)]
  exact hu' t ht z

end ZeroCouplingSetting

end CoreLean.WilsonLoop

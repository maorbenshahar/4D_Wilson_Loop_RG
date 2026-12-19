import CoreLean.WilsonLoop.Core.GaugeWard
import CoreLean.WilsonLoop.Core.InvariantGaugeTransform
import CoreLean.WilsonLoop.Core.LevelCurrentCovariance
import CoreLean.WilsonLoop.Core.LevelLandauConfigMeans
import CoreLean.WilsonLoop.Core.LevelLandauGaugeOrbit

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
  (`eventually_levelLandauConfig_logField_gauge`: Core `lem:problem-covariance` with
  `thm:minimiser`(ii) give a gauge transformation with values in `G`, the sorried
  `eventually_exists_levelLandauConfig_logField_gauge_eq_gauge`, and the mean of its translates
  (`Config.exists_gauge_eq_of_norm_add_sub_le`) is invariant);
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
  level in the Landau gauge is covariant under the gauge transformations of the level**.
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
open scoped Topology Matrix.Norms.L2Operator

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
transformations of the level** (Core `lem:problem-covariance` with the uniqueness clause of
`thm:minimiser`(ii), and the mean of `def:group-mean`; Supplement `S-prop:current-total`, "The
lift"): in the regime, on every torus of the chain which admits the
step `n + 1`, at every level `j + 1 ≤ n + 1` and for every subgroup `S` of the translations of
`T^{(j+1)}`: for a field `B'` of the level near `0` and a gauge transformation `g` of the level
near the identity, both invariant under `S`, the configuration of the field of the data
`(e^{iB'})^g` is `U^L_{j+1}(B')^u`, for a gauge transformation `u` of the fine lattice with values
in `G` whose conjugations are invariant under the fine translations by the centres of the cells of
`S`.

The proof: `U^L_{j+1}(B'') = U^L_{j+1}(B')^u`, `B'' = log((e^{iB'})^g)`, for a gauge
transformation `u` with values in `G`
(`eventually_exists_levelLandauConfig_logField_gauge_eq_gauge`, Core `lem:problem-covariance`,
`thm:minimiser`(ii)); `u` is determined only up to the stabiliser of `U^L_{j+1}(B')`, and need not
be invariant.  But both configurations are invariant under the lifts
`τ_c` of the translations `c ∈ S`, which fix `B'` and `B''` (`levelLandauConfig_translate`,
`logField_expField_gauge_add`), so every translate `u ∘ τ_c` carries the one to the other; and both
are near `1` (`eventually_tendsto_levelLandauConfig_apply`), so that `u` is nearly constant
(`Config.norm_gauge_add_sub_le`).  The mean of the translates of `u`
(`Config.exists_gauge_eq_of_norm_add_sub_le`, Core `def:group-mean`, `lem:group-mean`) is then
invariant under the `τ_c` and still carries `U^L_{j+1}(B')` to `U^L_{j+1}(B'')`: the centre of mass
of the source's proof, which trivialises the cocycle `c ↦ u⁻¹ (u ∘ τ_c)` with values in the
stabiliser, also at the degenerate backgrounds where the stabiliser is larger than the centre.
The transformation so found is invariant, not only its conjugations. -/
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
  filter_upwards [eventually_exists_levelLandauConfig_logField_gauge_eq_gauge,
    eventually_isGField_levelLandauConfig, levelLandauConfig_translate,
    eventually_tendsto_levelLandauConfig_apply] with P hex hGF htr hlim n m hm j hj S
  set hG := G.lieInput_of_compactSpace
  set g := (P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)
  -- the translations of `S` read on the fine lattice
  set φ : Site ((P.chainScales n m).cellNum (j + 1)) →+ Site (P.chainScales n m).size :=
    AddMonoidHom.mk' g.centre g.centre_add
  -- the bound on the configurations under which the gauge transformation moves by `ϱ_m/2`
  set ε := meanRadiusOf P.r / (16 * (P.chainScales n m).size)
  have hε : 0 < ε := div_pos (meanRadiusOf_pos P.isLogRadius.pos)
    (mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos _)))
  have hsmall : ∀ᶠ B in 𝓝 0, ∀ μ z,
      ‖((P.levelLandauConfig n m j hj B μ z : GLN) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε :=
    eventually_all.2 fun μ ↦ eventually_all.2 fun z ↦
      Filter.mem_of_superset (hlim n m j hj μ z (Metric.closedBall_mem_nhds 1 hε)) fun _ h ↦ by
        simpa [dist_eq_norm] using h
  -- `U^L_{j+1}(B)` is invariant under the lifts of the translations which fix `B`
  have hinv : ∀ᶠ B in 𝓝 0, ∀ s ∈ S, (∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
      B (c.1, c.2 + s) = B c) → ∀ μ z,
        P.levelLandauConfig n m j hj B μ (z + φ s) = P.levelLandauConfig n m j hj B μ z := by
    filter_upwards [eventually_all.2 (htr n m j hj)] with B hB s _ hBs μ z
    have hfix : (LatticeSymm.translation s).fieldEquiv _ B = B := by
      rw [LatticeSymm.fieldEquiv_translation]
      funext ⟨μ', y⟩
      have h := hBs (μ', -s + y)
      rw [show -s + y + s = y by abel] at h
      simpa only [permField_apply, translateBond, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.addLeft_symm, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
        Equiv.coe_addLeft, Pi.one_apply, Units.val_one, one_smul] using h.symm
    have e : P.levelLandauConfig n m j hj B =
        StraightExtension.translate (P.levelLandauConfig n m j hj B) (g.centre s) := by
      have h := hB s
      rw [hfix] at h
      exact h.trans (CubeGrid.act_liftSymm_translation_inv g s _)
    calc P.levelLandauConfig n m j hj B μ (z + φ s)
        = StraightExtension.translate (P.levelLandauConfig n m j hj B) (g.centre s) μ
            (z + φ s) := congrFun (congrFun e μ) _
      _ = P.levelLandauConfig n m j hj B μ z := by
        change P.levelLandauConfig n m j hj B μ (z + g.centre s - g.centre s) = _
        rw [add_sub_cancel_right]
  have hfst : Tendsto (Prod.fst : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace hG) × (Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier) → _) (𝓝 (0, 1))
      (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  have hΦ := tendsto_logField_expField_gauge hG (n := (P.chainScales n m).cellNum (j + 1))
  filter_upwards [hex n m hm j hj, hfst.eventually (hGF n m hm j hj), hfst.eventually hinv,
    hΦ.eventually hinv, hfst.eventually hsmall, hΦ.eventually hsmall]
    with x ⟨u, hu, he⟩ hG₁ hi₁ hi₂ hs₁ hs₂ hA hgS
  -- the gauge transformation moves little, and the mean of its translates is invariant
  obtain ⟨v, hv, hvS, hve⟩ := Config.exists_gauge_eq_of_norm_add_sub_le hG P.isLogRadius
    (S.map φ) hG₁
    (fun _ hs μ z ↦ by
      obtain ⟨s, hsS, rfl⟩ := AddSubgroup.mem_map.1 hs
      exact hi₁ s hsS (hA s hsS) μ z)
    (fun _ hs μ z ↦ by
      obtain ⟨s, hsS, rfl⟩ := AddSubgroup.mem_map.1 hs
      exact hi₂ s hsS (logField_expField_gauge_add hG (hA s hsS) (hgS s hsS)) μ z)
    hu he.symm fun _ _ z ↦ by
      refine (Config.norm_gauge_add_sub_le he.symm (fun z ↦ G.unitary _ (hu z)) hs₁ hs₂ z _).trans
        (le_of_eq ?_)
      have hn : ((P.chainScales n m).size : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      simp only [ε]
      field_simp
      ring
  refine ⟨fun z ↦ ⟨v z, hv z⟩, fun s hs z ↦ ?_, hve.symm⟩
  exact congrArg (LieSpace.adHom hG) (Subtype.ext (hvS _ (AddSubgroup.mem_map_of_mem φ hs) z))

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

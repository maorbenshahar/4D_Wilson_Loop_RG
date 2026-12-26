module

public import CoreLean.WilsonLoop.Core.FineBondBlochFamily
public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelFormOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelGaugeFormSymbol
public import CoreLean.WilsonLoop.Core.MeanDomain

/-!
# The vertices of the operator of the gauge-fixing term

The gauge-fixing term `𝐆^{(2)}(B) = Σ_y Σ_{x ≠ y} |B̃(y, x)|²` of the form of a step (Core
`eq:unit-form`, `eq:unit-gauge-fixing`) has at a configuration `V` near `1` the operator
`A(V)ᵀ A(V)`, with the gauge-fixing map `A(V) : B ↦ (B̃(y, x))_{x, y}` at the average `M^j(V)` of
the level (`levelReFormOperatorAt_unitFormGauge`).  The value of `A(V) B` at `(x, y)` reads the
average and the form `B` on the box of `L y`, and the average reads `V` on a larger box, in the same
way on all the tori.  So `z ↦ A(e^{iz})` is one decimated bond-local stencil, and a Bloch vertex
family, with symbols at every pair of labels.  The rules for transposes and products then give the
symbols of the term (`eventually_hasLevelFormVertexSymbols_unitFormGauge`).

## Main statements

* `eventually_unitTransportsPreserveLie_nhds_one`: near the trivial configuration the transports of
  the blocks preserve `𝔤`.
* `ZeroCouplingSetting.analyticAt_comp_config_levelUnitDataAt_expField`: a holomorphic function of
  the average `M^j(V)` is real analytic in `z` at `V = e^{iz}`.
* `ZeroCouplingSetting.isDecimatedBondLocalStencil_bareLevelGaugeFixingMap`: **the stencil of the
  gauge-fixing map**.
* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareLevelGaugeFixingMap`: its vertices.
* `ZeroCouplingSetting.bareMapFamily_unitFormGauge_eventuallyEq`: the operator of the term is
  `Aᵀ A` near `z = 0`.

## References

Core `def:unit-form`(i), `eq:unit-form`, `eq:unit-gauge-fixing`, `lem:group-mean`,
`prop:relative-average`(viii).  Supplement `S-sec:symbols` ("Cosets", "Symbols"),
`S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GridMaps LatticePaths RelativeAverage

/-- **Near the trivial configuration the transports of the blocks preserve `𝔤`** at the
configurations with values in `G` (Core `def:unit-form`(i), `lem:group-mean`): the quotients of the
paths of the blocks are continuous in the configuration and are `1` at the trivial one
(`exists_unitTransportsPreserveLie`). -/
theorem eventually_unitTransportsPreserveLie_nhds_one {N : ℕ} [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) {m L : ℕ} [NeZero m] [NeZero (L * m)] :
    ∀ᶠ V : Config N (L * m) in 𝓝 1, LatticeKappa.IsGField G V →
      UnitTransportsPreserveLie G L V Finset.univ := by
  obtain ⟨r, hr, h⟩ := exists_unitTransportsPreserveLie hGc
  have hq (y : Site m) (x : BlockPaths.Pts (L / 2)) (i : Fin (nG (L / 2) x)) :
      ∀ᶠ V : Config N (L * m) in 𝓝 1, ‖((quotG V (scaleSite L y) (L / 2) x i :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < r :=
    (continuous_quotG _ _ x i).continuousAt.eventually_norm_units_val_sub_one_lt
      (by simp [quotG, holG]) hr
  filter_upwards [eventually_all.2 fun y ↦ eventually_all.2 fun x ↦ eventually_all.2 fun i ↦
    hq y x i] with V hV hG
  exact h V _ hG fun y _ x _ i ↦ hV y x i

namespace ZeroCouplingSetting

open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-! ### The average at `e^{iz}` near `z = 0` -/

/-- **A holomorphic function `F` of the average `M^j(V)` is real analytic in `z` at `V = e^{iz}`**,
at `z = 0` (Core `lem:average-domain`(ii), `thm:unit-lattice`(iii)): the average is holomorphic in
the configuration near `1` (`analyticAt_unitConfig_apply`), where it is `1`. -/
theorem analyticAt_comp_config_levelUnitDataAt_expField (hj : j ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Config N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1)) → F)
    (hf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p₀ : E}
      {V : E → Config N ((P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1))},
      (∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ)) p₀) → V p₀ = 1 → AnalyticAt ℂ (fun p ↦ f (V p)) p₀) :
    AnalyticAt ℝ (fun z ↦ f (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).config) 0 := by
  have h1 : ((expField h𝔤 1 0).toConfig.cast (P.chainScales n m).size_eq_nn.symm).cast
      (P.size_eq_N0_levelSeq n m j hj) = 1 := by
    rw [P.expField_cast_zero, Config.cast_one]
  simp only [levelUnitDataAt_eq, levelUnitData_config_eq_unitConfig]
  refine Config.analyticAt_comp_of_forall_analyticAt
    (U := fun z ↦ ((expField h𝔤 1 z).toConfig.cast (P.chainScales n m).size_eq_nn.symm).cast
      (P.size_eq_N0_levelSeq n m j hj))
    (F := fun U ↦ f (unitConfig (P.levelSeq n m j hj) P.r U j _)) (fun V X₀ hV hV₀ ↦ ?_)
    ((P.analyticFamilyAt_expField_cast n m).cast _)
  refine hf (fun σ w ↦ analyticAt_unitConfig_apply P.isLogRadius.pos P.isLogRadius.lt_one.le
    (Nat.le_succ_of_le hj) hV (hV₀.trans h1) σ w) ?_
  rw [hV₀.trans h1]
  exact unitConfig_one (Nat.le_succ_of_le hj)

/-- **The transports of the average `M^j(e^{iz})` preserve `𝔤` for `z` near `0`**, on every torus
(Core `def:unit-form`(i), `lem:average`(i)). -/
theorem eventually_unitTransportsPreserveLie_levelUnitDataAt_expField (n m j : ℕ) (hj : j ≤ n) :
    ∀ᶠ z in 𝓝 0, UnitTransportsPreserveLie G (P.chainScales n m).L
      (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).config Finset.univ := by
  have ht : Tendsto
      (fun z ↦ (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).config) (𝓝 0) (𝓝 1) := by
    refine Config.AnalyticFamilyAt.tendsto (fun σ w ↦ ?_) ?_
    · exact P.analyticAt_comp_config_levelUnitDataAt_expField hj
        (fun V ↦ ((V σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
        fun hV _ ↦ hV σ w
    · rw [levelUnitDataAt_eq, P.expField_cast_zero, P.config_levelUnitData_one n m j hj]
  exact (ht.eventually (eventually_unitTransportsPreserveLie_nhds_one G G.isClosed_mats)).mono
    fun z hz ↦ hz (isGField_config_torusUnitData _ P.isLogRadius (P.isGField_expField_cast n m z))

/-! ### The gauge-fixing map -/

/-- The gauge-fixing map of the level at `e^{iz}` is real analytic at `z = 0` (Core
`eq:unit-gauge-fixing`, `lem:group-mean`). -/
theorem analyticAt_bareLevelGaugeFixingMap (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily h𝔤 (P.levelGaugeFixingMapAt n m j hj)) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ↥(blockPtsNonCentre L) ×
    Site (P.levelSize n m (j + 1)) ↦ LieSpace h𝔤).symm.analyticAt _).comp
      (analyticAt_pi_iff.2 fun p ↦ ?_)
  refine ((LieSpace.proj h𝔤).toContinuousLinearMap.analyticAt _).comp
    (P.analyticAt_comp_config_levelUnitDataAt_expField hj (fun V ↦
      unitTransportLin (P.chainScales n m).L V
        (p.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm)
        (p.1 : blockPts L) (LieSpace.valForm1L2 h𝔤 _ f)) fun hV h1 ↦ ?_)
  exact (analyticAt_unitTransportLin_comp hV (by rw [h1]; exact goodAt_oneC _ _) _).clm_apply
    analyticAt_const

/-- **A row of the gauge-fixing map in the chart of the cells** (Core `eq:unit-gauge-fixing`): the
value at the point `(x, t)` of the cell `a` is the transport `B̃(y, x)` from the site `y` of
`T^{(j+1)}` at the offset `t` from the centre of `a`. -/
theorem levelGaugeFixingMapAt_apply (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)))
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : ↥(blockPtsNonCentre L) × (Fin 4 → Fin (L ^ (n + 1 - (j + 1))))) :
    (P.levelGaugeFixingMapAt n m j hj V f).ofLp
        (((P.towerChart n m (j + 1) (Nat.succ_le_succ hj)).prodSnd _).equiv (a, d)) =
      LieSpace.proj h𝔤 (unitTransportLin (P.chainScales n m).L
        (P.levelUnitDataAt n m j hj V).config
        (P.levelTranslationHom n m j a + fun i ↦ (blockOffset _ (d.2 i) : ZMod _))
        (d.1 : blockPts L) (LieSpace.valForm1L2 h𝔤 _ f)) := by
  change LieSpace.proj h𝔤 (unitTransportLin _ _ (Site.cast _
    ((P.towerChart n m (j + 1) (Nat.succ_le_succ hj)).equiv (a, d.2))) _ _) = _
  rw [towerChart_equiv_apply, Site.cast_add, Site.cast_cast, Site.cast_rfl,
    P.cast_towerTranslationHom_succ hj]
  rfl

/-- **The gauge-fixing map in the fine field is one decimated bond-local stencil** (Core
`eq:unit-gauge-fixing`, `prop:relative-average`(viii); Supplement `S-sec:symbols`, "Symbols"), with
the coefficients of any reference torus `𝕋_{m'}` which contains the boxes: a row reads the average
of the level and the form on the box of `L y` (`unitTransportLin_apply_eq_of_agree`), and the
average reads the fine configuration on a larger box (`levelUnitDataAt_config_agree`). -/
theorem isDecimatedBondLocalStencil_bareLevelGaugeFixingMap (hj : j ≤ n) {R : ℕ}
    (hR : L ^ (n + 1 - j) + (3 * (L / 2) + 1) ≤ R)
    (hc : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1))
    (hf : 2 * radL ((L - 1) / 2) j R < P.levelSize n m' 0) (m : ℕ) :
    IsDecimatedBondLocalStencil (P.levelBondChart n m j hj)
      ((P.towerChart n m (j + 1) (Nat.succ_le_succ hj)).prodSnd ↥(blockPtsNonCentre L))
      id (P.towerTranslationHom n m 0) ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.levelBondChart n m' j hj)
        ((P.towerChart n m' (j + 1) (Nat.succ_le_succ hj)).prodSnd ↥(blockPtsNonCentre L))
        (bareMapFamily h𝔤 (P.levelGaugeFixingMapAt n m' j hj)))
      (bareMapFamily h𝔤 (P.levelGaugeFixingMapAt n m j hj)) := by
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  have (l : ℕ) : NeZero (L * (P.chainScales n l).cellNum (j + 1)) :=
    inferInstanceAs (NeZero ((P.chainScales n l).L * (P.chainScales n l).cellNum (j + 1)))
  have hV := P.levelUnitDataAt_config_agree hj (P.agreeOn_expField_reference hf b a)
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', levelGaugeFixingMapAt_apply]
  refine congrArg (LieSpace.proj _) (unitTransportLin_apply_eq_of_agree P.odd_L
    ((P.chainScales n m).two_le_cellNum _) ((P.chainScales n m').two_le_cellNum _) ?_ _)
  -- the box of `L y` in the box of the radius `R` from the centre of the cell
  let o : Fin 4 → ℤ := fun i ↦ (L : ℤ) * blockOffset (L ^ (n + 1 - (j + 1))) (d.2 i)
  have hsite (l : ℕ) (x : Site ((P.chainScales n l).cellNum (n + 1))) (v : Fin 4 → ℤ) :
      ofs (scaleSite (P.chainScales n l).L (P.levelTranslationHom n l j x +
        fun i ↦ (blockOffset (L ^ (n + 1 - (j + 1))) (d.2 i) : ZMod _))) v =
        ofs (P.levelFineSiteHom n l j x) (o + v) := by
    rw [← ofs_ofs, scaleSite_add, scaleSite_intCast]
    rfl
  intro v hv ν
  have hb (i : Fin 4) : |(o + v) i| ≤ (R : ℤ) := by
    have h1 := natAbs_blockOffset_le P.odd_L.pow (d.2 i)
    have h2 : |v i| ≤ ((3 * (L / 2) + 1 : ℕ) : ℤ) :=
      setOf_inR_subset_offsetBox (L / 2) (a := (ν, v)) hv i
    have h3 : L * L ^ (n + 1 - (j + 1)) = L ^ (n + 1 - j) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : |o i| ≤ ((L ^ (n + 1 - j) : ℕ) : ℤ) := by
      rw [← h3, Nat.cast_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg L), Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (Int.natCast_nonneg L)
    exact (abs_add_le _ _).trans ((add_le_add h4 h2).trans (by exact_mod_cast hR))
  have h1 := hV _ hb ν
  have h2 := P.levelBondChart_reference_agree hj hc hg hb ν
  rw [← hsite, ← hsite] at h1 h2
  exact ⟨h1.symm, (congrArg LieSpace.val h2).symm⟩

/-- **The Bloch vertex family of the gauge-fixing map** `z ↦ A(e^{iz})` of the level `j` (Core
`eq:unit-gauge-fixing`; Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`), for every
setting, with symbols at every pair of labels.  At `0` the symbol is that of `A(1)`
(`exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`). -/
theorem exists_isBlochFibreFamilyAlong_bareLevelGaugeFixingMap (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (P.towerChart n m (j + 1) (Nat.succ_le_succ hj)).prodSnd ↥(blockPtsNonCentre L))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ translationL2 ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
          (↥(blockPtsNonCentre L) × Site (P.levelSize n m (j + 1))))
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelGaugeFixingMapAt n m j hj)) s := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  let R := L ^ (n + 1 - j) + (3 * (L / 2) + 1)
  obtain ⟨m', hc, hf⟩ := (((P.tendsto_chainScales_cellNum n (n + 1)).eventually_gt_atTop
    (2 * (R + L ^ (n + 1 - j)))).and ((P.tendsto_chainScales_cellNum n (n + 1)).eventually_gt_atTop
      (2 * radL ((L - 1) / 2) j R))).exists
  obtain ⟨σ, hσ, hσp, hs⟩ := P.exists_hasFibreSymbol_extend_levelGaugeFixingMapOne n j hj
  simp only [← levelGaugeFixingMapAt_one] at hs
  obtain ⟨s, -, h⟩ := P.exists_isBlochFibreFamilyAlong_bareMapFamily_of_reference (m' := m')
    (A := fun m ↦ P.levelGaugeFixingMapAt n m j hj)
    (.of_forall fun m ↦ P.isDecimatedBondLocalStencil_bareLevelGaugeFixingMap hj le_rfl hc
      (hf.trans_le (P.cellNum_le_levelSize (Nat.zero_le _))) m)
    (fun m ↦ (P.analyticAt_bareLevelGaugeFixingMap n m j hj).contDiffAt) hs hσ hσp
  exact ⟨s, h⟩

/-! ### The gauge-fixing term -/

/-- **The operator of the gauge-fixing term at `e^{iz}` is `A(e^{iz})ᵀ A(e^{iz})`** for `z` near
`0`, on every torus (`levelReFormOperatorAt_unitFormGauge`). -/
theorem bareMapFamily_unitFormGauge_eventuallyEq (n m j : ℕ) (hj : j ≤ n) :
    bareMapFamily h𝔤 (P.levelReFormOperatorAt unitFormGauge n m j hj) =ᶠ[𝓝 0] fun z ↦
      (ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelGaugeFixingMapAt n m j hj) z)).comp
        (bareMapFamily h𝔤 (P.levelGaugeFixingMapAt n m j hj) z) := by
  filter_upwards [P.eventually_unitTransportsPreserveLie_levelUnitDataAt_expField n m j hj]
    with z hz
  rw [bareMapFamily, P.levelReFormOperatorAt_unitFormGauge n m j hj hz, bareMapFamily,
    ← LinearMap.adjoint_toContinuousLinearMap]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop

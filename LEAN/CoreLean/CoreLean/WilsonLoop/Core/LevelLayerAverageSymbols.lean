module

public import CoreLean.GridQLayer
public import CoreLean.WilsonLoop.Core.BlochVertexFamily
public import CoreLean.WilsonLoop.Core.BlockOffsetDecomposition
public import CoreLean.WilsonLoop.Core.BondStencilCovariance
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance
public import CoreLean.WilsonLoop.Core.ReferenceBondStencil
public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol

/-!
# Bloch symbols of the average of the old sequence

## Main statements

* `isDecimatedBondLocalStencil_bareLevelLayerAverage` gives one stencil for the
  average on all sufficiently large tori of the chain.
* `exists_isBlochVertexFamilyAlong_bareLevelLayerAverage` gives the Bloch family
  of the average as a function of the field on the fine lattice.

## Implementation notes

Use `GridMaps.Qcomp_agree` to read a whole row on a reference torus, including
the dependence of every step on the successive averaged configurations.
Both the input form and the configuration are read on the fine lattice.
At zero the composite symbol in the units of the levels carries the factor
`L^(-2j)` when read in the original units.

## References

Core `def:operators`(i), `eq:composite-linear-part`, `prop:relative-average-order`(i),
`def:unit-form`. Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths MultiscaleAverages SequenceAverages
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- The fine configuration in the pair of Core `def:unit-form` is the original one.
The average of the sequence is read on the unit lattice by the two isometries. -/
theorem levelLayerAverageAt_eq (hj : j ≤ n) (U : Config N (P.levelSize n m 0)) :
    P.levelLayerAverageAt n m j hj U =
      (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
        (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ
      LieSpace.compressL2 h𝔤 ((Qseq (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU U ∘ₗ
        (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
          (Site (P.levelSize n m 0))).toLinearMap).restrictScalars ℝ) := by
  unfold levelLayerAverageAt PairConcrete.Data.layerAverageL2
  simp only [levelUnitDataAt, levelUnitData_pair, pairData, Config.cast_cast]
  exact congrArg (fun V ↦ _ ∘ₗ LieSpace.compressL2 h𝔤 ((Qseq (P.levelSeq n m j hj)
    (Average.InBall P.r) Average.logU V ∘ₗ _).restrictScalars ℝ)) (Config.cast_rfl U)

/-- The bare average is real analytic at zero on each torus (Core
`prop:relative-average-order`(i), `def:operators`(i)). -/
theorem analyticAt_bareLevelLayerAverage (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj)) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  simp only [levelLayerAverageAt_eq]
  let T := (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ LieSpace.projL2 h𝔤 _
  exact (T.toContinuousLinearMap.analyticAt _).comp
    ((analyticFamilyAt_expField h𝔤 1 0).analyticAt_qseq (S := P.levelSeq n m j hj)
      (by rw [expField_zero, GField.toConfig_one]) P.isLogRadius.pos (LieSpace.valForm1L2 h𝔤 _ f))

/-- **A row of the old-sequence average** (Core `def:operators`(i),
`eq:composite-linear-part`). The layer bond at the cell offset `d` reads the
composite average at that offset from the corresponding centre of the tower. -/
theorem levelLayerAverageAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)))
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.levelLayerAverageAt n m j hj U f).ofLp ((P.levelBondChart n m j hj).equiv (a, d)) =
      LieSpace.proj h𝔤
        (Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU U j (LieSpace.valForm1L2 h𝔤 _ f) d.1
            (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d.2 i))) := by
  rw [levelLayerAverageAt_eq, (P.isFull_levelSeq n m j hj).Qseq_eq
    (Average.InBall P.r) Average.logU U,
    P.levelBondChart_eq_map_towerBondChart n m j hj]
  rw [levelUnitForm1L2, LieSpace.castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm]
  let e := (P.isFull_levelSeq n m j hj).lbondEquiv
  let c := Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)
  let t := (P.towerBondChart n m j (hj.trans n.le_succ)).equiv (a, d)
  let B := Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
    (Average.InBall P.r) Average.logU U j (LieSpace.valForm1L2 h𝔤 _ f)
  change LieSpace.proj h𝔤 (Function.uncurry B (e (e.symm (c.symm (c t))))) = _
  rw [c.symm_apply_apply, e.apply_symm_apply t]
  simp only [t, towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
    towerChart_equiv_apply, Site.cast_intCast]
  rfl

/-- **One stencil for the old-sequence average** (Core `def:operators`(i),
`prop:relative-average-order`(i), Supplement `S-sec:symbols`). The reference torus
`m'` contains the fine box of each row without overlap. The cell side bound on both
tori ensures the single-step boxes used in `GridMaps.Qcomp_agree` fit at every step. -/
theorem isDecimatedBondLocalStencil_bareLevelLayerAverage (hj : j ≤ n)
    (hm : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n m).cellNum (n + 1))
    (hm' : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n m').cellNum (n + 1))
    (hc : 2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1)) <
      (P.chainScales n m').cellNum (n + 1)) :
    IsDecimatedBondLocalStencil (P.towerBondChart n m 0 (Nat.zero_le _))
      (P.levelBondChart n m j hj) id (P.towerTranslationHom n m 0)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerBondChart n m' 0 (Nat.zero_le _))
        (P.levelBondChart n m' j hj)
        (bareMapFamily h𝔤 (P.levelLayerAverageAt n m' j hj)))
      (bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj)) := by
  have hs (l : ℕ) (hl : 2 * (7 * ((L - 1) / 2) + 2) < (P.chainScales n l).cellNum (n + 1))
      (i : ℕ) (hi : i < j) :
      2 * ((7 * ((L - 1) / 2) + 2 : ℕ) : ℤ) < (P.levelSize n l i : ℤ) := by
    rw [← P.pow_mul_cellNum_eq_levelSize n l i (by omega)]
    exact_mod_cast hl.trans_le (Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _))
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  let b' := fun x : Fin 4 × Site (P.levelSize n m' 0) ↦
    b (x.1, ofs (P.towerTranslationHom n m 0 a) (ZMod.piValMinAbs x.2))
  have hf : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j)) < P.levelSize n m' 0 := by
    rw [← P.pow_mul_cellNum_eq_levelSize n m' 0 (Nat.zero_le _)]
    exact lt_of_lt_of_le (by omega : _ < (P.chainScales n m').cellNum (n + 1))
      (Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _))
  have he (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤
      (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) : ℤ)) :
      ZMod.piValMinAbs (fun i ↦ (v i : ZMod (P.levelSize n m' 0))) = v :=
    ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ by have := hv i; omega
  have ht := hj.trans n.le_succ
  have hQ := Qcomp_agree (P.chainScales n m).blockRadius
    (Average.InBall P.r) Average.logU
    (expField h𝔤 1 b).toConfig (expField h𝔤 1 b').toConfig
    (LieSpace.valForm1L2 h𝔤 _ f) (LieSpace.valForm1L2 h𝔤 _ g) j (hs m hm) (hs m' hm') j
    (P.le_chainScales_k m ht) (P.le_chainScales_k m' ht) le_rfl
    (P.towerTranslationHom n m j a) (P.towerTranslationHom n m' j 0) (L ^ (n + 1 - j))
  rw [P.upN_towerTranslationHom ht] at hQ
  erw [P.upN_towerTranslationHom (m := m') ht] at hQ
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', levelLayerAverageAt_apply]
  apply congrArg (LieSpace.proj _)
  symm
  refine hQ ?_ ?_ _ ?_ _
  · intro v hv μ
    change (expField h𝔤 1 b').toConfig μ (ofs (P.towerTranslationHom n m' 0 0) v) =
      (expField h𝔤 1 b).toConfig μ (ofs (P.towerTranslationHom n m 0 a) v)
    simp only [GField.toConfig_apply, expField_apply, b', ofs, map_zero, zero_add, he v hv]
    rfl
  · intro v hv μ
    obtain ⟨p, t, hp, hp'⟩ :=
      exists_piValMinAbs_mul_add_blockOffset (pow_pos P.odd_L.pos _) hc v hv
    have hchart (l : ℕ) (x : Site ((P.chainScales n l).cellNum (n + 1))) :
        (P.towerBondChart n l 0 (Nat.zero_le _)).equiv (ofs x p, (μ, t)) =
          (μ, ofs (P.towerTranslationHom n l 0 x) v) := by
      simp only [towerBondChart, AddAction.FundamentalChart.prodSnd_equiv_apply,
        towerChart_equiv_apply, Site.cast_intCast, ofs, map_add,
        P.towerTranslationHom_intCast (Nat.zero_le _), add_assoc]
      refine Prod.ext rfl (congrArg (_ + ·) ?_)
      funext i
      simp only [Pi.add_apply, hp, Int.cast_add, Nat.cast_pow, Nat.sub_zero]
    have hx := hg (fun i ↦ (p i : ZMod ((P.chainScales n m').cellNum (n + 1)))) (μ, t)
    rw [hp'] at hx
    change LieSpace.val (g.ofLp (μ, ofs (P.towerTranslationHom n m' 0 0) v)) =
      LieSpace.val (f.ofLp (μ, ofs (P.towerTranslationHom n m 0 a) v))
    rw [← hchart m' 0, ← hchart m a]
    simpa only [ofs, zero_add, id] using congrArg LieSpace.val hx
  · intro i
    rw [Int.abs_eq_natAbs]
    have := natAbs_blockOffset_le P.odd_L.pow (d.2 i)
    omega

/-- At the trivial field the layer average is the composite of the level steps
in the original units, read through the fixed unit-lattice equivalence
(Core `def:operators`(i), `eq:composite-linear-part`). -/
theorem levelLayerAverageAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelLayerAverageAt n m j hj 1 =
      ((L : ℝ) ^ (2 * j))⁻¹ • ((P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap ∘ₗ
        seqComp (P.chainLevelStep n m 1) j) := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_Qseq_one h𝔤
    (inN := Average.InBall P.r) Average.logU_one
  rw [P.levelStep_levelSeq_one n m j hj] at h
  rw [P.levelLayerAverageAt_eq hj]
  have he := congrArg (fun Q ↦ (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ Q) h
  rw [LinearMap.comp_smul] at he
  refine he.trans ?_
  refine congrArg (_ • ·) (LinearMap.ext fun f ↦ ?_)
  exact congrArg (P.levelUnitForm1L2 n m j hj).symm
    (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).apply_symm_apply _)

/-- **The fibre symbol of the average at the trivial configuration** (Supplement
`S-sec:symbols`). The output relabelling cancels the transport of the output chart.
The only change in the composite symbol is the scalar `L^(-2j)`. -/
theorem exists_hasFibreSymbol_levelLayerAverageAt_one (n j : ℕ) (hj : j ≤ n) :
    ∃ q : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous q ∧ MomentumPeriodic q ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
          (P.levelLayerAverageAt n m j hj 1)) q := by
  obtain ⟨q, hq, hcont, hper, _⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j (hj.trans n.le_succ)
  let r := ((L : ℝ) ^ (2 * j))⁻¹
  refine ⟨fun p ↦ (r : ℂ) • q p, hcont.const_smul (r : ℂ),
    fun ℓ hℓ p ↦ congrArg ((r : ℂ) • ·) (hper ℓ hℓ p), ?_⟩
  filter_upwards [hq] with m hm k
  rw [← hm, P.levelBondChart_eq_map_towerBondChart n m j hj,
    levelLayerAverageAt_one, map_smul, ← Complex.coe_smul, blochFibre_smul,
    RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m j)))]
  simp only [levelUnitForm1L2, LieSpace.castForm1L2, LinearIsometryEquiv.piLpCongrLeft_symm,
    RealForm.piLp_extendHom_piLpCongrLeft]
  refine congrArg ((r : ℂ) • ·) (LinearMap.ext fun f ↦ ?_)
  rw [blochFibre_apply, blochFibre_apply, blochRestrict_map]
  simp only [LinearMap.comp_apply, Equiv.symm_symm]
  congr 1
  funext x
  simp only [LinearMap.funLeft_apply]
  exact congrArg _ ((Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm_apply_apply x)

/-- **The Bloch vertex family of the average of the old sequence** (Core
`def:operators`(i), Supplement `S-eq:vertex-symbols`). For fixed step and level
one reference torus works for every sufficiently large torus in the chain. -/
theorem exists_isBlochVertexFamilyAlong_bareLevelLayerAverage (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj)) s := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  let R := radL ((L - 1) / 2) j (L ^ (n + 1 - j))
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hlarge := hK.eventually_gt_atTop (2 * (7 * ((L - 1) / 2) + 2))
  obtain ⟨m', hm', hc⟩ := (hlarge.and (hK.eventually_gt_atTop (2 * (R + L ^ (n + 1))))).exists
  have hS := hlarge.mono fun m hm ↦ P.isDecimatedBondLocalStencil_bareLevelLayerAverage
    (m := m) (m' := m') hj hm hm' hc
  obtain ⟨q, hcont, hper, hq⟩ := P.exists_hasFibreSymbol_levelLayerAverageAt_one n j hj
  refine ⟨{ f₀ := q, g₁ := _, g₁' := _, g₁₀ := _, g₂ := _ }, {
    isComplexification_left := fun m ↦ isComplexification_bondTranslationRep
      (P.towerTranslationHom n m 0) _
    isComplexification_right := fun m ↦ isComplexification_bondTranslationRep
      (P.levelFineSiteHom n m j) _
    isComplexification_field := fun _ ↦ RealForm.isComplexification_translation _ _ _
    isCovariantNear := hS.mono fun m hm _ ↦
      hm.isCovariantNear (.id _) (P.towerTranslationHom n m 0) 0
    contDiffAt := .of_forall fun m _ ↦ (P.analyticAt_bareLevelLayerAverage n m j hj).contDiffAt
    symbol_zero := ?_
    hasBlochVertexSymbols := hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
      (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1))
      (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m 0)
      hK (fun _ ↦ one_mul _) (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
      (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
      (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
      (fun m ↦ (P.towerChart_isAffineIntChart n m 0 _).prodSnd_isAffineIntOver _)
      ?_ ?_ ?_ (hS.mono fun _ hm _ ↦ hm) _ _ _ }⟩
  · simp only [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap]
    exact hq.isTorusSymbolAlong_of_continuousOn hper {0} hcont.continuousOn
  · exact .of_forall fun _ z ↦ by simp
  · exact .of_forall fun _ z ↦ P.towerTranslationHom_intCast (Nat.zero_le _) z
  · exact contDiffAt_referenceStencilCoeff _ _
      (P.analyticAt_bareLevelLayerAverage n m' j hj).contDiffAt

end CoreLean.WilsonLoop.ZeroCouplingSetting

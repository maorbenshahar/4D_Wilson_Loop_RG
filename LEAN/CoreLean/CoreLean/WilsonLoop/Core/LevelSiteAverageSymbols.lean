import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
import CoreLean.WilsonLoop.Core.BlockOffsetDecomposition
import CoreLean.WilsonLoop.Core.BondStencilCovariance
import CoreLean.WilsonLoop.Core.ExpFieldChart
import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
import CoreLean.WilsonLoop.Core.FieldComplexification
import CoreLean.WilsonLoop.Core.GridSiteAverage
import CoreLean.WilsonLoop.Core.LandauSystemOne
import CoreLean.WilsonLoop.Core.LevelConfigAgreement
import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
import CoreLean.WilsonLoop.Core.ReferenceBondStencil
import CoreLean.WilsonLoop.Core.StencilBlochVertices

/-!
# The site average of the old sequence in the fine field

## Main definitions

* `levelSiteAverageAt` and `levelSiteAverageStarAt` read the real compressions of
  `Qpseq` and `QpseqStar` through the fixed labelling of the sites of level `j`.

## Main statements

* `isDecimatedBondLocalStencil_bareLevelSiteAverage` uses a single reference torus
  for every row on the chain, by `GridMaps.Qpcomp_agree`.
* `exists_isBlochVertexFamilyAlong_bareLevelSiteAverage` and
  `exists_isBlochVertexFamilyAlong_bareLevelSiteAverageStar` give the symbols of
  `Q'` and its weighted transpose in the fine field.

## References

Core `eq:block-average`, `def:operators`(ii)–(iii), `def:landau-operators`(ii).
Supplement `S-sec:symbols`, `S-eq:vertex-symbols`, `S-eq:g-one-inverse`.
-/

open Filter Representation
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths MultiscaleAverages SequenceAverages SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- The compression of `Q'` on the sites of the old sequence (Core `def:operators`(iii)).
The isometry reads layer data in the coordinates of the pinned Laplacian. -/
def levelSiteAverageAt (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.levelSize n m 0)) :
    LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →ₗ[ℝ] LieSpace.L2 h𝔤 (Site (P.levelSize n m j)) :=
  ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap ∘ₗ
    LieSpace.compressL2 h𝔤 ((Qpseq (P.levelSeq n m j hj)
      (Average.InBall P.r) Average.logU U).restrictScalars ℝ)

/-- The weighted transpose on the same sites (Core `def:landau-operators`(ii)). -/
def levelSiteAverageStarAt (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.levelSize n m 0)) :
    LieSpace.L2 h𝔤 (Site (P.levelSize n m j)) →ₗ[ℝ] LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) :=
  LieSpace.compressL2 h𝔤 ((QpseqStar (P.levelSeq n m j hj)
    (Average.InBall P.r) Average.logU U).restrictScalars ℝ) ∘ₗ
      ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).symm.toLinearMap

/-- The factor between the weighted transpose and the adjoint is independent of
the torus (Core `eq:pairing`). -/
theorem levelSiteAverageStarAt_eq (hj : j ≤ n) (U : Config N (P.levelSize n m 0)) :
    P.levelSiteAverageStarAt n m j hj U =
      ((L : ℝ) ^ j) ^ 4 • (P.levelSiteAverageAt n m j hj U).adjoint := by
  have ht := (P.isFull_levelSeq n m j hj).compressL2_QpseqStar h𝔤
    (inN := Average.InBall P.r) (log := Average.logU) U
  rw [sp_div_a0] at ht
  refine (congrArg (· ∘ₗ ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).symm.toLinearMap) ht).trans ?_
  have ha := LinearMap.adjoint_comp ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap
    (LieSpace.compressL2 h𝔤 ((Qpseq (P.levelSeq n m j hj)
      (Average.InBall P.r) Average.logU U).restrictScalars ℝ))
  rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm] at ha
  rw [LinearMap.smul_comp]
  exact congrArg (((L : ℝ) ^ j) ^ 4 • ·) ha.symm

/-- At the trivial field the site average is the composite in the pinned
Laplacian, with the normalisation of each level undone (Core `def:operators`(ii)). -/
theorem levelSiteAverageAt_one (n m j : ℕ) (hj : j ≤ n) :
    P.levelSiteAverageAt n m j hj 1 =
      ((L : ℝ) ^ (2 * j))⁻¹ • seqComp (P.chainLevelGaugeAverage n m 1) j := by
  have h := (P.isFull_levelSeq n m j hj).compressL2_Qpseq_one h𝔤
    (inN := Average.InBall P.r) Average.logU_one
  rw [P.levelGaugeAverage_levelSeq_one n m j hj] at h
  refine (congrArg (((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap ∘ₗ ·) h).trans ?_
  rw [LinearMap.comp_smul]
  refine congrArg (_ • ·) (LinearMap.ext fun f ↦ ?_)
  exact ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).apply_symm_apply _

/-- The bare site average is analytic at zero on each torus (Core `eq:block-average`). -/
theorem analyticAt_bareLevelSiteAverage (n m j : ℕ) (hj : j ≤ n) :
    AnalyticAt ℝ (bareMapFamily h𝔤 (P.levelSiteAverageAt n m j hj)) 0 := by
  unfold bareMapFamily
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  let T := ((P.isFull_levelSeq n m j hj).bptL2 h𝔤).toLinearMap ∘ₗ LieSpace.projL2 h𝔤 _
  exact (T.toContinuousLinearMap.analyticAt _).comp
    ((analyticFamilyAt_expField h𝔤 1 0).analyticAt_qpseq (S := P.levelSeq n m j hj)
      (by rw [expField_zero, GField.toConfig_one]) P.isLogRadius.pos (LieSpace.valL2 h𝔤 _ f))

/-- A row of `Q'` reads the composite at its offset from the centre of the cell
(Core `eq:block-average`, Supplement `S-sec:symbols`). -/
theorem levelSiteAverageAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)))
    (a : Site ((P.chainScales n m).cellNum (n + 1))) (d : Fin 4 → Fin (L ^ (n + 1 - j))) :
    (P.levelSiteAverageAt n m j hj U f).ofLp
      ((P.towerChart n m j (hj.trans n.le_succ)).equiv (a, d)) =
      LieSpace.proj h𝔤
        (Qpcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU U j (LieSpace.valL2 h𝔤 _ f)
            (ofs (P.towerTranslationHom n m j a) fun i ↦ blockOffset _ (d i))) := by
  rw [levelSiteAverageAt, (P.isFull_levelSeq n m j hj).Qpseq_eq
    (Average.InBall P.r) Average.logU U]
  let e := (P.isFull_levelSeq n m j hj).bptEquiv
  let t := (P.towerChart n m j (hj.trans n.le_succ)).equiv (a, d)
  let B := Qpcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
    (Average.InBall P.r) Average.logU U j (LieSpace.valL2 h𝔤 _ f)
  change LieSpace.proj h𝔤 (B (e (e.symm t))) = _
  rw [e.apply_symm_apply t]
  simp only [t, towerChart_equiv_apply, Site.cast_intCast]
  rfl

/-- At fixed level `j` a box on one reference torus `m'` suffices for the
site average on every torus `m`. The only size condition is on the reference
cell count (Core `eq:block-average`, Supplement `S-sec:symbols`). -/
theorem isDecimatedBondLocalStencil_bareLevelSiteAverage (hj : j ≤ n)
    (hc : 2 * (radL ((L - 1) / 2) j (L ^ (n + 1 - j)) + L ^ (n + 1)) <
      (P.chainScales n m').cellNum (n + 1)) :
    IsDecimatedBondLocalStencil (P.towerChart n m 0 (Nat.zero_le _))
      (P.towerChart n m j (hj.trans n.le_succ)) id (P.towerTranslationHom n m 0)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.towerChart n m' 0 (Nat.zero_le _))
        (P.towerChart n m' j (hj.trans n.le_succ))
        (bareMapFamily h𝔤 (P.levelSiteAverageAt n m' j hj)))
      (bareMapFamily h𝔤 (P.levelSiteAverageAt n m j hj)) := by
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
  have hQ := Qpcomp_agree (P.chainScales n m).blockRadius
    (Average.InBall P.r) Average.logU
    (expField h𝔤 1 b).toConfig (expField h𝔤 1 b').toConfig
    (LieSpace.valL2 h𝔤 _ f) (LieSpace.valL2 h𝔤 _ g) j
    (P.le_chainScales_k m ht) (P.le_chainScales_k m' ht)
    (P.towerTranslationHom n m j a) (P.towerTranslationHom n m' j 0) (L ^ (n + 1 - j))
  rw [P.upN_towerTranslationHom ht] at hQ
  erw [P.upN_towerTranslationHom (m := m') ht] at hQ
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', levelSiteAverageAt_apply]
  apply congrArg (LieSpace.proj _)
  symm
  refine hQ ?_ ?_ _ ?_
  · intro v hv μ
    change (expField h𝔤 1 b').toConfig μ (ofs (P.towerTranslationHom n m' 0 0) v) =
      (expField h𝔤 1 b).toConfig μ (ofs (P.towerTranslationHom n m 0 a) v)
    simp only [GField.toConfig_apply, expField_apply, b', ofs, map_zero, zero_add, he v hv]
    rfl
  · intro v hv
    obtain ⟨p, t, hp, hp'⟩ :=
      exists_piValMinAbs_mul_add_blockOffset (pow_pos P.odd_L.pos _) hc v hv
    have hchart (l : ℕ) (x : Site ((P.chainScales n l).cellNum (n + 1))) :
        (P.towerChart n l 0 (Nat.zero_le _)).equiv (ofs x p, t) =
          ofs (P.towerTranslationHom n l 0 x) v := by
      simp only [towerChart_equiv_apply, Site.cast_intCast, ofs, map_add,
        P.towerTranslationHom_intCast (Nat.zero_le _), add_assoc]
      refine congrArg (_ + ·) ?_
      funext i
      simp only [Pi.add_apply, hp, Int.cast_add, Nat.cast_pow, Nat.sub_zero]
    have hx := hg (fun i ↦ (p i : ZMod ((P.chainScales n m').cellNum (n + 1)))) t
    rw [hp'] at hx
    change LieSpace.val (g.ofLp (ofs (P.towerTranslationHom n m' 0 0) v)) =
      LieSpace.val (f.ofLp (ofs (P.towerTranslationHom n m 0 a) v))
    rw [← hchart m' 0, ← hchart m a]
    simpa only [ofs, zero_add, id] using congrArg LieSpace.val hx
  · intro i
    rw [Int.abs_eq_natAbs]
    have := natAbs_blockOffset_le P.odd_L.pow (d i)
    omega

/-- The vertex symbols of the site average in the fine field (Core `def:operators`(iii),
Supplement `S-eq:vertex-symbols`). The value at zero is the composite symbol of the
level gauge averages with the scalar `L^(-2j)`. -/
theorem exists_isBlochVertexFamilyAlong_bareLevelSiteAverage (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) j)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelSiteAverageAt n m j hj)) s := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  let R := radL ((L - 1) / 2) j (L ^ (n + 1 - j))
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  obtain ⟨m', hc⟩ := (hK.eventually_gt_atTop (2 * (R + L ^ (n + 1)))).exists
  have hS (m : ℕ) := P.isDecimatedBondLocalStencil_bareLevelSiteAverage (m := m)
    (m' := m') hj hc
  obtain ⟨q, hq, hcont, hper⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j (hj.trans n.le_succ)
  let r := ((L : ℝ) ^ (2 * j))⁻¹
  refine ⟨{ f₀ := fun p ↦ (r : ℂ) • q p, g₁ := _, g₁' := _, g₁₀ := _, g₂ := _ }, {
    isComplexification_left := fun m ↦ isComplexification_siteTranslationRep
      (P.towerTranslationHom n m 0) _
    isComplexification_right := fun m ↦ isComplexification_siteTranslationRep
      (P.towerTranslationHom n m j) _
    isComplexification_field := fun _ ↦ RealForm.isComplexification_translation _ _ _
    isCovariantNear := .of_forall fun m _ ↦
      (hS m).isCovariantNear (.id _) (P.towerTranslationHom n m 0) 0
    contDiffAt := .of_forall fun m _ ↦ (P.analyticAt_bareLevelSiteAverage n m j hj).contDiffAt
    symbol_zero := ?_
    hasBlochVertexSymbols := hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
      (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1))
      (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m 0)
      hK (fun _ ↦ one_mul _) (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
      (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
      (fun _ ↦ AddAction.FundamentalChart.isAffineIntOver_refl _)
      (fun m ↦ (P.towerChart_isAffineIntChart n m 0 _).prodSnd_isAffineIntOver _)
      ?_ ?_ ?_ (.of_forall fun m _ ↦ hS m) _ _ _ }⟩
  · simp only [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap]
    have ht := (hq.smul (r : ℂ)).isTorusSymbolAlong_of_continuousOn
      (fun ℓ hℓ p ↦ congrArg ((r : ℂ) • ·) (hper ℓ hℓ p)) {0}
      (hcont.const_smul (r : ℂ)).continuousOn
    refine ht.congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    rw [levelSiteAverageAt_one, map_smul, ← Complex.coe_smul]
  · exact .of_forall fun _ z ↦ by simp
  · exact .of_forall fun _ z ↦ P.towerTranslationHom_intCast (Nat.zero_le _) z
  · exact contDiffAt_referenceStencilCoeff _ _
      (P.analyticAt_bareLevelSiteAverage n m' j hj).contDiffAt

/-- The vertex symbols of the weighted transpose of the site average
(Core `def:landau-operators`(ii), Supplement `S-eq:vertex-symbols`). -/
theorem exists_isBlochVertexFamilyAlong_bareLevelSiteAverageStar (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) j)
        (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelSiteAverageStarAt n m j hj)) s := by
  obtain ⟨_, h⟩ := P.exists_isBlochVertexFamilyAlong_bareLevelSiteAverage n j hj
  have ht := h.adjoint.const_smul (((L : ℝ) ^ j) ^ 4)
  unfold bareMapFamily
  simp only [levelSiteAverageStarAt_eq, map_smul,
    LinearMap.adjoint_toContinuousLinearMap]
  exact ⟨_, ht⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting

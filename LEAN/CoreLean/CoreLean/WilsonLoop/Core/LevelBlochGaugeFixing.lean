module

public import CoreLean.WilsonLoop.Core.LevelFaddeevPopov
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockFinrank

/-!
# The gauge fixing of a level on a Bloch block

Supplement `S-prop:current-terms`(b) fixes the residual gauge directions of the level `j` on the
kernel of the coarse gauge average `P̃_j` by the gauge-fixing map `A` of the unit lattice
(Core `eq:unit-gauge-fixing`, `levelGaugeFixingMap`), whose square `|A B'|²` is the gauge-fixing
form `𝐆^{(2)}(B')`.  On a Bloch block `O` of the translations `T_p` this gives a gauge fixing in the
sense of `IsGaugeFixedParametrisation`, with values in the residual gauge parameters
`ker P̃_{j,O}`:

* `A` commutes with `T_p` (`isKerIntertwining_levelGaugeFixingMap`), so its block
  `A_O` (`levelBlochGaugeFixingMap`) is its restriction, with values in the block of the pairs
  `(y, x)` of a centre and a point of its block;
* `A D̄_j` is injective on `ker P̃_j` at a configuration regular on the blocks
  (`levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff`,
  `unitGaugeFixingMap_covariantDerivative_eq_zero_iff`);
* the block of the pairs has the dimension of `ker P̃_{j,O}`: there are `|T^{(j)}| - |T^{(j+1)}|`
  pairs, `|B| - 1` for each of the `|T^{(j+1)}|` centres, and `P̃_{j,O}` maps the block of the
  `|T^{(j)}|` sites to that of the `|T^{(j+1)}|` sites
  (`finrank_blochBlock_levelPairRep_le_finrank_ker`, `finrank_blochBlock_translationL2_mul_card`).

So `A_O` followed by an isometry of the block of the pairs onto `ker P̃_{j,O}` is a gauge fixing
with `|A_O x| = |A x|`, which makes `A_O D̄_{j,O}` bijective on `ker P̃_{j,O}`
(`exists_levelBlochGaugeFixing`): the `A` of `HasBlochGaugeFixedParametrisation`.

## Main definitions

* `ZeroCouplingSetting.levelPairRep`: the translations of `T^{(n+1)}` on the pairs `(y, x)` of the
  unit lattice of the level `j`, through the centres `y`.
* `ZeroCouplingSetting.levelBlochGaugeFixingMap`: the block `A_O` of the gauge-fixing map of the
  level.

## Main statements

* `ZeroCouplingSetting.levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff`: `A D̄_j ω = 0` only
  for `ω = 0` on `ker P̃_j`.
* `ZeroCouplingSetting.finrank_blochBlock_levelPairRep_le_finrank_ker`: the block of the pairs is
  no larger than `ker P̃_{j,O}`.
* `ZeroCouplingSetting.exists_levelBlochGaugeFixing`: **the gauge fixing of a level on a block**,
  with values in `ker P̃_{j,O}`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("Cosets").
* Core `eq:unit-gauge-fixing`, `def:unit-form`, `eq:block-average`.
-/

@[expose] public section

open Finset Module Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages RelativeAverage

/-! ### The dimensions of the blocks of the translations of the sites and the pairs -/

section Dimensions

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {H : Type*} [AddCommGroup H]

/-- **The translations of the sites act freely** when `φ` is injective. -/
theorem stabilizer_siteAddAction_eq_bot {n : ℕ} {φ : H →+ Site n} (hφ : Function.Injective φ)
    (x : Site n) :
    letI := siteAddAction φ
    AddAction.stabilizer H x = ⊥ := by
  let := siteAddAction φ
  refine eq_bot_iff.2 fun g hg ↦ AddSubgroup.mem_bot.2 (hφ ?_)
  have h : φ g + x = x := AddAction.mem_stabilizer_iff.1 hg
  rwa [add_eq_right, ← map_zero φ] at h

/-- **The dimension of a real Bloch block of the translations of the sites**, for translations
which act through an injective homomorphism:
`dim X_O · |H| = |O ∪ (-O)| · |Site n| · dim 𝔤`. -/
theorem finrank_blochBlock_siteTranslationRep_mul_card [Fintype H] {n : ℕ} [NeZero n]
    {φ : H →+ Site n}
    (hφ : Function.Injective φ) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((siteTranslationRep φ hG).blochBlock ψ₀ O) * Nat.card H =
      #{χ | ψ₀.blochPair χ = O} * Nat.card (Site n) * finrank ℝ (LieSpace hG) := by
  let := siteAddAction φ
  exact finrank_blochBlock_translationL2_mul_card (stabilizer_siteAddAction_eq_bot hφ) ψ₀ O

variable {m L : ℕ} {ys : Finset (Site m)} {φ : H →+ Site m} (hys : ∀ g, ∀ y ∈ ys, φ g + y ∈ ys)

/-- **The translations of the pairs act freely** when `φ` is injective. -/
theorem stabilizer_pairAddAction_eq_bot (hφ : Function.Injective φ)
    (p : ys × blockPtsNonCentre L) :
    letI := pairAddAction (L := L) φ hys
    AddAction.stabilizer H p = ⊥ := by
  let := pairAddAction (L := L) φ hys
  refine eq_bot_iff.2 fun g hg ↦ AddSubgroup.mem_bot.2 (hφ ?_)
  have h : φ g + p.1.1 = p.1.1 :=
    congrArg (fun q : ys × blockPtsNonCentre L ↦ q.1.1) (AddAction.mem_stabilizer_iff.1 hg)
  rwa [add_eq_right, ← map_zero φ] at h

/-- **The dimension of a real Bloch block of the translations of the pairs**, for translations
which act through an injective homomorphism:
`dim X_O · |H| = |O ∪ (-O)| · |ys| · |B^1 \ {0}| · dim 𝔤`. -/
theorem finrank_blochBlock_pairTranslationRep_mul_card [Fintype H] (hφ : Function.Injective φ)
    (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((pairTranslationRep (L := L) φ hys hG).blochBlock ψ₀ O) * Nat.card H =
      #{χ | ψ₀.blochPair χ = O} * (#ys * #(blockPtsNonCentre L)) *
        finrank ℝ (LieSpace hG) := by
  let := pairAddAction (L := L) φ hys
  rw [pairTranslationRep, finrank_blochBlock_translationL2_mul_card
    (stabilizer_pairAddAction_eq_bot hys hφ), Nat.card_prod, Nat.card_eq_finsetCard,
    Nat.card_eq_finsetCard]

/-- **A block has a centre**: the points of a block other than its centre are fewer than its
points. -/
theorem card_blockPtsNonCentre_lt : #(blockPtsNonCentre L) < Fintype.card (blockPts L) := by
  rw [← card_univ]
  refine card_lt_card (filter_ssubset.2 ⟨fun _ ↦ ⟨L / 2, by omega⟩, mem_univ _, ?_⟩)
  simp only [ne_eq, not_not]
  funext σ
  simp [BlockPaths.offP]

end Dimensions

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}

/-! ### The gauge fixing detects the residual gauge directions -/

variable {P} in
/-- **The gauge fixing of a level detects the residual gauge directions** (Supplement
`S-prop:current-terms`(b): `A D_0` is bijective, in the place of "the axial slice has the
Faddeev–Popov determinant one"): at a configuration whose configuration
`V^{(j)}` of the level is regular on the blocks, `A D̄_j ω = 0` for `ω ∈ ker P̃_j` only for
`ω = 0` (`levelGaugeFixingMap_chainLevelGaugeAction`, `mem_ker_chainLevelGaugeAverage_iff`,
`unitGaugeFixingMap_covariantDerivative_eq_zero_iff`). -/
theorem levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size}
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    {ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))}
    (hω : ω ∈ LinearMap.ker (P.chainLevelGaugeAverage n m U j)) :
    P.levelGaugeFixingMap hj U (P.chainLevelGaugeAction n m U j ω) = 0 ↔ ω = 0 := by
  rw [levelGaugeFixingMap_chainLevelGaugeAction, unitGaugeFixingMap_covariantDerivative_eq_zero_iff
    (P.chainScales n m).odd_L hV (pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne'))
    ((P.mem_ker_chainLevelGaugeAverage_iff hj hV.hasBlockTransportsIn ω).1 hω),
    LinearIsometryEquiv.map_eq_zero_iff]

/-! ### The block of the gauge fixing -/

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The translations of `T^{(n+1)}` on the pairs of the unit lattice of the level `j`**
(`pairTranslationRep`): `a` moves the pair `(y, x)` of a site `y` of `T^{(j+1)}` and a point
`x ≠ y` of its block to `(φ_j (θ a) + y, x)`, `φ_j` the translations `levelTranslationHom` of
`T^{(n+1)}` on `T^{(j+1)}`. -/
abbrev levelPairRep (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    Representation ℝ (Multiplicative H) (LieSpace.L2 G.lieInput_of_compactSpace
      (↥(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre (P.chainScales n m).L))) :=
  pairTranslationRep ((P.levelTranslationHom n m j).comp θ) (fun _ _ _ ↦ mem_univ _)
    G.lieInput_of_compactSpace

/-- **The block `A_O` of the gauge-fixing map of the level `j`** at `U` on the Bloch block `O`:
the compression of `levelGaugeFixingMap` from the block of the bonds of `T^{(j)}` to that of the
pairs (`levelPairRep`); its restriction where `U` is invariant under `T_p`
(`isKerIntertwining_levelGaugeFixingMap`). -/
abbrev levelBlochGaugeFixingMap (hj : j ≤ n) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (P.levelPairRep n m θ j).blochBlock ψ₀ O :=
  blochBlockMap (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
    G.lieInput_of_compactSpace) (P.levelPairRep n m θ j) ψ₀ (P.levelGaugeFixingMap hj U) O

variable {P} in
/-- **The block of the gauge-fixing map is its restriction** at a configuration invariant under
`T_p` (`isKerIntertwining_levelGaugeFixingMap`). -/
theorem coe_levelBlochGaugeFixingMap_apply (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (x : (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace).blochBlock ψ₀ O) :
    (P.levelBlochGaugeFixingMap hj θ ψ₀ U O x : LieSpace.L2 G.lieInput_of_compactSpace
      (↥(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre (P.chainScales n m).L))) = P.levelGaugeFixingMap hj U x :=
  (P.isKerIntertwining_levelGaugeFixingMap hU hj).coe_blochBlockMap_apply x

/-- **The block of the pairs is no larger than the residual gauge parameters of the block**
(Supplement `S-prop:current-terms`(b)): for translations which act freely, the block of the pairs
`(y, x)` has at most the dimension of `ker P̃_{j,O}`.  There are `|T^{(j+1)}| (|B| - 1)` pairs and
`|T^{(j)}| = |T^{(j+1)}| |B|` sites (`blockEquiv`), the dimensions of the blocks are proportional
to them (`finrank_blochBlock_pairTranslationRep_mul_card`,
`finrank_blochBlock_siteTranslationRep_mul_card`), and `P̃_{j,O}` maps the block of `T^{(j)}` to
that of `T^{(j+1)}`. -/
theorem finrank_blochBlock_levelPairRep_le_finrank_ker (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} (hθ : Function.Injective θ)
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((P.levelPairRep n m θ j).blochBlock ψ₀ O) ≤
      finrank ℝ (LinearMap.ker (P.levelBlochGaugeAverage n m
        (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)) := by
  have h₀ := finrank_blochBlock_pairTranslationRep_mul_card G.lieInput_of_compactSpace
    (L := (P.chainScales n m).L) (φ := (P.levelTranslationHom n m j).comp θ)
    (fun _ _ _ ↦ mem_univ _) ((P.levelTranslationHom_injective hj).comp hθ) ψ₀ O
  have h₁ := finrank_blochBlock_siteTranslationRep_mul_card G.lieInput_of_compactSpace
    (φ := (P.towerTranslationHom n m j).comp θ)
    ((P.towerTranslationHom_injective (hj.trans n.le_succ)).comp hθ) ψ₀ O
  have h₂ := finrank_blochBlock_siteTranslationRep_mul_card G.lieInput_of_compactSpace
    (φ := (P.towerTranslationHom n m (j + 1)).comp θ)
    ((P.towerTranslationHom_injective (Nat.succ_le_succ hj)).comp hθ) ψ₀ O
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (P.levelBlochGaugeAverage n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)
  have hr := Submodule.finrank_le (LinearMap.range
    (P.levelBlochGaugeAverage n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O))
  have c₁ : Nat.card (Site (P.levelSize n m j)) =
      Nat.card (Site ((P.chainScales n m).cellNum (j + 1))) *
        Fintype.card (blockPts (P.chainScales n m).L) := by
    rw [congrArg (fun k ↦ Nat.card (Site k)) (P.levelSize_eq_L_mul_cellNum n m j hj),
      ← Nat.card_congr (blockEquiv (P.chainScales n m).odd_L), Nat.card_prod,
      Nat.card_eq_fintype_card (α := blockPts _)]
  have c₂ : Nat.card (Site (P.levelSize n m (j + 1))) =
      Nat.card (Site ((P.chainScales n m).cellNum (j + 1))) :=
    congrArg (fun k ↦ Nat.card (Site k))
      (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm
  have c₃ : #(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) =
      Nat.card (Site ((P.chainScales n m).cellNum (j + 1))) := by
    rw [card_univ, Nat.card_eq_fintype_card]
  have c₄ := card_blockPtsNonCentre_lt (L := (P.chainScales n m).L)
  have h₀' : finrank ℝ ((P.levelPairRep n m θ j).blochBlock ψ₀ O) * Nat.card H = _ := h₀
  rw [c₃] at h₀'
  rw [c₁] at h₁
  rw [c₂] at h₂
  have key := Nat.le_of_mul_le_mul_right
    (a := finrank ℝ ((P.levelPairRep n m θ j).blochBlock ψ₀ O) +
      finrank ℝ ((siteTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O))
    (b := finrank ℝ ((siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O)) (c := Nat.card H) (by
    rw [add_mul, h₀', h₂, h₁]
    have := Nat.mul_le_mul_left (#{χ | ψ₀.blochPair χ = O} *
      Nat.card (Site ((P.chainScales n m).cellNum (j + 1))) *
      finrank ℝ (LieSpace G.lieInput_of_compactSpace)) (Nat.succ_le_of_lt c₄)
    linarith) Nat.card_pos
  omega

variable {P} in
/-- **The gauge fixing of a level on a Bloch block** (Supplement `S-prop:current-terms`(b): the
gauge fixing `A` of the residual gauge directions, with `𝐆^{(2)}(B') = |A B'|²`): at a
configuration invariant under `T_p = ker ψ₀`, for translations which act freely, whose
configuration `V^{(j)}` of the level is regular on the blocks, there is a linear map `A_O` from the
block of the bonds of `T^{(j)}` to the residual gauge parameters `ker P̃_{j,O}` of the block with
`|A_O x| = |A x|`, `A` the gauge-fixing map of the level (`levelGaugeFixingMap`), and with
`A_O D̄_{j,O}` bijective on `ker P̃_{j,O}`.  It is the block of `A`
(`levelBlochGaugeFixingMap`) followed by an isometry of the block of the pairs onto
`ker P̃_{j,O}`: `A D̄_j` is injective on `ker P̃_j`
(`levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff`), so the block of the pairs is no smaller
than `ker P̃_{j,O}`, and it is no larger (`finrank_blochBlock_levelPairRep_le_finrank_ker`). -/
theorem exists_levelBlochGaugeFixing (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} (hθ : Function.Injective θ)
    {ψ₀ : AddChar H ℂ} {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ∃ A : (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
        LinearMap.ker (P.levelBlochGaugeAverage n m
          (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O),
      (∀ x, ‖A x‖ = ‖P.levelGaugeFixingMap hj U x‖) ∧
      Function.Bijective (A ∘ₗ residualGauge
        (P.levelBlochGaugeAction n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)
        (P.levelBlochGaugeAverage n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O))
      := by
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU (hj.trans n.le_succ)
  have hP := isKerIntertwining_chainLevelGaugeAverage hU hj
  let F := P.levelBlochGaugeFixingMap hj θ ψ₀ U O
  have hF := coe_levelBlochGaugeFixingMap_apply hj hU (O := O)
  have hinj : Function.Injective (F ∘ₗ residualGauge
      (P.levelBlochGaugeAction n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)
      (P.levelBlochGaugeAverage n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)) := by
    refine (injective_iff_map_eq_zero _).2 fun ω hω ↦ ?_
    have hω' : ((ω : (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
          G.lieInput_of_compactSpace).blochBlock ψ₀ O) :
          LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) ∈
        LinearMap.ker (P.chainLevelGaugeAverage n m U j) := by
      rw [LinearMap.mem_ker, ← hP.coe_blochBlockMap_apply, LinearMap.mem_ker.1 ω.2,
        Submodule.coe_zero]
    have h0 := congrArg Subtype.val hω
    simp only [LinearMap.comp_apply, residualGauge_apply, Submodule.coe_zero] at h0
    rw [hF, hD.coe_blochBlockMap_apply,
      levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff hj hV hω'] at h0
    exact Subtype.ext (Subtype.ext h0)
  have heq := le_antisymm (P.finrank_blochBlock_levelPairRep_le_finrank_ker hj hθ ψ₀ U O)
    (LinearMap.finrank_le_finrank_of_injective hinj)
  let e := (stdOrthonormalBasis ℝ ((P.levelPairRep n m θ j).blochBlock ψ₀ O)).equiv
    (stdOrthonormalBasis ℝ (LinearMap.ker (P.levelBlochGaugeAverage n m
      (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O))) (finCongr heq)
  have he : Function.Injective ((e.toLinearMap ∘ₗ F) ∘ₗ residualGauge
      (P.levelBlochGaugeAction n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)
      (P.levelBlochGaugeAverage n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j O)) :=
    e.injective.comp hinj
  refine ⟨e.toLinearMap ∘ₗ F, fun x ↦ ?_, he, LinearMap.injective_iff_surjective.1 he⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    e.norm_map, ← hF]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop

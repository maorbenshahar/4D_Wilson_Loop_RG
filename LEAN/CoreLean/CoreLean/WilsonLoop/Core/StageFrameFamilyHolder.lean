module

public import CoreLean.WilsonLoop.Core.StageFrameCellsSum

/-!
# The Hölder modulus of the component field

## Main statements

* `LocalisedSetting.IsFormBoundAt.holder_le_of_sc_le` lowers the unit
  of the modulus to a unit no larger than the refined spacing.
* `holder_stageFrameProduct` bounds the modulus of the ordered product
  by twice the field bound at the observation site.

## Implementation notes

The flow estimate for increments with exponent `(1 + βd) / 2` already
covers the label stencil. In particular the data norm keeps its full
rate. The comparison of the units spends the same eighth of the rate
on the fine distances as the field estimate.

## References

Core `lem:stage-frame` (ii), `eq:flow`, `prop:third-configuration` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LocalisedSetting SupportField LatticeKappa LatticePaths

section Unit

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 𝔗 : LocalisedSetting he R he' R'} {β βd r : ℝ}
  {U : GField G S.size} {A : Form1 N S.size} {x : Site S.size}

/-- In a unit no larger than the spacing, the second estimate of
`eq:flow` gives the modulus with a gain of at least the ratio of the units.
The target field domain need not be contained in the source field domain. -/
theorem LocalisedSetting.IsFormBoundAt.holder_le_of_sc_le
    (h : 𝔖.IsFormBoundAt βd ((restrict 𝔖.X U).extend 1).toConfig A x x r)
    (hx : x ∈ 𝔖.Y) (hsc : 𝔗.D.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x)
    (hβ : 0 ≤ β) (hβ' : β ≤ (1 + βd) / 2) :
    𝔗.unitHolder β U.toConfig A x ≤ 𝔗.D.spacingAt x / 𝔖.D.spacingAt x * r := by
  have ha := 𝔖.D.spacingAt_pos x
  have hb := 𝔖.D'.spacingAt_pos x
  have hc := 𝔗.D.spacingAt_pos x
  have hr := (unitNorm_nonneg ha.le).trans h.1
  refine (unitHolder_le_iff (by positivity)).2 fun z _ γ _ hd hγ ↦ ?_
  have hd' := hd.trans (Nat.pow_le_pow_right S.L_pos hsc)
  have hd'' := hd'.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x))
  have hi := h.2 z (𝔖.mem_X_of_d1_le hx hd'') γ hγ hd'
  rw [gradIncrement_congr (eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1)
    (𝔖.unitCube_subset x hx) hγ hd''] at hi
  have hscale : 𝔗.D.spacingAt x ^ 2 ≤
      𝔗.D.spacingAt x / 𝔖.D.spacingAt x * (𝔖.D.spacingAt x * 𝔖.D'.spacingAt x) := by
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne', sq]
    exact mul_le_mul_of_nonneg_left (S.spacing_monotone hsc) hc.le
  rw [mul_assoc (𝔗.D.spacingAt x / 𝔖.D.spacingAt x)]
  refine (mul_le_mul_of_nonneg_right hscale gradIncrement_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
    (Scales.div_L_pow_rpow_le hsc hβ hβ' hd) hr)) (by positivity)

end Unit

namespace Label.AreSmallOld

open SmallFieldBlocks IsSmallOld StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {x : Site C.size}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size}
  {Q Qℝ : Set V} {c : ℕ → V → Config N C.size} {W₂ : V → Config N C.size}
  {T : ℕ → StageFrameData G C.toScales V} {q : V}
  {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {B η ϑ D K ω ξ : ℝ} {δ' : ℕ → ℝ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "layer" => ℓ.toDomainSeq.toDomSeq.sc x
local notation "distances" => stageFineDistance h𝒳 hX hL 𝔫 x
local notation "a₀" => DomainSeq.spacingAt (chainOldSeq h𝒳 hL) x
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {E : ℕ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {Y₁ : Finset (C.pi n ℓ.ord_le).Idx}

local notation "third" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)
local notation "err" => η + 2 * Cfl * ξ
local notation "pₘ" => fun i ↦ 2 * (2 * Cfl * LocalisedSetting.dataNorm
  (Rₘ i) (FlowNumbers.rate ν) (E i) x + err)
local notation "stages" => List.range (P.depth + 1)
local notation "rows" => StageRowEstimates h𝒳 hL 𝔫 hX ν Cl Cfl U
  (fun i ↦ withComparisonRows (T i) (E i)) q x B η ϑ (δ' n) D δ' distances
local notation "ready" => fun i (D : StageFrameData G C.toScales V) ↦
  D.Ready (Rₘ i)
  𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (c i)

/-- The term of the product in the unit of the label, with the same
strip and comparison costs as for the field alone. -/
private theorem link_in_label_unit (hp : q ∈ Q) {m : ℕ} (hi : m ≤ P.depth)
    (h : ready m (T m)) (hx : x ∈ (Rₘ m).Y)
    (hsc : layer ≤ (Rₘ m).D'.toDomSeq.sc x) (hβ : 0 ≤ ν.βd) (hβ' : ν.βd ≤ 1)
    (hs : rows) (he : (Rₘ m).dataNorm ν.rate ((T m).exponent q) x ≤
      (Rₘ m).dataNorm ν.rate (E m) x + ξ) :
    unitNorm U.toConfig ((T m).field q) (ℓ.toDomainSeq.spacingAt x) x +
      (third).unitHolder ν.βd U.toConfig ((T m).field q) x ≤
        h𝒳.stageInLabelUnit hL hX x pₘ m := by
  obtain ⟨u, v, hu, hv, huv, hi', ho⟩ := hs.strips m hi
  obtain ⟨_, _, _, hM, hτ, ht, -⟩ := h.link
  obtain ⟨hl, hf⟩ := hM.eval hτ ht ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument q hp)
  have h₁ := hl.weightedUnitNorm_le x hx
  have h₂ := hl.dataNorm_le x hx
  dsimp only [stageLinkArgument] at h₁
  simp only [← unitNormOn_plusSites, unitNormOn_zero, zero_add] at h₁
  simp only [unitNormOn_plusSites] at h₁
  have hcost := add_le_add ((weightedUnitNorm_le_iff hu).2 hi')
    (mul_le_mul_of_nonneg_left ((unitNormOn_le_iff hv).2 ho) h.link_nonneg)
  have hb := (hf.isFormBoundAt x hx).mono
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) h.flow_nonneg)
  have hb' : (Rₘ m).IsFormBoundAt ν.βd ((restrict (Rₘ m).X U).extend 1).toConfig
      ((T m).field q) x x (2 * Cfl * (Rₘ m).dataNorm ν.rate (E m) x + err) := by
    refine hb.mono ?_
    dsimp only [stageLinkArgument, withComparisonRows] at hcost ⊢
    linarith only [huv, mul_le_mul_of_nonneg_left hcost h.flow_nonneg,
      mul_le_mul_of_nonneg_left he h.flow_nonneg]
  have ha := ℓ.toDomainSeq.spacingAt_pos x
  have hb₀ := (Rₘ m).D.spacingAt_pos x
  have hle : ℓ.toDomainSeq.spacingAt x ≤ (Rₘ m).D.spacingAt x :=
    C.spacing_monotone (hsc.trans ((Rₘ m).sc_le x))
  have hn := hb'.1
  rw [(Rₘ m).unitNorm_congr_of_mem_plusSites
    (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ ((Rₘ m).Y_subset_plusSites hx)] at hn
  refine (add_le_add ((unitNorm_le_div_mul ha.le hb₀ hle).trans
    (mul_le_mul_of_nonneg_left hn (div_nonneg ha.le hb₀.le)))
    (hb'.holder_le_of_sc_le (𝔗 := third) hx hsc hβ (by linarith))).trans ?_
  change _ ≤ ℓ.toDomainSeq.spacingAt x / (Rₘ m).D.spacingAt x * (pₘ m)
  exact le_of_eq ((two_mul _).symm.trans (mul_left_comm 2
    (ℓ.toDomainSeq.spacingAt x / (Rₘ m).D.spacingAt x) _))

/-- The modulus needed in `prop:third-configuration` (i) for the
component `X`. The region includes the sites whose stencil, but not the
site itself, meets the cutoff. Use the same uncorrected rows `E` and
the same additive comparison error `ξ` as for the field. The link norm
has its full rate, even when the label and refined layers differ. -/
theorem holder_stageFrameProduct (hp : q ∈ Q) (hsub : X ⊆ Y₁)
    (hY : ∀ m ≤ P.depth, Y X m = (T m).field q)
    (h : ∀ m ≤ P.depth, ready m (T m))
    (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hβ : 0 ≤ ν.βd) (hβ' : ν.βd ≤ 1)
    (hs : rows) (he : ∀ m ≤ P.depth, (Rₘ m).dataNorm ν.rate ((T m).exponent q) x ≤
      (Rₘ m).dataNorm ν.rate (E m) x + ξ)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hB : 0 ≤ B) (hη : 0 ≤ err) (ht : 0 ≤ ϑ)
    (hn : ∀ j ≤ n, 0 ≤ δ' j) (hmono : ∀ i ≤ n, ∀ j ≤ i, δ' j ≤ δ' i)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hω : 2 * (P.depth + 1) * err ≤ ω)
    (hc : stageFieldSum C ord n K ν.rate ϑ (δ' n) δ' layer a₀ D distances ω ≤ 1 / 20000) :
    (third).unitHolder ν.βd U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) x ≤
      2 * stageFieldBound C n (K * stageLayerFactor C.L ν.rate) ν.rate ϑ (δ' n) δ' layer
        a₀ D (fun j ↦ 7 / 8 * distances j) ω := by
  have hf := (h P.depth le_rfl).flow_nonneg
  have H : h𝒳.IsStageFieldSource hL 𝔫 hX x (2 * (2 * Cfl)) B (2 * err) ν.rate ϑ
      (δ' n) δ' D distances E pₘ := by
    refine ⟨fun m _ ↦ ?_, hs.ordinary, hs.box⟩
    exact le_of_eq (by ring)
  have hK₂ : 2 * (2 * (2 * Cfl)) * (B * stageScaleLoss C.L ν.rate) ≤ 2 * K := by
    linarith only [hK]
  have hω₂ : 2 * (P.depth + 1) * (2 * err) ≤ 2 * ω := by linarith only [hω]
  obtain ⟨htot, htot'⟩ := H.sum_le_from_layer hm hx hfar hδ hlog (by positivity) hB
    (by positivity) ht hn hmono hK₂ hω₂
  have hsum : ((stages).map (h𝒳.stageInLabelUnit hL hX x pₘ)).sum ≤ 1 / 20000 := by
    unfold stageFieldSum at htot hc
    linarith only [htot, hc]
  have hx' (m) : x ∈ (Rₘ m).Y := mem_stageFrameSupport_of_far (hL := hL) hm hx hfar m
  have hx₁ : x ∈ (third).Y := mem_sdiff.2
    ⟨CubeGrid.unionSites_mono hsub (stageFrameDomain_subset (mem_sdiff.1 (hx' 0)).1),
      (mem_sdiff.1 (hx' 0)).2⟩
  refine (le_add_of_nonneg_left (unitNorm_nonneg ((third).D.spacingAt_pos x).le)).trans
    ((LocalisedSetting.unitNorm_add_unitHolder_factorField_le (Y := Y X) U.isGField_toConfig
      hx₁ hβ hβ' ?_ hsum).trans (htot'.trans ?_))
  · intro i hi
    have hi' := Nat.le_of_lt_succ (List.mem_range.1 hi)
    rw [hY i hi']
    exact link_in_label_unit hp hi' (h i hi') (hx' i)
      (stageObservation_layer_le hm hx hfar i) hβ hβ' hs (he i hi')
  unfold stageFieldBound
  exact le_of_eq (by ring)

end Label.AreSmallOld
end CoreLean.WilsonLoop

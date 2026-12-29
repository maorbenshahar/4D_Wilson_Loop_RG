module

public import CoreLean.WilsonLoop.Core.StageFrameCellsStraight
public import CoreLean.WilsonLoop.Core.StageFrameLinksSum

/-!
# Summing the corrected exponents in the stage frame

## Main statements

* `holeStar_of_stageCells` gives the returning bonds for the downward step.
* `IsStageFrameRun.isStageFieldSource_of_dataNorm_le` separates the
  exponents of the link from the rows used in the distance estimate.
* `IsStageFrameRun.field_from_cutoff_cells` sums the actual fields.
  The logarithm on the transition rows enters the first term of `ω_X`.

## References

Core `lem:stage-frame` (ii), (b)–(d), `prop:third-configuration` (4).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks SmallFieldBlocks LocalisedSetting IsSmallOld SupportField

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
  {δ₂ u v B η ϑ D K : ℝ} {δ' : ℕ → ℝ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "layer" => ℓ.toDomainSeq.toDomSeq.sc x
local notation "distances" => stageFineDistance h𝒳 hX hL 𝔫 x
local notation "a₀" => DomainSeq.spacingAt (chainOldSeq h𝒳 hL) x
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Keep the strip fields and use the comparison rows in the
distance estimates of `lem:stage-frame` (ii). -/
def withComparisonRows {S : Scales} (T : StageFrameData G S V) (E : LayerValues Mat S) :
    StageFrameData G S V :=
  { T with exponent := fun _ ↦ E }

/-- Measure the field of the run with its own exponents. Only the
distance test uses `E`. The uniform discrepancy costs `2 Cfl ξ` per stage. -/
theorem IsStageFrameRun.isStageFieldSource_of_dataNorm_le
    (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ T)
    {E : ℕ → LayerValues Mat C.toScales} {ξ : ℝ}
    (hp : q ∈ Q) (hm : P.depth + 2 ≤ C.R n) (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hs : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U
      (fun m ↦ withComparisonRows (T m) (E m)) q x B η ϑ (δ' n) D δ' distances)
    (he : ∀ m ≤ P.depth, (Rₘ m).dataNorm ν.rate ((T m).exponent q) x ≤
      (Rₘ m).dataNorm ν.rate (E m) x + ξ) :
    h𝒳.IsStageFieldSource hL 𝔫 hX x (2 * Cfl) B (η + 2 * Cfl * ξ) ν.rate ϑ (δ' n)
      δ' D distances E (fun m ↦ unitNorm U.toConfig ((T m).field q) ((Rₘ m).D.spacingAt x) x) := by
  refine ⟨?_, hs.ordinary, hs.box⟩
  intro m hle
  have hy : x ∈ (Rₘ m).Y := mem_stageFrameSupport_of_far (hL := hL) hm hx hfar m
  obtain ⟨u, v, hu, hv, huv, hi, ho⟩ := hs.strips m hle
  have h := H.state m hle
  unfold StageFrameData.State at h
  rw [← (Rₘ m).unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1)
    _ _ ((Rₘ m).Y_subset_plusSites hy)]
  refine (h.field q hp x hy).trans ?_
  have ht := add_le_add ((weightedUnitNorm_le_iff hu).2 hi)
    (mul_le_mul_of_nonneg_left ((unitNormOn_le_iff hv).2 ho) hl)
  rw [mul_add]
  refine (add_le_add ((mul_le_mul_of_nonneg_left ht (by positivity)).trans huv)
    (mul_le_mul_of_nonneg_left (he m hle) (by positivity))).trans (le_of_eq ?_)
  ring


variable {ρ C₃₁ rh H₀ H₁ : ℝ} {W W' : ComplexData N C.toScales}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {A : StageForms N C n P.toOperationParams}

local notation "δρ" => fun j ↦ P.δ' j + ρ
local notation "holeCost" => C₃₁ * (rh + P.δ' n)
local notation "ω₀" => stageFrameOmega C P n K δ₂ (FlowNumbers.rate ν) u v holeCost
local notation "nextGauge" => fun m ↦ StageFrameData.gauge (T (m + 1)) (Rₘ (m + 1)) q
local notation "src" => fun m proof ↦
  Label.stageFrameExponent ℓ (ROperationParams.toOperationParams P) X
    𝔫.cubeTest.r (ord + m) proof (pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A (m + 1))
    (A m proof) (nextGauge m)
local notation "cost" => H₁ * (u * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)))
local notation "strips" => 2 * Cfl * (1 + Cl) * H₀ *
  stageStripError C P n δ₂ (FlowNumbers.rate ν) u v holeCost

open StageFrameData

omit [NeZero N] [CompactSpace G.carrier] in
/-- The unrefined sequence has **no** internal row of order zero here.
In particular a common transition row cannot use a bond returning
from the hole to the support. -/
theorem stageFrame_not_layer_zero {m : ℕ} {b : Fin 4 × Site (C.cellNum 0)}
    (hy : b ∈ C.bondsWithin 0 (Nat.zero_le _) (Rₘ m).Y) :
    b ∉ (Rₘ m).D.layerBonds 0 (Nat.zero_le _) := by
  obtain ⟨hx, hw⟩ := mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1
  have hx' := stageFrameDomain_subset hx
  have hΩ := (h𝒳 X hX).mem_Ω_oldOrder_of_notMem_oldNbhd hx'
    (fun h ↦ hw ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide) hx').2
      (oldNbhd_mono (by decide) h)))
  exact fun hb ↦ ((Rₘ m).D.mem_layerBonds.1 hb).2.1
    ((Rₘ m).D.Ω_anti (h𝒳 X hX).isActive.one_le_oldOrder ((h𝒳 X hX).Ω_subset_stageΩ m _ hΩ))

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- The returning bonds of every parent, including step `N`, satisfy
the zero-exponent condition of `Follows.star`. -/
theorem holeStar_of_stageCells {m : ℕ} (hm : m < P.depth)
    (hx : x ∈ (Rₘ m).plusSites) (ho : x ∉ (Rₘ (m + 1)).Y)
    (hc : (Rₘ (m + 1)).D'.HasCollar (Rₘ (m + 1)).Y)
    (hcell : m + 1 < P.depth → ∃ hm' : ord + (m + 1) < n, ∃ θ f z,
      h𝒳.StageCutoffCells hX hL 𝔫 (m + 1) Z W A ((T (m + 1)).base q) θ f z
        (nextGauge (m + 1)) ((T (m + 1)).transform q) ((T (m + 1)).exponent q) η hm')
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).outer q) ((T P.depth).transform q) ((T P.depth).exponent q)) :
    HoleStar (Rₘ (m + 1)) n (Yₘ (m + 1)) (T (m + 1)) q x := by
  refine holeStar_of_zero hm hx ?_
  intro μ y hd hy
  have hz : y ∉ (Rₘ (m + 1)).D'.Ω 1 := fun h ↦ ho (hc _ _ h (by omega))
  have hz' : y + unit _ μ ∉ (Rₘ (m + 1)).D'.Ω 1 := by
    intro h
    refine ho (hc _ _ h ?_)
    rw [dinf_comm]
    exact (dinf_triangle _ y _).trans ((add_le_add (dinf_add_unit y μ)
      ((dinf_comm y x).trans_le hd)).trans (by omega))
  have hb := DomainSeq.mem_layerBonds_zero_cast_iff (μ := μ) |>.2 ⟨hz, hz'⟩
  have hby : (μ, y.cast C.cellNum_zero.symm) ∈ C.bondsWithin 0 (Nat.zero_le _)
      (Rₘ (m + 1)).Y :=
    Scales.mem_bondsWithin.2 ⟨(C.centre_cells_zero_cast y).symm ▸ (mem_bondsIn.1 hy).1,
      (C.centre_cells_zero_cast_add_unit y μ).symm ▸ (mem_bondsIn.1 hy).2⟩
  have hn := stageFrame_not_layer_zero hby
  rcases Nat.lt_or_eq_of_le hm with h | h
  · obtain ⟨h', θ, f, z, hh⟩ := hcell h
    rcases hh.row hb hby with he | ht
    · refine he.trans ?_
      by_contra hne
      obtain ⟨_, heq, _⟩ := stageFrameExponent_support hne
      omega
    exact (hn ht.1).elim
  change m + 1 = P.depth at h
  rw [h] at hb hby hn ⊢
  exact (hlast.box _ _ _ hb hby).1 fun hh ↦ hn (((h𝒳 X hX).mem_boxBonds hL).1 hh).1

/-- Part (ii) of `lem:stage-frame` with the logarithm of the transition
quotient. The spatial sum sees only the original fine exponents.
The transition bound is uniform on the cells, so no distance from
these rows to the observation point is needed. -/
theorem IsStageFrameRun.field_from_cutoff_cells
    (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ T)
    (hp : q ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (T m).field q)
    (hm : P.depth + 2 ≤ C.R n) (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, D * (C.L : ℝ) ^ n ≤ dinf x z)
    (hr : ∀ m ≤ P.depth, (T m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ holeCost) (hH : 1 ≤ H₀) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hi : ∀ m < P.depth, ∀ y ∈ (Rₘ m).plusSites,
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((T m).inner q)
        ((Rₘ m).D.spacingAt y) y ≤ H₀ * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * u))
    (ho : ∀ m ≤ P.depth, ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((T m).outer q)
        ((Rₘ m).D.spacingAt y) y ≤ H₀ * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * u + v))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).transform q) C₃₁ rh)
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).outer q) ((T P.depth).transform q) ((T P.depth).exponent q))
    (hdef : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 Z W A)
    (hρ : 0 ≤ ρ) (hZ : ∀ m hm, ‖Z.coord.toForms m hm‖ ≤ P.δ' (ord + m))
    (hA : ∀ m hm, ‖A m hm - Z.coord.toForms m hm‖ ≤ ρ)
    (hcell : ∀ m < P.depth, ∀ hm' : ord + m < n, ∃ θ f z,
      h𝒳.StageCutoffCells hX hL 𝔫 m Z W A ((T m).base q) θ f z (nextGauge m)
        ((T m).transform q) ((T m).exponent q) cost hm')
    (hrp : ∀ m < P.depth, ∃ ϑf ϑ' : ℝ, ϑ' ≤ 1 / 16 ∧
      (Rₘ (m + 1)).HasStageRestriction n (Yₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf ϑ'
        ((T (m + 1)).a + (T (m + 1)).b) U ((T (m + 1)).argument q) (c (m + 1) q)
        ((T (m + 1)).transform q))
    (hflow : ∀ m < P.depth,
      2 * (|cg| * stageFlowSize Cl ((T (m + 1)).a + (T (m + 1)).b)) + (T (m + 1)).γ ≤ 1 / 16)
    (hδ₂ : 0 ≤ δ₂) (hH₁ : 0 ≤ H₁)
    (hscale : 4 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) ≤ B)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hmono : ∀ i ≤ n, ∀ j ≤ i, δρ j ≤ δρ i)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hw : 4 * Cfl * (1 + Cl) * H₀ + 2 * (2 * Cfl * H₁) ≤ K)
    (hc : stageFieldSum C ord n K ν.rate ϑ (δρ n) δρ layer a₀ D distances ω₀ ≤ 1 / 10000) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n (K * stageLayerFactor C.L ν.rate) ν.rate ϑ (δρ n) δρ
        layer a₀ D (fun j ↦ 7 / 8 * distances j) ω₀ := by
  have hl := (hr _ le_rfl).link_nonneg
  have hf := (hr _ le_rfl).flow_nonneg
  have he (j : ℕ) : 0 ≤ δρ j := add_nonneg (P.δ'_pos j).le hρ
  have hcost : 0 ≤ cost := by positivity
  have hη : 0 ≤ strips := by unfold stageStripError; positivity
  have hord (m) (h : m < P.depth) : ord + m < n := by
    have := (h𝒳 X hX).isActive.depth_lt
    unfold OperationParams.oldOrder
    omega
  let E : ℕ → LayerValues Mat C.toScales := fun m ↦
    if h : m < P.depth then src m (hord m h) else (T m).exponent q
  have hlast' : E P.depth = (T P.depth).exponent q := dite_eq_right (lt_irrefl _)
  have hs : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U
      (fun m ↦ withComparisonRows (T m) (E m)) q x B strips ϑ (δρ n) D δρ distances := by
    refine stageRowEstimates_of_rate (δ' := δρ) (le_add_of_nonneg_right hρ) hm hx hfar hbox
      hδ.le hu hv hq hH hB ht hi ho hh ?_ ?_
    · intro m hm' i hi b _ hy hn
      change E m i b.1 b.2 ≠ 0 at hn
      dsimp only [withComparisonRows] at ⊢
      have heq : E m = src m (hord m hm') := dite_eq_left hm'
      rw [heq] at hn ⊢
      obtain ⟨_, rfl, hb⟩ := stageFrameExponent_support (b := b) hn
      have hx₀ := (Scales.mem_bondsWithin.1 hy).1
      obtain ⟨_, _, ht', hr'⟩ := hrp m hm'
      have hk := stageStar_gauge (hord m hm') (hr (m + 1) hm') hp hr' ht' (hflow m hm')
        (subset_siteNbhd _ _ (mem_sdiff.1 hx₀).1) (stageFrameSupport_mono (Nat.le_succ m) hx₀)
      exact ⟨⟨hord m hm', rfl, hb⟩, ((hdef.step m (hord m hm')).norm_stageFrameExponent_le
        𝔫.cubeTest.hr (hZ m _) (hA m _) hi (fun _ ↦ hk)).trans
          (mul_le_mul_of_nonneg_right hscale (he _))⟩
    · dsimp only [withComparisonRows]
      rw [hlast']
      exact hlast
  have hsource := H.isStageFieldSource_of_dataNorm_le (E := E) (δ' := δρ) (ξ := cost)
    hp hm hl hf hx hfar hs (by
      intro m hle
      rcases hle.lt_or_eq with hm' | rfl
      · obtain ⟨θ, f, z, hh⟩ := hcell m hm' (hord m hm')
        rw [show E m = src m (hord m hm') from dite_eq_left hm']
        exact hh.dataNorm_le hcost hδ.le x
      rw [hlast']
      exact le_add_of_nonneg_right hcost)
  refine hsource.product_le_from_layer U.isGField_toConfig ?_ hm hx hfar hδ hlog (by positivity)
    (by linarith only [hB]) (by positivity) ht (fun j _ ↦ he j) hmono hK ?_ hc
  · intro m hle
    rw [hY m hle]
    exact le_rfl
  · have hs' := stageStripError_le_stageFrameOmega (C := C) (P := P) (n := n) (δ₂ := δ₂)
      (δ := ν.rate) hu hv hq (show 4 * Cfl * (1 + Cl) * H₀ ≤ 4 * Cfl * (1 + Cl) * H₀ from le_rfl)
    have hc' := stageTransition_le_stageFrameOmega (C := C) (P := P) (n := n) (δ := ν.rate)
      hδ₂ hu hv hq (mul_nonneg (by positivity : 0 ≤ 2 * Cfl) hH₁)
      (show 2 * (2 * Cfl * H₁) ≤ K - 4 * Cfl * (1 + Cl) * H₀ by linarith only [hw])
    unfold stageFrameOmega at hs' hc' ⊢
    linarith only [hs', hc']

end CoreLean.WilsonLoop.Label.AreSmallOld

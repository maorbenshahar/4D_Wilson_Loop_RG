module

public import CoreLean.WilsonLoop.Core.StageFrameSharedRun

/-!
# The shared logarithm in the sum of the stage fields

## Main statements

* `IsAddedStageEnd.group_of_centre` discharges the membership test for the quotient.
* `shared_cost_le` charges both strips to the remainder of (ii).
* `IsStageFrameRun.field_from_shared_run` takes the continued representatives
  of the downward induction and the two initial estimates at stage `N`.
* `IsStageFrameRun.field_from_shared_cells` bounds the product of the
  fields of the run with the original fine rows in the distance sum.

## References

Core `lem:stage-frame` (ii), proof (b)–(d), `eq:link-data`.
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

local notation "leftErr" => u * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "rightErr" => v * Real.exp (-(δ₂ / 4) * (C.M * C.R n : ℝ))
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ε" => stageStripError C P n δ₂ (FlowNumbers.rate ν) u v holeCost

local notation "innerErr" => Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * u
local notation "strips" => 2 * Cfl * (1 + Cl) * H₀ * ε

open StageFrameData

/-- Core `lem:stage-frame` (d). The same decomposition at the real
centre that is used in `ready_run_of_shared_data` supplies the group
membership needed in `linkData_of_parent`, before taking the child link.
The parent has a boundary factor and a flow gauge as well. -/
theorem IsAddedStageEnd.group_of_centre {m : ℕ} {ϑf : ℝ}
    {F : MinimiserCentre G C.toScales}
    {g w h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (ha : h𝒳.IsAddedStageEnd hX hL 𝔫 m x)
    (hp : q ∈ Q)
    (hr : (T (m + 1)).Ready (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n
      (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ (c (m + 1)))
    (hc : (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g F)
    (hw : ∀ y ∈ (Rₘ m).Y, w (bc (Rₘ m).D'.toDomSeq y) ∈ G.complexified)
    (he : ∀ y ∈ (Rₘ m).Y, h y = w y * g y) :
    (h x)⁻¹ * nextGauge m x ∈ G.complexified ⊔ G.carrier := by
  have hx : x ∈ (Rₘ m).Y ∧ bc (Rₘ m).D'.toDomSeq x = x := by
    obtain ⟨i, hi, b, hb, hy, -, hx⟩ := ha
    obtain ⟨hl, hr⟩ := (Rₘ m).D'.bc_centre_of_mem_layerBonds hb
    obtain ⟨hl', hr'⟩ := Scales.mem_bondsWithin.1 hy
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hl', hl⟩
    rw [mem_singleton.1 hx]
    exact ⟨hr', hr⟩
  apply mul_mem
  · rw [he x hx.1]
    apply inv_mem
    have hw' := hw x hx.1
    have hg := hc.gauge_mem x hx.1
    rw [hx.2] at hw' hg
    exact mul_mem (Subgroup.mem_sup_left hw') (Subgroup.mem_sup_right hg)
  have hy : x ∈ (Rₘ (m + 1)).Y := stageFrameSupport_mono (Nat.le_succ m) hx.1
  obtain ⟨_, _, _, hM, hτ, hs, hres⟩ := hr.link
  obtain ⟨_, _, _, _, _, he', hc', hw', -⟩ := (hres q hp).exists_centre
  obtain ⟨_, hF⟩ := hr.state.family
  have hlink := (hM.eval hτ hs ((hr.inputs.isChainLinkFamily le_rfl).isLinkArgument q hp)).1
  simp only [StageFrameData.gauge, LocalisedSetting.linkGauge, he']
  exact mul_mem (mul_mem (mul_mem (Subgroup.mem_sup_left (hw' x hy).1)
    (Subgroup.mem_sup_right (hc'.gauge_mem x hy))) (Subgroup.mem_sup_left (hlink.factor_mem x hy)))
    (Subgroup.mem_sup_left (inv_mem (hF.gauge_mem q hp x hy)))

private theorem inner_cost_le (hu : 0 ≤ u) (hδ₂ : 0 ≤ δ₂) : leftErr ≤ innerErr := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  rw [mul_comm u]
  apply mul_le_mul_of_nonneg_right _ hu
  apply Real.exp_le_exp.2
  have h : 0 ≤ δ₂ * (C.M * C.R (ord + 1) : ℝ) := by positivity
  linarith only [le_mul_of_one_le_left h hL]

/-- The errors at the hole and at the outer edge in (c) both fit in
the per-link allowance of (ii), provided the flow rate is at most
the decay rate of the consecutive moves. -/
theorem shared_cost_le (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ holeCost)
    (hδ₂ : 0 ≤ δ₂) (hrate : ν.rate ≤ δ₂) :
    leftErr + rightErr ≤ ε := by
  unfold stageStripError
  apply add_le_add
  · exact (inner_cost_le (C := C) (P := P) (n := n) hu hδ₂).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [mul_comm v]
    apply mul_le_mul_of_nonneg_right _ hv
    apply Real.exp_le_exp.2
    linarith only [mul_le_mul_of_nonneg_right hrate
      (by positivity : 0 ≤ (C.M * C.R n : ℝ))]

/-- The field bound of Core `lem:stage-frame` (ii) for the run of
`ready_run_of_shared_data`. The input on the common rows allows the two
logarithms of (c). Only the original exponent on the changed fine bonds
is subject to distance decay from these bonds. -/
theorem IsStageFrameRun.field_from_shared_cells
    (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ T)
    (hp : q ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (T m).field q)
    (hm : P.depth + 2 ≤ C.R n) (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, D * (C.L : ℝ) ^ n ≤ dinf x z)
    (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl)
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
    (hρ : 0 ≤ ρ)
    (hcell : ∀ m < P.depth, ∀ hm' : ord + m < n, ∃ θ f g η,
      0 ≤ η ∧ η ≤ H₁ * (leftErr + rightErr) ∧
      (Rₘ m).IsLinkExponent G (src m hm') (B * δρ (ord + m)) ∧
      h𝒳.StageSharedCells hX hL 𝔫 m ((T m).base q) θ f (nextGauge m) g
        (src m hm') ((T m).exponent q) η)
    (hδ₂ : 0 ≤ δ₂) (hrate : ν.rate ≤ δ₂) (hH₁ : 0 ≤ H₁)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hmono : ∀ i ≤ n, ∀ j ≤ i, δρ j ≤ δρ i)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hw : 4 * Cfl * (1 + Cl) * H₀ + 2 * (2 * Cfl * H₁) ≤ K)
    (hc : stageFieldSum C ord n K ν.rate ϑ (δρ n) δρ layer a₀ D distances ω₀ ≤ 1 / 10000) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n (K * stageLayerFactor C.L ν.rate) ν.rate ϑ (δρ n) δρ
        layer a₀ D (fun j ↦ 7 / 8 * distances j) ω₀ := by
  have he (j : ℕ) : 0 ≤ δρ j := add_nonneg (P.δ'_pos j).le hρ
  have hη : 0 ≤ ε := by unfold stageStripError; positivity
  have hcost : 0 ≤ H₁ * ε := mul_nonneg hH₁ hη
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
    · intro m hm' i hi b hb hy hn
      change E m i b.1 b.2 ≠ 0 at hn
      have heq : E m = src m (hord m hm') := dite_eq_left hm'
      dsimp only [withComparisonRows]
      rw [heq] at hn ⊢
      obtain ⟨_, _, _, _, hrow⟩ := hcell m hm' (hord m hm')
      refine ⟨?_, hrow.2.2.1.norm_le i hi b hb hy⟩
      exact stageFrameExponent_support (b := b) hn
    · dsimp only [withComparisonRows]
      rw [hlast']
      exact hlast
  have hsource := H.isStageFieldSource_of_dataNorm_le (E := E) (δ' := δρ) (ξ := H₁ * ε)
    hp hm hl hf hx hfar hs (by
      intro m hle
      rcases hle.lt_or_eq with hm' | rfl
      · obtain ⟨_, _, _, _, hh⟩ := hcell m hm' (hord m hm')
        obtain ⟨h₀, h₁, _, hcells⟩ := hh
        rw [show E m = src m (hord m hm') from dite_eq_left hm']
        exact (hcells.dataNorm_le h₀ hδ.le x).trans (add_le_add_right
          (h₁.trans (mul_le_mul_of_nonneg_left (shared_cost_le hu hv hq hδ₂ hrate) hH₁)) _)
      rw [hlast']
      exact le_add_of_nonneg_right hcost)
  refine hsource.product_le_from_layer U.isGField_toConfig ?_ hm hx hfar hδ hlog (by positivity)
    (by linarith only [hB]) (by positivity) ht (fun j _ ↦ he j) hmono hK ?_ hc
  · intro m hle
    rw [hY m hle]
    exact le_rfl
  · unfold stageFrameOmega
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (by positivity)) hη)
    ring

/-- Core `lem:stage-frame` (ii) from (c),(d). Specialise the output of
`ready_run_of_shared_data` at the parameter in question. The costs
`b m` are the prefactors of the relative moves. Only stage `N` needs an
outer estimate in addition to the relative moves. -/
theorem IsStageFrameRun.field_from_shared_run
    (H : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ T)
    (hp : q ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (T m).field q)
    (hm : P.depth + 2 ≤ C.R n) (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, D * (C.L : ℝ) ^ n ≤ dinf x z)
    {s b : ℕ → ℝ} {τ : ℝ} {θ : Site C.size → ℝ} {f : ℕ → Form1 N C.size}
    {z : ℕ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hcfg : ∀ m < P.depth, c (m + 1) q = (h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A (m + 1))
    (hrun : ∀ m ≤ P.depth,
      (T m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ (c m) ∧
      h𝒳.StageHoleFrame hL 𝔫 hX m U (c m q) ((T m).gauge (Rₘ m) q)
        (stageBudget P.depth s τ m) (6 * stageBudget P.depth s τ m) ∧
      ∃ a d : ℝ, d ≤ 1 / 16 ∧ (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr
        𝔫.cubeTest.hG ν a d ((T m).a + (T m).b) U ((T m).argument q) (c m q)
          ((T m).transform q))
    (hτ : 0 ≤ τ) (hs : ∀ m ≤ P.depth, 0 ≤ s m)
    (hsum : ∑ m ∈ range (P.depth + 1), s m ≤ 1)
    (hsmall : Real.exp 1 * (τ + ∑ m ∈ range (P.depth + 1), s m) ≤ 1 / 192)
    (hbase : ∀ m ≤ P.depth, (T m).τ = stageBudget P.depth s τ (m + 1))
    (hpay : ∀ m ≤ P.depth, Cfl * stageFlowSize Cl ((T m).a + (T m).b) ≤ s m)
    (hflow : ∀ m ≤ P.depth, 2 * (|cg| * stageFlowSize Cl ((T m).a + (T m).b)) +
      (T m).γ ≤ 1 / 16)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hfields : ∀ m < P.depth, (T m).inner q = stageInnerForm θ (nextGauge m) (f m) ∧
      (T m).outer q = stageOuterForm (nextGauge m) (f m))
    (hstrip : ∀ m < P.depth, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l,
      StageStrip ℓ P.toOperationParams X m y l →
      unitNorm (c (m + 1) q) (f m) (((h𝒳 X hX).stageLocalSeq hL 𝔫 m).spacingAt y) y +
        ChainFar.gaugeError (z m y) ≤ b m * Real.exp (-(δ₂ / 4) * l))
    (hb : ∀ m < P.depth, 0 ≤ b m ∧ 6 * b m ≤ H₀ * u ∧ 3 * b m ≤ H₀ * v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ holeCost) (hH : 1 ≤ H₀) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hoN : ∀ y ∈ (Rₘ P.depth).boundarySites n (Yₘ P.depth),
      unitNorm ((restrict (Rₘ P.depth).X U).extend 1).toConfig ((T P.depth).outer q)
        ((Rₘ P.depth).D.spacingAt y) y ≤ H₀ * (innerErr + v))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).transform q) C₃₁ rh)
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ W' ((T P.depth).base q) ((T P.depth).inner q)
      ((T P.depth).outer q) ((T P.depth).transform q) ((T P.depth).exponent q))
    (hρ : 0 ≤ ρ)
    (hcell : ∀ m < P.depth, ∀ hm' : ord + m < n, ∃ θ f g η,
      0 ≤ η ∧ η ≤ H₁ * (leftErr + rightErr) ∧
      (Rₘ m).IsLinkExponent G (src m hm') (B * δρ (ord + m)) ∧
      h𝒳.StageSharedCells hX hL 𝔫 m ((T m).base q) θ f (nextGauge m) g
        (src m hm') ((T m).exponent q) η)
    (hδ₂ : 0 ≤ δ₂) (hrate : ν.rate ≤ δ₂) (hH₁ : 0 ≤ H₁)
    (hδ : 0 < ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hmono : ∀ i ≤ n, ∀ j ≤ i, δρ j ≤ δρ i)
    (hK : 2 * (2 * Cfl) * (B * stageScaleLoss C.L ν.rate) ≤ K)
    (hw : 4 * Cfl * (1 + Cl) * H₀ + 2 * (2 * Cfl * H₁) ≤ K)
    (hc : stageFieldSum C ord n K ν.rate ϑ (δρ n) δρ layer a₀ D distances ω₀ ≤ 1 / 10000) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldBound C n (K * stageLayerFactor C.L ν.rate) ν.rate ϑ (δρ n) δρ
        layer a₀ D (fun j ↦ 7 / 8 * distances j) ω₀ := by
  have hN := (hrun _ le_rfl).1
  have hn : 0 ≤ H₀ := zero_le_one.trans hH
  have he : 0 ≤ innerErr := by positivity
  have hi (m) (h : m < P.depth) :
      (∀ y ∈ (Rₘ m).plusSites,
        unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((T m).inner q)
          ((Rₘ m).D.spacingAt y) y ≤ H₀ * innerErr) ∧
      ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
        unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((T m).outer q)
          ((Rₘ m).D.spacingAt y) y ≤ H₀ * (innerErr + v) := by
    have hord : ord + m < n := by
      have := (h𝒳 X hX).isActive.depth_lt
      unfold OperationParams.oldOrder
      omega
    obtain ⟨hr, hkeep, hres⟩ := hrun (m + 1) h
    obtain ⟨_, _, hd, hrp⟩ := hres
    have hbud := (stageBudget_le hτ hs hsum (m + 1)).2.trans hsmall
    obtain ⟨hg, ha⟩ := hkeep.tests hord (hbud.trans (by norm_num)) (by linarith only [hbud])
    have hnext : (T (m + 1)).nextForm Cl Cfl ≤ 1 / 32 := by
      unfold nextForm stageFormBound
      refine (add_le_add (mul_le_mul_of_nonneg_right
        (add_le_add_right (hpay _ h) _) hr.base_nonneg) (hpay _ h)).trans ?_
      rw [hbase _ h, ← stageBudget_step h]
      exact hbud.trans (by norm_num)
    obtain ⟨h₀, h₁, h₂⟩ := hb m h
    have hmove := hstrip m h
    rw [hcfg m h] at hmove ha
    obtain ⟨hout, hin⟩ := stageForms_of_parent hord hm hr hp (hcfg m h) hrp hd (hflow _ h)
      hnext h₀ hθ hmove hg ha
    constructor
    · intro y hy
      rw [(hfields m h).1, (Rₘ m).unitNorm_congr_of_mem_plusSites
        (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hy]
      refine (hin y hy).trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inner_cost_le hu hδ₂) hn
    intro y hy
    have hy' : y ∈ (Rₘ m).plusSites := by
      refine mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hy).1).1, ?_⟩
      obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 (mem_inter.1 (mem_inter.1 hy).1).2
      exact mem_siteNbhd.2 ⟨w, mem_sdiff.2 ⟨hw, fun hw' ↦
        stageStar_outer_clearance hord hm hy ((dinf_comm ..).trans_le hd)
          (subset_siteNbhd _ _ hw')⟩, hd⟩
    rw [(hfields m h).2, (Rₘ m).unitNorm_congr_of_mem_plusSites
      (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hy']
    refine (hout y hy).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ₂]) (by positivity)))).trans
        (h₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) hn))
  refine H.field_from_shared_cells hp hY hm hx hfar hbox hN.link_nonneg hN.flow_nonneg
    hu hv hq hH hB ht (fun m h ↦ (hi m h).1) ?_ hh hlast hρ hcell hδ₂ hrate hH₁ hδ hlog
    hmono hK hw hc
  intro m h
  rcases h.lt_or_eq with h | rfl
  · exact (hi m h).2
  exact hoN

end CoreLean.WilsonLoop.Label.AreSmallOld

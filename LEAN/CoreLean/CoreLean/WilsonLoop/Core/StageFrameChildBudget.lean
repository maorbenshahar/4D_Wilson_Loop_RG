module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyNumbers

/-!
# The current allowance in an ordinary stage

## Main statements

* `Label.AreSmallOld.stageChildBase_plus` iterates a separate bound on the form
  at the sites needed to apply the current estimate.
* `Label.AreSmallOld.stageChildBase_budget` gives the actual child a base at
  its prescribed budget and bounds its normalised gauge.
* `StageFrameCharges.base_of_parent` applies these estimates to the recursive family.

## Implementation notes

The current estimate multiplies the size of the form by a fixed constant.
Reserve this cost once, in the initial budget. Keep the sharper estimate on
the one-site thickening by multiplying the two representatives there.
This avoids iterating the constant in the current estimate with the depth.

## References

Core `lem:stage-frame` (a),(d), `lem:frame-base` (i),(iii), `lem:collar-flow` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField StageFrameData SequenceIndex RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {n : ℕ}

section Link

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {U : GField G S.size} {V : E → Config N S.size} {D : StageFrameData G S E}
  {Y : Finset (Site S.size)} {M₁ : ℕ}

local notation "flow" => stageFlowSize Cl (D.a + D.b)

private theorem field_on_support (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ V)
    {p} (hp : p ∈ Q) {x} (hx : x ∈ 𝔖.Y) :
    unitNorm U.toConfig (D.field p) (𝔖.D.spacingAt x) x ≤ Cfl * flow := by
  obtain ⟨_, _, _, hM, ht, hs, -⟩ := h.link
  have hF := hM.isChainLinkMap.isFlowFamily h.rate h.link_nonneg
    (h.inputs.isChainLinkFamily le_rfl) ht hs
  have hf := hM.isCollarFlowMap.isCollarFlow _ _ (hF.isFlowArgument p hp)
  rw [← 𝔖.unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1)
    _ _ (𝔖.Y_subset_plusSites hx)]
  exact (hf.isFormBoundAt x hx).1.trans
    (mul_le_mul_of_nonneg_left (hF.source_le p hp x hx) h.flow_nonneg)

private theorem product_small (h : D.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ V)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y D.maps.cutoff) (hs : Cfl * flow ≤ 1 / 8)
    {p} (hp : p ∈ Q) {b} (hb : b ∈ bondsIn 𝔖.X) :
    S.spacing 0 * ‖D.field p b.1 b.2‖ < 1 / 4 ∧
    S.spacing 0 * ‖(D.base p).form b.1 b.2‖ < 1 / 4 := by
  have hJ := h.inputs.isSmall p hp
  refine ⟨?_, (hJ.form_le b hb).trans_lt (by norm_num)⟩
  by_cases hy : b ∈ bondsIn 𝔖.Y
  · have ha : S.spacing 0 ≤ 𝔖.D.spacingAt b.2 := S.spacing_monotone (Nat.zero_le _)
    exact ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos b.2).le b.1).trans
        (field_on_support h hp (mem_bondsIn.1 hy).1))).trans_lt (hs.trans_lt (by norm_num))
  obtain ⟨_, _, _, hM, ht, hv, -⟩ := h.link
  obtain ⟨hl, hf⟩ := hM.eval ht hv ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)
  have he : D.field p b.1 b.2 = (D.argument p).productField D.maps.cutoff b.1 b.2 :=
    (hf.form_eq b hb (fun h ↦ (hy h).elim)).trans (hl.move_eq b hb)
  rw [he]
  exact ((hJ.isSmallOn hχ).norm_productField_le hb).trans_lt (by norm_num)

end Link

namespace Label.AreSmallOld

variable {C : CubeSystem} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {U : GField G C.size} {m : ℕ}
  {D : StageFrameData G C.toScales E} {V : E → Config N C.size}
  {s : ℕ → ℝ} {τ σ : ℝ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "R₊" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "Y₊" => Label.stageFrameDomain ℓ P.toOperationParams X (m + 1)
local notation "A" => stageChildBase h𝒳 hX hL 𝔫 m D
local notation "rad" => 𝔫.cubeTest
local notation "flow" => stageFlowSize Cl (D.a + D.b)
local notation "cost" => Real.exp (ν.rate * (4 * C.L)) * flow
local notation "sharp" => stageBudget P.depth (fun i ↦ 192 * s i) σ

/-- Propagate a separate small form constant through `lem:stage-frame` (a).
Both parts of the one-site thickening use the affine product estimate,
including the bonds returning from the hole. -/
theorem stageChildBase_plus (hm : m < P.depth)
    (h : D.Ready R₊ (rad).hr (rad).hG ν U n Y₊ Q Qℝ Cl Cfl cg Cβ V)
    (hpay : Cfl * flow ≤ s (m + 1)) (hpay' : 192 * cost ≤ s (m + 1))
    (hs : s (m + 1) ≤ 1 / 8) (hσ : sharp (m + 2) ≤ 1 / 8)
    (hplus : ∀ p ∈ Q, ∀ x ∈ (R₊).plusSites,
      unitNorm U.toConfig (D.base p).form ((R₊).D.spacingAt x) x ≤ sharp (m + 2)) :
    ∀ p ∈ Q, ∀ x ∈ (Rₘ m).plusSites,
      unitNorm U.toConfig (A p).form ((Rₘ m).D.spacingAt x) x ≤ sharp (m + 1) := by
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  have hc : 0 ≤ cost := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (by have := h.link_nonneg; positivity) h.size_nonneg)
  have hcs := (le_mul_of_one_le_left hc (show (1 : ℝ) ≤ 192 by norm_num)).trans hpay'
  intro p hp x hx
  have hx' := hn.plusSites_subset hx
  have hf : unitNorm U.toConfig (D.field p) ((R₊).D.spacingAt x) x ≤ s (m + 1) := by
    by_cases hy : x ∈ (R₊).Y
    · exact (field_on_support h hp hy).trans hpay
    exact (h.field_at_hole hp hx' hy (holeStar_of_ready hm hx hy h hp)).trans hcs
  have ha : C.spacing 0 ≤ (R₊).D.spacingAt x := C.spacing_monotone (Nat.zero_le _)
  rw [stageBudget_step hm]
  exact (unitNorm_mono_unit ((Rₘ m).D.spacingAt_pos x).le (stageFrame_unit_le x)).trans
    ((unitNorm_movedForm_le_affine U.isGField_toConfig ha hf (hplus p hp x hx') hs hσ).trans
      (add_le_add le_rfl (le_mul_of_one_le_left (hc.trans hcs) (by norm_num))))

variable {hGc : G.carrier ≤ G.complexified} {B : MinimiserCentre G C.toScales}
  {B₃ t γ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "u" => stageBudget P.depth s τ (m + 1)
local notation "limits" => exists_stageFrameBase_current h𝒳 hX hL 𝔫 hGc
local notation "small" => Exists.choose limits
local notation "K" => Exists.choose (Exists.choose_spec limits)
local notation "curr" => exists_pow_mul_norm_current_le_of_isFlowBase
  𝔫.cubeTest.hr 𝔫.cubeTest.hG hGc C.L
local notation "J" => Exists.choose (Exists.choose_spec curr)
local notation "c" => min small (Exists.choose curr)
local notation "total" => Real.exp 1 * (σ + ∑ i ∈ range (P.depth + 1), 192 * s i)

private theorem initial_le_budget {k : ℕ} (hτ : 0 ≤ τ)
    (hs : ∀ i ≤ k, 0 ≤ s i) (j : ℕ) : τ ≤ stageBudget k s τ j := by
  rw [stageBudget, le_sub_iff_add_le, add_comm τ]
  exact le_mul_of_one_le_left (by positivity) (one_le_prod₀ fun i hi ↦
    le_add_of_nonneg_right (hs i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)))

/-- In `lem:stage-frame` (d) reserve the current cost in the initial constant
`τ`, after the constants of `lem:frame-base` have been fixed. The actual child
of (a) then satisfies `IsFlowBase` at the prescribed affine budget. The gauge
is the normalised inverse of the parent flow gauge. The last conclusion
carries the sharper form estimate to the next step. -/
theorem stageChildBase_budget (hm : m < P.depth)
    (h : D.Ready R₊ (rad).hr (rad).hG ν U n Y₊ Q Qℝ Cl Cfl cg Cβ V)
    (hν : ν.IsFrameNumbers B₃ small) (hβ : 0 ≤ ν.βd)
    (hM : (R₊).D'.MinimiserUniquenessHyp (rad).hr (R₊).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hM' : (Rₘ m).D'.MinimiserUniquenessHyp (rad).hr (Rₘ m).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hc₀ : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hU : IsReferenceField (Rₘ m) (rad).hG t (restrict (Rₘ m).X U))
    (ht : 0 ≤ t) (ht' : t ≤ c) (hBt : B₃ * (2 * ((C.L : ℝ) ^ 2 * t)) ≤ c)
    (hta : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ν.a₁v)
    (hax : ∀ x ∈ (Rₘ m).X, ∀ i < (Rₘ m).D.toDomSeq.sc x,
      (TransportRule.mean C.toScales (rad).hr (rad).hG).chainStep (rad).hr
        ((restrict (Rₘ m).X U).extend 1) i x = 1)
    (hZ : (R₊).D'.IsRegularCentre (rad).hr (rad).hG (R₊).Y ν.a₀v ν.a₁v D.maps.centre)
    (hB : (Rₘ m).IsReferenceCentre (rad).hr (rad).hG ν (restrict (Rₘ m).X U) B)
    (hρ : B.bound * B.radius ≤ c)
    (hγ : 2 * (|cg| * flow) + D.γ ≤ 1 / 32)
    (hε : 0 ≤ D.nextRegularity Cl Cfl) (hεa : D.nextRegularity Cl Cfl ≤ ν.a₁v)
    (hBε : B₃ * D.nextRegularity Cl Cfl ≤ small)
    (hBa : 2 * ((C.L : ℝ) ^ 2 * (B₃ * D.nextRegularity Cl Cfl)) ≤ ν.a₁v)
    (htau : D.τ = stageBudget P.depth s τ (m + 2))
    (hu' : u ≤ min c (1 / 192)) (hKu : K * u ≤ min ν.radius γ)
    (hpay : Cfl * flow ≤ s (m + 1)) (hpay' : 192 * cost ≤ s (m + 1))
    (hχ : (R₊).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n Y₊ D.maps.cutoff)
    (hs : ∀ i ≤ P.depth, 0 ≤ s i) (hsum : ∑ i ∈ range (P.depth + 1), 192 * s i ≤ 1)
    (hσ : 0 ≤ σ) (hreserve : J * (1 + B₃ + ν.bound) * (t + total) ≤ τ)
    (hplus : ∀ p ∈ Q, ∀ x ∈ (R₊).plusSites,
      unitNorm U.toConfig (D.base p).form ((R₊).D.spacingAt x) x ≤ sharp (m + 2)) :
    (∀ p ∈ Q, (Rₘ m).IsFlowBase (rad).hG ν (restrict (Rₘ m).X U) B u (A p)) ∧
    (∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y, ‖((A p).gauge x : Mat) - 1‖ ≤ γ) ∧
    ∀ p ∈ Q, ∀ x ∈ (Rₘ m).plusSites,
      unitNorm U.toConfig (A p).form ((Rₘ m).D.spacingAt x) x ≤ sharp (m + 1) := by
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  have h₃ := hν.B₃_nonneg
  have h₆ := hν.bound_nonneg
  have hJ := (curr).choose_spec.choose_spec.2.1
  have hJ₀ := zero_le_one.trans hJ
  have hcoeff : 1 ≤ 1 + B₃ + ν.bound := by linarith only [h₃, h₆]
  have hpos (i) (hi : i ≤ P.depth) : 0 ≤ 192 * s i := mul_nonneg (by norm_num) (hs i hi)
  have ht₀ : 0 ≤ total := mul_nonneg (Real.exp_pos _).le
    (add_nonneg hσ (sum_nonneg fun i hi ↦ hpos i (Nat.le_of_lt_succ (mem_range.mp hi))))
  have htotal : total ≤ τ :=
    ((le_add_of_nonneg_left ht).trans (le_mul_of_one_le_left (add_nonneg ht ht₀)
      (one_le_mul_of_one_le_of_one_le hJ hcoeff))).trans hreserve
  have hτ := ht₀.trans htotal
  have hu : τ ≤ u := initial_le_budget hτ hs _
  have hu₀ := hτ.trans hu
  have hu₁ : u = (1 + s (m + 1)) * D.τ + s (m + 1) := by
    rw [stageBudget_step hm s τ, htau]
  have hu₂ : s (m + 1) ≤ u := by
    rw [hu₁]
    exact le_add_of_nonneg_left (mul_nonneg (add_nonneg zero_le_one (hs _ hm)) h.base_nonneg)
  have hs₈ := (hu₂.trans (le_min_iff.mp hu').2).trans (by norm_num : (1 : ℝ) / 192 ≤ 1 / 8)
  have ht₈ := ((htotal.trans hu).trans (le_min_iff.mp hu').2).trans
    (by norm_num : (1 : ℝ) / 192 ≤ 1 / 8)
  have hsharp (i) : sharp i ≤ total := (stageBudget_le hσ hpos hsum i).2
  have hp' := stageChildBase_plus hm h hpay hpay' hs₈ ((hsharp _).trans ht₈) hplus
  obtain ⟨ht₁, ht₂⟩ := le_min_iff.mp ht'
  obtain ⟨hBt₁, hBt₂⟩ := le_min_iff.mp hBt
  obtain ⟨hρ₁, hρ₂⟩ := le_min_iff.mp hρ
  obtain ⟨hu₁', hu₂'⟩ := le_min_iff.mp hu'
  obtain ⟨ha₁, ha₂⟩ := le_min_iff.mp hu₁'
  obtain ⟨hK₁, hK₂⟩ := le_min_iff.mp hKu
  have hbase := (stageChildBase_current_of_charge (hGc := hGc) hm h hν hβ hM hM' hc₀ hU
    ht ht₁ hBt₁ hta hax hZ hB hρ₁ hγ hε hεa hBε hBa htau (le_min ha₁ hu₂')
    hK₁ hpay hpay' (fun _ hp _ hb ↦ product_small h hχ (hpay.trans hs₈)
      hp (bondsIn_mono hn.X_subset_X hb))).1
  refine ⟨?_, fun p hp x hx ↦ ((hbase p hp).2 x hx).1.trans hK₂, hp'⟩
  intro p hp
  have hb₀ := (hbase p hp).1
  have heq := eqOnBondsIn_toConfig_extend_restrict (Rₘ m).X U 1
  have hj : J * total ≤ B.radius := by
    refine le_trans ?_ (hu.trans ((le_mul_of_one_le_left hu₀
      (limits).choose_spec.choose_spec.2.1).trans (hK₁.trans hB.radius_le)))
    exact (mul_le_mul (le_mul_of_one_le_right hJ₀ hcoeff) (le_add_of_nonneg_left ht)
      ht₀ (by positivity)).trans hreserve
  have hb₆ : 0 ≤ B.bound := hB.bound_eq ▸ h₆
  have hcur := (curr).choose_spec.choose_spec.2.2 rfl C.two_le_mT
    (Nat.one_le_iff_ne_zero.2 (by positivity)) h₃ hM' hc₀ hU ht ht₂ hBt₂ hta hB hb₆ hb₀
    ((htotal.trans hu).trans ha₂) hj ((mul_le_mul_of_nonneg_left hj hb₆).trans hρ₂)
    (fun x hx ↦ by
      rw [(Rₘ m).unitNorm_congr_of_mem_plusSites heq _ _ hx]
      exact (hp' p hp x hx).trans (hsharp _))
  have hin : D.nextForm Cl Cfl ≤ u := by
    rw [hu₁]
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hpay _) h.base_nonneg) hpay
  have hform := stageChildBase_form h hβ (hin.trans (hu₂'.trans (by norm_num)))
  have hrep := hb₀.isBaseRep.congr heq (.refl _ _)
  refine { hb₀ with isBaseRep := IsBaseRep.congr ?_ heq.symm (.refl _ _) }
  refine isBaseRep_iff.2 ⟨hrep.eq, hrep.form_mem, fun x hx ↦ ?_⟩
  have hx' := hn.Y_subset hx
  have hf := (hform p hp x hx').mono hin
  obtain ⟨_, hF⟩ := h.state.family
  have hbb := hn.isBaseBoundAt_same hν.βd_nonneg hx hu₀
    (show (R₊).IsBaseBoundAt (rad).hG ν.βd U.toConfig (A p).form (D.config p) x x u
      (max (D.nextForm Cl Cfl) (D.nextCurrent Cl Cfl)) u from
      ⟨hf.1, (hF.isBaseRep p hp).current_le x hx', hf.2⟩)
  refine ⟨hbb.unitNorm_le, (hcur x hx).trans ?_, hbb.gradIncrement_le⟩
  rw [hB.bound_eq]
  exact hreserve.trans hu

end Label.AreSmallOld
namespace StageFrameCharges

open Label Label.AreSmallOld

variable {C : CubeSystem} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {U : GField G C.size} {m : ℕ}
  {D : StageFrameData G C.toScales E} {V : E → Config N C.size}
  {s b u : ℕ → ℝ} {σ d B₃ : ℝ} {Kd : BackgroundFieldNumbers}
  {hGc : G.carrier ≤ G.complexified} {M : ℕ → StageLinkPlan G C.toScales}
  {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → Label.StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ}

local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "charges" => StageFrameCharges 𝔫.cubeTest.hr 𝔫.cubeTest.hG Kd ord
  (OperationParams.depth (ROperationParams.toOperationParams P)) n M D s b u ν Cl Cfl cg d
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s (StageFrameData.τ D) D
local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "R₊" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "Y₊" => Label.stageFrameDomain ℓ P.toOperationParams X (m + 1)
local notation "rad" => 𝔫.cubeTest
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "limits" => exists_stageFrameBase_current h𝒳 hX hL 𝔫 hGc
local notation "small" => Exists.choose limits
local notation "K" => Exists.choose (Exists.choose_spec limits)
local notation "curr" => exists_pow_mul_norm_current_le_of_isFlowBase
  𝔫.cubeTest.hr 𝔫.cubeTest.hG hGc C.L
local notation "J" => Exists.choose (Exists.choose_spec curr)
local notation "c" => min small (Exists.choose curr)
local notation "sharp" => stageBudget P.depth (fun i ↦ 192 * s i) σ
local notation "total" => Real.exp 1 * (σ + ∑ i ∈ range (P.depth + 1), 192 * s i)
local notation "cap" => Real.exp 1 * (D.τ + ∑ i ∈ range (P.depth + 1), s i)
local notation "t" => LinkMaps.refConst (StageFrameData.maps (T m))
local notation "B" => LinkMaps.centre (StageFrameData.maps (T m))
local notation "ε" => StageFrameData.nextRegularity (T (m + 1)) Cl Cfl

/-- The two base tests in `run_of_box` at the ordinary step of `lem:stage-frame`.
Use the actual charges at the parent and child. At depth the extra form bound
reduces by `stageBudget_start` to the initial bound `σ`. -/
theorem base_of_parent (H : charges) (hm : m < P.depth)
    (h : (T (m + 1)).Ready R₊ (rad).hr (rad).hG ν U n Y₊ Q Qℝ Cl Cfl cg Cβ V)
    (hν : ν.IsFrameNumbers B₃ small) (hβ : 0 ≤ ν.βd)
    (hM : (R₊).D'.MinimiserUniquenessHyp (rad).hr (R₊).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hM' : (Rₘ m).D'.MinimiserUniquenessHyp (rad).hr (Rₘ m).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hc₀ : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hU : IsReferenceField (Rₘ m) (rad).hG t (restrict (Rₘ m).X U))
    (ht : 0 ≤ t) (ht' : t ≤ c) (hBt : B₃ * (2 * ((C.L : ℝ) ^ 2 * t)) ≤ c)
    (hta : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ν.a₁v)
    (hax : ∀ x ∈ (Rₘ m).X, ∀ i < (Rₘ m).D.toDomSeq.sc x,
      (TransportRule.mean C.toScales (rad).hr (rad).hG).chainStep (rad).hr
        ((restrict (Rₘ m).X U).extend 1) i x = 1)
    (hZ : (R₊).D'.IsRegularCentre (rad).hr (rad).hG (R₊).Y ν.a₀v ν.a₁v (T (m + 1)).maps.centre)
    (hB : (Rₘ m).IsReferenceCentre (rad).hr (rad).hG ν (restrict (Rₘ m).X U) B)
    (hρ : (B).bound * (B).radius ≤ c)
    (hεa : ε ≤ ν.a₁v) (hBε : B₃ * ε ≤ small)
    (hBa : 2 * ((C.L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v)
    (hu : cap ≤ c) (hKu : K * cap ≤ min ν.radius (M m).γ)
    (hχ : (R₊).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n Y₊ (T (m + 1)).maps.cutoff)
    (hσ : 0 ≤ σ) (hreserve : J * (1 + B₃ + ν.bound) * (t + total) ≤ D.τ)
    (hplus : ∀ p ∈ Q, ∀ x ∈ (R₊).plusSites,
      unitNorm U.toConfig ((T (m + 1)).base p).form ((R₊).D.spacingAt x) x ≤ sharp (m + 2)) :
    (∀ p ∈ Q, (Rₘ m).IsFlowBase (rad).hG ν (restrict (Rₘ m).X U) (T m).maps.centre
      (T m).τ ((T m).base p)) ∧
    (∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y, ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ) ∧
    ∀ p ∈ Q, ∀ x ∈ (Rₘ m).plusSites,
      unitNorm U.toConfig ((T m).base p).form ((Rₘ m).D.spacingAt x) x ≤ sharp (m + 1) := by
  have hs (i) (hi : i ≤ P.depth) := (H.size i hi).1.trans (H.size i hi).2.1
  obtain ⟨htau, -, hpay, hγ, hlim, -⟩ := H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) h.link_nonneg (show m + 1 ≤ P.depth from hm)
  have hcap := (stageBudget_le H.initial hs H.sum (m + 1)).2
  have hsum : ∑ i ∈ range (P.depth + 1), 192 * s i ≤ 1 := by
    have hs₀ := sum_nonneg (s := range (P.depth + 1)) (f := s)
      (fun i hi ↦ hs i (mem_range_succ_iff.mp hi))
    have hh := (le_add_of_nonneg_left H.initial).trans
      ((le_mul_of_one_le_left (add_nonneg H.initial hs₀) (Real.one_le_exp (by norm_num))).trans
        (H.total.trans (min_le_right ..)))
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by norm_num)
  have hε : 0 ≤ ε := by
    have hsize := h.size_nonneg
    have hflow := h.flow_nonneg
    have hτ := h.base_nonneg
    have hl := h.link_nonneg
    have hr := h.ref_nonneg
    unfold nextRegularity stageFlowSize
    positivity
  have hK := zero_le_one.trans (limits).choose_spec.choose_spec.2.1
  have hb := stageChildBase_budget (hGc := hGc) hm h hν hβ hM hM' hc₀ hU ht ht' hBt hta
    hax hZ hB hρ hγ hε hεa hBε hBa htau (le_min (hcap.trans hu) (hlim.trans (by norm_num)))
    ((mul_le_mul_of_nonneg_left hcap hK).trans hKu) hpay.1 hpay.2 hχ hs hsum hσ hreserve hplus
  rw [stageFrameFamily_step hm] at hb ⊢
  exact hb

end StageFrameCharges

end CoreLean.WilsonLoop

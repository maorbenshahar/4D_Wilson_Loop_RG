module

public import CoreLean.WilsonLoop.Core.StageFrameBaseStep
public import CoreLean.WilsonLoop.Core.StageFrameInductionRun
public import CoreLean.WilsonLoop.Core.TrivialCoordinates

/-!
# The base inherited from the next stage

## Main statements

`Ready.config_on_X` proves holomorphy and reality through the common hole.
`State.exists_nestedBase` restricts the base to a nested stage, retaining the
separate form and current constants.

## Implementation notes

The family in the state provides analytic continuation on the punctured
support. On the other bonds use the chain and flow maps themselves. For the
form one can choose the representative in the base estimate independently of
the representative in the family.

## References

Core `lem:stage-frame` (a),(d), `lem:frame-base`, `lem:collar-flow` (i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StageFrameData

open LocalisedSetting SupportField AverageHolo SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {𝔖 𝔗 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P Pℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}
  {D : StageFrameData G S E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The continuation of the previous link in Core `lem:stage-frame` (a) is
holomorphic and real on real arguments on **all** the bonds of its field domain. -/
theorem Ready.config_on_X (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c) :
    (∀ d ∈ bondsIn 𝔖.X, AnalyticOnNhd ℂ (fun p ↦ (D.config p d.1 d.2 : Mat)) P) ∧
    ∀ p ∈ Pℝ, ∀ d ∈ bondsIn 𝔖.X, D.config p d.1 d.2 ∈ G.carrier := by
  obtain ⟨_, _, _, hM, hτ, hs, -⟩ := h.link
  have hF := hM.isChainLinkMap.isFlowFamily h.rate h.link_nonneg
    (h.inputs.isChainLinkFamily le_rfl) hτ hs
  constructor
  · intro d hd p hp
    have hhol := hM.isCollarFlowMap.holomorphic E _ p
      ((hF.isOpen.eventually_mem hp).mono fun q hq ↦ ⟨_, hF.isFlowArgument q hq⟩)
      (hF.isHolomorphicAt p hp)
    exact analyticAt_expMul (hhol.1 d hd) ((hF.isHolomorphicAt p hp).config d hd)
  intro p hp d hd
  have hre := hM.isCollarFlowMap.real _ _ (hF.isFlowArgument p (hF.real_subset hp))
    (hF.config_mem p hp) (hF.gauge_mem p hp) (hF.move_mem p hp) (hF.exponent_mem p hp)
  exact expMul_apply_mem_carrier (S.spacing 0) (hre.2 d hd) (hF.config_mem p hp d hd)

/-- The first and third constants of `eq:base` after the stage. -/
def nextForm (D : StageFrameData G S E) (Cl Cfl : ℝ) : ℝ :=
  stageFormBound Cfl (stageFlowSize Cl (D.a + D.b)) D.τ

/-- The second constant of `eq:base` after the stage. -/
def nextCurrent (D : StageFrameData G S E) (Cl Cfl : ℝ) : ℝ :=
  Cfl * (D.maps.refConst + D.τ + stageFlowSize Cl (D.a + D.b))

/-- The real regularity constant of the family in `lem:frame-base`. -/
def nextRegularity (D : StageFrameData G S E) (Cl Cfl : ℝ) : ℝ :=
  2 * ((S.L : ℝ) ^ 2 * (D.maps.refConst + 20 * (D.τ + Cfl * stageFlowSize Cl (D.a + D.b))))

omit [NeZero R] in
/-- The representatives from the state on the enlarged domain of the previous
link, with the first bound retained before combining it with the current bound. -/
theorem State.exists_baseRep (h : D.State 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c) :
    ∃ A : E → Form1 N S.size, ∀ p ∈ P,
      IsBaseRep 𝔖 hG ν.βd (max (D.nextForm Cl Cfl) (D.nextCurrent Cl Cfl)) U.toConfig
        (A p) (D.config p) ∧
      ∀ x ∈ 𝔖.Y, unitNorm U.toConfig (A p) (𝔖.D.spacingAt x) x ≤ D.nextForm Cl Cfl := by
  unfold State at h
  choose! A hA he hb using h.base
  refine ⟨A, fun p hp ↦ ?_⟩
  have hu := eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1
  refine ⟨(isBaseRep_iff.2 ⟨he p hp, hA p hp, fun x hx ↦ (hb p hp x hx).mono
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _)⟩).congr hu (.refl _ _), ?_⟩
  intro x hx
  rw [← 𝔖.unitNorm_congr_of_mem_plusSites hu _ _ (𝔖.Y_subset_plusSites hx)]
  exact (hb p hp x hx).unitNorm_le

/-- The base for the next stage from the state in Core `lem:stage-frame` (a).
The gauge estimate uses only the first constant of `eq:base`. The extra
one-site collar on the hole side is not part of the punctured support. -/
theorem State.exists_nestedBase (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
        {𝔖 𝔗 : LocalisedSetting he R he' R'} {n : ℕ} {Y : Finset (Site S.size)}
        {ν : FlowNumbers} {U : GField G S.size} {E : Type} [NormedAddCommGroup E]
        [NormedSpace ℂ E] {P Pℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
        {c : E → Config N S.size} {D : StageFrameData G S E},
      D.State 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c → 𝔗.IsNested 𝔖 →
      ∀ {B₃ : ℝ}, ν.IsFrameNumbers B₃ δ →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y →
      𝔗.D'.MinimiserUniquenessHyp hr 𝔗.Y hG ν.a₀v ν.a₁v B₃ → 𝔗.D'.HasCollar 𝔗.Y →
      ∀ {t : ℝ} {T : MinimiserCentre G S}, IsReferenceField 𝔗 hG t (restrict 𝔗.X U) →
      0 ≤ t → t ≤ δ → B₃ * (2 * ((L : ℝ) ^ 2 * t)) ≤ δ → 2 * ((L : ℝ) ^ 2 * t) ≤ ν.a₁v →
      (∀ x ∈ 𝔗.X, ∀ i < 𝔗.D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr
        ((restrict 𝔗.X U).extend 1) i x = 1) →
      𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v D.maps.centre →
      𝔗.IsReferenceCentre hr hG ν (restrict 𝔗.X U) T → T.bound * T.radius ≤ δ →
      2 * (|cg| * stageFlowSize Cl (D.a + D.b)) + D.γ ≤ 1 / 32 →
      0 ≤ D.nextRegularity Cl Cfl → D.nextRegularity Cl Cfl ≤ ν.a₁v →
      B₃ * D.nextRegularity Cl Cfl ≤ δ →
      2 * ((L : ℝ) ^ 2 * (B₃ * D.nextRegularity Cl Cfl)) ≤ ν.a₁v →
      0 ≤ D.nextForm Cl Cfl → D.nextForm Cl Cfl ≤ δ → K * D.nextForm Cl Cfl ≤ ν.radius →
      ∀ {A : E → Form1 N S.size},
      (∀ p ∈ P, IsBaseRep 𝔖 hG ν.βd (max (D.nextForm Cl Cfl) (D.nextCurrent Cl Cfl))
        U.toConfig (A p) (D.config p) ∧
        ∀ x ∈ 𝔖.Y, unitNorm U.toConfig (A p) (𝔖.D.spacingAt x) x ≤ D.nextForm Cl Cfl) →
      ∃ B : E → FlowBase N S, (∀ p, (B p).config = D.config p ∧ (B p).form = A p) ∧
        (∀ p ∈ P, 𝔗.IsFlowBase hG ν (restrict 𝔗.X U) T
          (max (D.nextForm Cl Cfl) (D.nextCurrent Cl Cfl)) (B p)) ∧
        (∀ p ∈ P, ∀ x ∈ 𝔗.Y, ‖((B p).gauge x : Mat) - 1‖ ≤ K * D.nextForm Cl Cfl) ∧
        (∀ p ∈ Pℝ, ∀ x ∈ 𝔗.Y, (B p).gauge x ∈ G.carrier) ∧
        ∀ x ∈ 𝔗.Y, AnalyticOnNhd ℂ (fun p ↦ ((B p).gauge x : Mat)) P := by
  obtain ⟨δ, K, hδ, hK, H⟩ := IsNested.exists_isFlowBase.{0} hr hG L
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro S hSL hmT e e' R R' he he' _ _ 𝔖 𝔗 n Y ν U E _ _ P Pℝ Cl Cfl cg Cβ c D h hn B₃ hν
    hM hC hM' hC' t T hU ht htδ htB hta hax hZ hT hρ hg hε hεa hεB hBa hτ hτδ hKτ A hA
  unfold State at h
  obtain ⟨A₀, hF⟩ := h.family
  have hF' := { hF with isBaseRep := fun p hp ↦ (hA p hp).1 }
  obtain ⟨hb, han, hre⟩ := H hSL hmT hn hν.B₃_nonneg hν.a₀v_nonneg hν.a₀v_le hν.βd_nonneg
    hM hC hM' hC' hU ht htδ htB hta hax hZ hT (hT.bound_eq ▸ hν.bound_nonneg) hρ hF' hg
    hε hεa hεB hBa hτ hτδ hKτ (fun p hp x hx ↦
      (unitNorm_mono_unit (𝔗.D.spacingAt_pos x).le (hn.unit_le x hx)).trans
        ((hA p hp).2 x (hn.Y_subset hx)))
  refine ⟨fun p ↦ ⟨D.config p, A p, 𝔗.D'.centreGauge
    (D.maps.eval D.τ (D.a + D.b) (D.argument p)).gauge⁻¹⟩, fun _ ↦ ⟨rfl, rfl⟩,
    fun p hp ↦ (hb p hp).1, fun p hp x hx ↦ ((hb p hp).2 x hx).2, ?_, han⟩
  exact fun p hp ↦ hre p fun x hx ↦ hF.gauge_mem_carrier p hp x (hn.Y_subset hx)

end CoreLean.WilsonLoop.StageFrameData

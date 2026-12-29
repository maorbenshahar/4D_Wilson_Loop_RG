module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyRun
public import CoreLean.WilsonLoop.Core.FrameBaseCurrent

/-!
# The current on a punctured stage

## Main statements

* `exists_stageFrameBase_current` gives the current estimate of
  `lem:frame-base` (iii) at every stage, including the one based on the
  second link.
* `stageChildBase_current` supplies the part of the first estimate needed
  on the deleted side for the computed representative.

## Implementation notes

The larger field domain need not be contained in the preceding punctured
support. Use nested settings, retaining the old current estimate only
until the minimiser identity is proved. The new estimate uses the form
on the one-site collar, with no current bound there.

## References

Core `lem:stage-frame` (a), `lem:frame-base` (i)–(iii), `eq:base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open LocalisedSetting SupportField StageFrameData SequenceIndex RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (hGc : G.carrier ≤ G.complexified)

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "parent" => stageFrameParent h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "rad" => 𝔫.cubeTest

include hGc in
/-- The current in the units of the child in `lem:stage-frame` (a).
The representative may differ from the one supplied by the link family.
Only its first and third tests are required. The first is also required
at the neighbouring sites in the larger field domain. -/
theorem exists_stageFrameBase_current :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {m}, m ≤ P.depth → ∀ {Y₂ : Finset (Site C.size)},
      (m = P.depth → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂) →
      ∀ {ν : FlowNumbers} {B₃ : ℝ}, ν.IsFrameNumbers B₃ c →
      (parent Y₂ m).D'.MinimiserUniquenessHyp (rad).hr (parent Y₂ m).Y (rad).hG ν.a₀v ν.a₁v B₃ →
      (parent Y₂ m).D'.HasCollar (parent Y₂ m).Y →
      (Rₘ m).D'.MinimiserUniquenessHyp (rad).hr (Rₘ m).Y (rad).hG ν.a₀v ν.a₁v B₃ →
      (Rₘ m).D'.HasCollar (Rₘ m).Y → ∀ {U : GField G C.size} {t : ℝ},
      IsReferenceField (Rₘ m) (rad).hG t (restrict (Rₘ m).X U) → 0 ≤ t → t ≤ c →
      B₃ * (2 * ((C.L : ℝ) ^ 2 * t)) ≤ c → 2 * ((C.L : ℝ) ^ 2 * t) ≤ ν.a₁v →
      (∀ x ∈ (Rₘ m).X, ∀ i < (Rₘ m).D.toDomSeq.sc x,
        (TransportRule.mean C.toScales (rad).hr (rad).hG).chainStep (rad).hr
          ((restrict (Rₘ m).X U).extend 1) i x = 1) →
      ∀ {Z B : MinimiserCentre G C.toScales},
      (parent Y₂ m).D'.IsRegularCentre (rad).hr (rad).hG (parent Y₂ m).Y ν.a₀v ν.a₁v Z →
      (Rₘ m).IsReferenceCentre (rad).hr (rad).hG ν (restrict (Rₘ m).X U) B →
      B.bound * B.radius ≤ c →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
        {V : E → ComplexData N C.toScales} {W : E → Config N C.size}
        {F A : E → Form1 N C.size} {g : E → Site C.size → GLN} {τ γ ε u : ℝ},
      (parent Y₂ m).IsLinkFamily (rad).hr (rad).hG ν U Z τ γ ε Q Qℝ V W F g →
      γ ≤ 1 / 32 → 0 ≤ ε → ε ≤ ν.a₁v → B₃ * ε ≤ c →
      2 * ((C.L : ℝ) ^ 2 * (B₃ * ε)) ≤ ν.a₁v → 0 ≤ u → u ≤ c → K * u ≤ ν.radius →
      (∀ p ∈ Q, EqOnBondsIn (Rₘ m).X (W p)
        (expMul (C.spacing 0 : ℂ) (A p) U.toConfig)) →
      (∀ p ∈ Q, ∀ b ∈ bondsIn (Rₘ m).X, A p b.1 b.2 ∈ G.lieC) →
      (∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y, (Rₘ m).IsFormBoundAt ν.βd U.toConfig (A p) x x u) →
      (∀ p ∈ Q, ∀ x ∈ (Rₘ m).plusSites, x ∉ (Rₘ m).Y →
        unitNorm U.toConfig (A p) ((Rₘ m).D.spacingAt x) x ≤ u) →
      (∀ p ∈ Q, (Rₘ m).IsFlowBase (rad).hG ν (restrict (Rₘ m).X U) B
          (max u (min τ (K * (1 + B₃ + B.bound) * (t + u))))
          ⟨W p, A p, (Rₘ m).D'.centreGauge (g p)⁻¹⟩ ∧
        ∀ x ∈ (Rₘ m).Y, ‖(((Rₘ m).D'.centreGauge (g p)⁻¹ x : GLN) : Mat) - 1‖ ≤ K * u ∧
          (Rₘ m).D'.spacingAt x ^ 3 * ‖fun μ ↦ current (C.spacing 0 : ℂ) (rad).hG
            (W p) μ x‖ ≤ min τ (K * (1 + B₃ + B.bound) * (t + u))) ∧
      (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ
        (fun p ↦ (((Rₘ m).D'.centreGauge (g p)⁻¹ x : GLN) : Mat)) Q) ∧
      ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, (Rₘ m).D'.centreGauge (g p)⁻¹ x ∈ G.carrier := by
  obtain ⟨c₁, K₁, hc₁, hK₁, H₁⟩ :=
    IsNested.exists_isFlowBase_of_isMinimiserFamily.{0} (rad).hr (rad).hG C.L
  obtain ⟨c₂, K₂, hc₂, hK₂, H₂⟩ :=
    exists_pow_mul_norm_current_le_of_isFlowBase (rad).hr (rad).hG hGc C.L
  refine ⟨min c₁ c₂, max K₁ K₂, by positivity, hK₁.trans (le_max_left ..), ?_⟩
  intro m hm Y₂ hY ν B₃ hν hM hc hM' hc' U t hU ht ht' hBt hta hax Z B hZ hB hρ
    E _ _ Q Qℝ V W F A g τ γ ε u hF hγ hε hεa hBε hBa hu hu' hKu he hmem hb hp
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX Y₂ hm hY
  have h₃ := hν.B₃_nonneg
  have h₆ : 0 ≤ B.bound := hB.bound_eq ▸ hν.bound_nonneg
  rw [le_min_iff] at ht' hBt hρ hu'
  have hK₁u := (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hu).trans hKu
  have hK₂u := (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hu).trans
    (hKu.trans hB.radius_le)
  have hrep (p) (hq : p ∈ Q) (v : ℝ)
      (hj : ∀ x ∈ (Rₘ m).Y, (Rₘ m).D'.spacingAt x ^ 3 *
        ‖fun μ ↦ current (C.spacing 0 : ℂ) (rad).hG (W p) μ x‖ ≤ v) :
      IsBaseRep (Rₘ m) (rad).hG ν.βd (max u v) U.toConfig (A p) (W p) :=
    isBaseRep_iff.2 ⟨he p hq, hmem p hq, fun x hx ↦
      (show (Rₘ m).IsBaseBoundAt (rad).hG ν.βd U.toConfig (A p) (W p) x x u v u from
        ⟨(hb p hq x hx).1, hj x hx, (hb p hq x hx).2⟩).mono
          (le_max_left ..) (le_max_right ..) (le_max_left ..)⟩
  have hold (p) (hq : p ∈ Q) := ((hF.isBaseRep p hq).of_isNested hn hν.βd_nonneg).current_le
  obtain ⟨hbase, han, hre⟩ := H₁ rfl C.two_le_mT hn h₃ hν.a₀v_nonneg
    (le_min_iff.mp hν.a₀v_le).1 hM hc hM' hc' hU ht ht'.1 hBt.1 hta hax hZ hB h₆ hρ.1
    (hF.isMinimiserFamily_of_isNested hn) (τ := fun _ ↦ max u τ)
    (fun p hq ↦ hrep p hq τ (hold p hq)) hγ hε hεa (le_min_iff.mp hBε).1 hBa hu hu'.1
    hK₁u (fun p hq x hx ↦ (hb p hq x hx).1)
  refine ⟨?_, han, fun p hq ↦ hre p fun x hx ↦ hF.gauge_mem_carrier p hq x (hn.Y_subset hx)⟩
  intro p hq
  have heq := eqOnBondsIn_toConfig_extend_restrict (Rₘ m).X U 1
  have hnew := H₂ rfl C.two_le_mT (Nat.one_le_iff_ne_zero.2 (by positivity))
    h₃ hM' hc' hU ht ht'.2 hBt.2 hta hB h₆ (hbase p hq).1 hu'.2 hK₂u
    ((mul_le_mul_of_nonneg_left hK₂u h₆).trans hρ.2) (fun x hx ↦ by
      rw [(Rₘ m).unitNorm_congr_of_mem_plusSites heq _ _ hx]
      by_cases hy : x ∈ (Rₘ m).Y
      · exact (hb p hq x hy).1
      exact hp p hq x hx hy)
  have hcur (x) (hx : x ∈ (Rₘ m).Y) := le_min (hold p hq x hx)
    ((hnew x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (by positivity)) (by positivity)))
  exact ⟨{ (hbase p hq).1 with isBaseRep := (hrep p hq _ hcur).congr heq.symm (.refl _ _) },
    fun x hx ↦ ⟨((hbase p hq).2 x hx).2.trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) hu), hcur x hx⟩⟩

variable {h𝒳 hX hL 𝔫 hGc}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {U : GField G C.size} {ν : FlowNumbers} {m : ℕ}
  {D : StageFrameData G C.toScales E} {V : E → Config N C.size}
  {B : MinimiserCentre G C.toScales} {B₃ Cl Cfl cg t u : ℝ} {Cβ : ℝ → ℝ}

local notation "limits" => exists_stageFrameBase_current h𝒳 hX hL 𝔫 hGc
local notation "small" => Exists.choose limits
local notation "K" => Exists.choose (Exists.choose_spec limits)
local notation "Yₘ" => Label.stageFrameDomain ℓ P.toOperationParams X
local notation "A" => stageChildBase h𝒳 hX hL 𝔫 m D
local notation "R₊" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "cost" => Real.exp (ν.rate * (4 * C.L)) *
  stageFlowSize Cl (StageFrameData.a D + StageFrameData.b D)
local notation "prior" => max (StageFrameData.nextForm D Cl Cfl)
  (StageFrameData.nextCurrent D Cl Cfl)
local notation "jBound" => min prior (K * (1 + B₃ + MinimiserCentre.bound B) * (t + u))

/-- The computed base in (a), with the two current estimates kept separate
from the affine bound `u` on the form. The extra collar estimate comes from
the parent form at surviving sites and from `Ready.base_at_hole` elsewhere.
The two pointwise smallness tests on the larger domain suffice for the
logarithm of the product to represent the base there. -/
theorem stageChildBase_current (hm : m < P.depth)
    (h : D.Ready R₊ (rad).hr (rad).hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ V)
    (hν : ν.IsFrameNumbers B₃ small)
    (hM : (R₊).D'.MinimiserUniquenessHyp (rad).hr (R₊).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hM' : (Rₘ m).D'.MinimiserUniquenessHyp (rad).hr (Rₘ m).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hc : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hU : IsReferenceField (Rₘ m) (rad).hG t (restrict (Rₘ m).X U))
    (ht : 0 ≤ t) (ht' : t ≤ small) (hBt : B₃ * (2 * ((C.L : ℝ) ^ 2 * t)) ≤ small)
    (hta : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ν.a₁v)
    (hax : ∀ x ∈ (Rₘ m).X, ∀ i < (Rₘ m).D.toDomSeq.sc x,
      (TransportRule.mean C.toScales (rad).hr (rad).hG).chainStep (rad).hr
        ((restrict (Rₘ m).X U).extend 1) i x = 1)
    (hZ : (R₊).D'.IsRegularCentre (rad).hr (rad).hG (R₊).Y ν.a₀v ν.a₁v D.maps.centre)
    (hB : (Rₘ m).IsReferenceCentre (rad).hr (rad).hG ν (restrict (Rₘ m).X U) B)
    (hρ : B.bound * B.radius ≤ small)
    (hγ : 2 * (|cg| * stageFlowSize Cl (D.a + D.b)) + D.γ ≤ 1 / 32)
    (hε : 0 ≤ D.nextRegularity Cl Cfl) (hεa : D.nextRegularity Cl Cfl ≤ ν.a₁v)
    (hBε : B₃ * D.nextRegularity Cl Cfl ≤ small)
    (hBa : 2 * ((C.L : ℝ) ^ 2 * (B₃ * D.nextRegularity Cl Cfl)) ≤ ν.a₁v)
    (hu : 0 ≤ u) (hu' : u ≤ small) (hKu : K * u ≤ ν.radius)
    (hτ : D.τ ≤ 1 / 8) (hs : cost ≤ 1 / 8)
    (hin : D.nextForm Cl Cfl ≤ u) (hout : (1 + 192 * cost) * D.τ + cost ≤ u)
    (hsmall : ∀ p ∈ Q, ∀ b ∈ bondsIn (Rₘ m).X,
      C.spacing 0 * ‖D.field p b.1 b.2‖ < 1 / 4 ∧
      C.spacing 0 * ‖(D.base p).form b.1 b.2‖ < 1 / 4)
    (hform : ∀ p ∈ Q, ∀ x ∈ (R₊).Y, (R₊).IsFormBoundAt ν.βd U.toConfig (A p).form x x
      (D.nextForm Cl Cfl)) :
    (∀ p ∈ Q, (Rₘ m).IsFlowBase (rad).hG ν (restrict (Rₘ m).X U) B
        (max u jBound) (A p) ∧
      ∀ x ∈ (Rₘ m).Y, ‖((A p).gauge x : Mat) - 1‖ ≤ K * u ∧
        (Rₘ m).D'.spacingAt x ^ 3 * ‖fun μ ↦ current (C.spacing 0 : ℂ) (rad).hG
          (D.config p) μ x‖ ≤ jBound) ∧
    (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ ((A p).gauge x : Mat)) Q) ∧
    ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, (A p).gauge x ∈ G.carrier := by
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  have H := (limits).choose_spec.choose_spec.2.2 hm.le (Y₂ := ∅)
    (fun he ↦ (hm.ne he).elim) hν
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at H
  obtain ⟨F, hF⟩ := h.state.family
  refine H hM h.collar hM' hc hU ht ht' hBt hta hax hZ hB hρ
    («A» := fun p ↦ (A p).form) hF hγ hε hεa hBε hBa hu hu' hKu ?_ ?_ ?_ ?_
  · intro p hp b hb
    obtain ⟨h₁, h₂⟩ := hsmall p hp b hb
    have hrep := (h.inputs.base p hp).isBaseRep.congr
      (eqOnBondsIn_toConfig_extend_restrict (R₊).X U 1) (.refl _ _)
    change expMul _ _ (D.base p).config b.1 b.2 =
      expMul _ (movedForm _ _ _) _ b.1 b.2
    rw [expMul, hrep.eq b (bondsIn_mono hn.X_subset_X hb), expMul, expMul, movedForm_apply,
      expU_inv_smul_psi (C.spacing_pos 0) h₁ h₂, mul_assoc]
  · intro p hp b hb
    obtain ⟨h₁, h₂⟩ := hsmall p hp b hb
    have hb' := bondsIn_mono hn.X_subset_X hb
    have hh := (h.state.flow p hp).form_mem b hb'
    have hb₀ := (h.inputs.base p hp).isBaseRep.form_mem b hb'
    have he (M : Mat) : ‖(C.spacing 0 : ℂ) • M‖ = C.spacing 0 * ‖M‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]
    change movedForm _ (D.field p) (D.base p).form b.1 b.2 ∈ G.lieC
    rw [movedForm_apply]
    exact (G.lieCSubmodule (rad).hG).smul_mem _ (psi_mem_lieC (rad).hG
      ((G.lieCSubmodule (rad).hG).smul_mem _ hh) ((G.lieCSubmodule (rad).hG).smul_mem _ hb₀)
      ((he _).trans_lt h₁) ((he _).trans_lt h₂))
  · intro p hp x hx
    have hx' := hn.Y_subset hx
    have hf := (hform p hp x hx').mono hin
    have hbb : (R₊).IsBaseBoundAt (rad).hG ν.βd U.toConfig (A p).form (D.config p) x x
        u prior u := ⟨hf.1, (hF.isBaseRep p hp).current_le x hx', hf.2⟩
    simpa only [max_self] using
      (hn.isBaseBoundAt_same hν.βd_nonneg hx hu hbb).isFormBoundAt
  intro p hp x hx _
  by_cases hy : x ∈ (R₊).Y
  · exact (unitNorm_mono_unit ((Rₘ m).D.spacingAt_pos x).le (stageFrame_unit_le x)).trans
      ((hform p hp x hy).1.trans hin)
  exact (h.base_at_hole hp hn hx hy (holeStar_of_ready hm hx hy h hp)
    (stageFrame_unit_le x) hτ hs).trans hout

end CoreLean.WilsonLoop.Label.AreSmallOld

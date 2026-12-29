module

public import CoreLean.WilsonLoop.Core.StageFrameInductionLast
public import CoreLean.WilsonLoop.Core.StageFrameLinksCoordinates
public import CoreLean.WilsonLoop.Core.StageFrameReadyCost
public import CoreLean.WilsonLoop.Core.StageFrameReadyStep
public import CoreLean.WilsonLoop.Core.StageFrameProduct
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.WilsonPartNumbers

/-!
# The base next to the hole and the cost of consecutive links

## Main statements

* `Ready.field_at_hole` and `Ready.base_at_hole` use the extension of the
  flow to the bonds outside the support.
* `exists_ready_run` carries the input tests through downward induction.

## References

Core `lem:stage-frame` (a),(d), `lem:collar-flow` (i), `lem:product`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField Blocks LatticePaths LatticeKappa SequenceIndex

namespace StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 𝔗 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {ν : FlowNumbers}
  {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P Pℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}
  {D : StageFrameData G S E} {p : E} {x : Site S.size}

omit [NeZero R] [NeZero R'] in
/-- The extra sites in the one-site thickening are covered by the same
thickening of the parent, even when the two supports share a hole. -/
theorem _root_.CoreLean.WilsonLoop.LocalisedSetting.IsNested.plusSites_subset
    (hn : 𝔗.IsNested 𝔖) : 𝔗.plusSites ⊆ 𝔖.plusSites := by
  intro y hy
  obtain ⟨hx, hy⟩ := mem_inter.1 hy
  obtain ⟨z, hz, h⟩ := mem_siteNbhd.1 hy
  exact mem_inter.2 ⟨hn.X_subset_X hx, mem_siteNbhd.2 ⟨z, hn.Y_subset hz, h⟩⟩

variable (𝔖 n Y D p x) in
/-- The fine bonds used by a unit norm at a hole site. Only the bonds
returning to the support require a condition on the exponent. -/
def HoleStar : Prop :=
  ∀ μ (y : Site S.size), dinf x y ≤ 1 → (μ, y) ∈ bondsIn 𝔖.X ∧
    ((μ, y) ∈ bondsIn 𝔖.Y →
      (μ, y.cast S.cellNum_zero.symm) ∉ S.bondsMeeting 0 (Nat.zero_le _) (𝔖.boundarySites n Y) ∧
      D.exponent p 0 μ (y.cast S.cellNum_zero.symm) = 0)

local notation "size₀" => stageFlowSize Cl (D.a + D.b)
local notation "cost" => Real.exp (ν.rate * (4 * S.L)) * size₀

/-- Core `lem:stage-frame` (a) at `x ∈ Y'^+ ∖ Y'`. On every bond used by the
norm the flow field is the move. In particular, on the returning bonds we
use the zero-exponent clause of `lem:collar-flow` (i). -/
theorem Ready.field_at_hole (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c)
    (hp : p ∈ P) (hx : x ∈ 𝔖.plusSites) (ho : x ∉ 𝔖.Y)
    (hstar : HoleStar 𝔖 n Y D p x) :
    unitNorm U.toConfig (D.field p) (𝔖.D.spacingAt x) x ≤ cost := by
  obtain ⟨_, _, _, hM, ht, hs, -⟩ := h.link
  have hF := hM.isChainLinkMap.isFlowFamily h.rate h.link_nonneg
    (h.inputs.isChainLinkFamily le_rfl) ht hs
  obtain ⟨hl, hf⟩ := hM.eval ht hs ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)
  have he (μ) (y : Site S.size) (hy : dinf x y ≤ 1) :
      D.field p μ y = D.maps.move (D.argument p) μ y := by
    obtain ⟨hb, hh⟩ := hstar μ y hy
    refine hf.form_eq (μ, y) hb fun hby ↦ ?_
    have hz : y ∉ 𝔖.D'.Ω 1 := fun hz ↦ ho (h.collar x y hz (by have := S.L_pos; omega))
    have hz' : y + unit _ μ ∉ 𝔖.D'.Ω 1 := by
      intro hz'
      refine ho (h.collar _ _ hz' ?_)
      rw [dinf_comm]
      exact (dinf_triangle _ y _).trans ((add_le_add (dinf_add_unit y μ)
        ((dinf_comm y x).trans_le hy)).trans (by have := S.L_pos; omega))
    have hy' : (μ, y.cast S.cellNum_zero.symm) ∈ S.bondsWithin 0 (Nat.zero_le _) 𝔖.Y := by
      apply Scales.mem_bondsWithin.2
      exact ⟨(S.centre_cells_zero_cast y).symm ▸ (mem_bondsIn.1 hby).1,
        (S.centre_cells_zero_cast_add_unit y μ).symm ▸ (mem_bondsIn.1 hby).2⟩
    exact ⟨hz, hz', (hl.exponent_eq _ _ _ (DomainSeq.mem_layerBonds_zero_cast_iff.2
      ⟨hz, hz'⟩) hy' (hh hby).1).trans (hh hby).2⟩
  rw [unitNorm_congr_form he, ← 𝔖.unitNorm_congr_of_mem_plusSites
    (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hx]
  obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hdist : 𝔖.D'.siteDist y x ≤ 4 * S.L := by
    have h' := 𝔖.D'.siteDist_le_of_dinf_le (c := 1) h.width (x := y) (y := x)
      (by rw [dinf_comm, one_mul]; exact hd.trans (pow_pos S.L_pos _))
    simpa using h'
  have hsource := (le_add_of_nonneg_right dataNorm_nonneg).trans (hF.source_le p hp y hy)
  have hcost := (le_weightedUnitNorm hx).trans hsource
  have hh := mul_le_mul_of_nonneg_left hdist h.rate
  have h₁ := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (show -(ν.rate * (4 * S.L)) ≤ -ν.rate * 𝔖.D'.siteDist y x by linarith))
    (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans hcost
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
  exact h₁

/-- On the hole side use the product representative of the continued
configuration. The error in the product is bilinear, so the coefficient of
the previous constant tends to one with the size of this link. -/
theorem Ready.base_at_hole (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c)
    (hp : p ∈ P) (hn : 𝔗.IsNested 𝔖) (hx : x ∈ 𝔗.plusSites) (ho : x ∉ 𝔖.Y)
    (hstar : HoleStar 𝔖 n Y D p x) (hu : 𝔗.D.spacingAt x ≤ 𝔖.D.spacingAt x)
    (hτ : D.τ ≤ 1 / 8) (hs : cost ≤ 1 / 8) :
    unitNorm U.toConfig (movedForm (S.spacing 0) (D.field p) (D.base p).form)
      (𝔗.D.spacingAt x) x ≤ (1 + 192 * cost) * D.τ + cost := by
  have hx' := hn.plusSites_subset hx
  have ha := 𝔖.D.spacingAt_pos x
  have h₀ : S.spacing 0 ≤ 𝔖.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hf := h.field_at_hole hp hx' ho hstar
  have hb := h.inputs.plus p hp x hx'
  have hp₀ := (unitNorm_nonneg ha.le).trans hf
  have hp₁ := (unitNorm_nonneg ha.le).trans hb
  have hrem := (unitNorm_movedForm_sub_sub_le U.isGField_toConfig h₀ hf hb hs hτ).trans
    (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h₀ ha.le))
  set F := movedForm (S.spacing 0) (D.field p) (D.base p).form
  have ht := unitNorm_sub_le (U := U.toConfig) (x := x)
    (c := F - D.field p - (D.base p).form) (c' := -(D.base p).form) ha.le
  have hv := unitNorm_sub_le (U := U.toConfig) (x := x)
    (c := F - D.field p) (c' := -D.field p) ha.le
  rw [sub_neg_eq_add, sub_add_cancel, unitNorm_neg] at ht hv
  refine (unitNorm_mono_unit (𝔗.D.spacingAt_pos x).le hu).trans ?_
  linarith only [ht, hv, hf, hb, hrem]

end StageFrameData

namespace StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 𝔗 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y Y' : Finset (Site S.size)} {ν : FlowNumbers}
  {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P Pℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c c' : E → Config N S.size}
  {D T : StageFrameData G S E} {δ ϑ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "b₀" => Real.exp (ν.rate * (4 * S.L)) * stageFlowSize Cl (T.a + T.b)

variable (D T 𝔖 𝔗 hr hG ν U n Y Y' P Pℝ Cl Cfl cg Cβ c δ ϑ) in
/-- Tests for a consecutive pair in `lem:stage-frame`. The incoming
representative is prescribed on the stencil in the hole, where no bound
from the minimisation on the punctured support is available. -/
structure Follows : Prop where
  parent : ∀ p, (D.base p).config = T.config p
  base : ∀ p ∈ P, 𝔗.IsFlowBase hG ν (restrict 𝔗.X U) D.maps.centre D.τ (D.base p)
  form : ∀ p ∈ P, ∀ x ∈ 𝔗.plusSites, x ∈ 𝔖.Y →
    unitNorm U.toConfig (D.base p).form (𝔖.D.spacingAt x) x ≤ T.nextForm Cl Cfl
  star : ∀ p ∈ P, ∀ x ∈ 𝔗.plusSites, x ∉ 𝔖.Y → HoleStar 𝔖 n Y' T p x ∧
    ∀ μ y, dinf x y ≤ 1 → (D.base p).form μ y =
      movedForm (S.spacing 0) (T.field p) (T.base p).form μ y
  units : ∀ x ∈ 𝔗.plusSites, 𝔗.D.spacingAt x ≤ 𝔖.D.spacingAt x
  tau : T.τ ≤ 1 / 8
  cost : b₀ ≤ 1 / 8
  inside : T.nextForm Cl Cfl ≤ D.τ
  outside : (1 + 192 * b₀) * T.τ + b₀ ≤ D.τ
  gauge : ∀ p ∈ P, ∀ x ∈ 𝔗.Y, ‖((D.base p).gauge x : Mat) - 1‖ ≤ D.γ
  realGauge : ∀ p ∈ Pℝ, ∀ x ∈ 𝔗.Y, (D.base p).gauge x ∈ G.carrier
  mem : ∀ p ∈ P, ∀ b ∈ bondsIn 𝔗.X, D.inner p b.1 b.2 ∈ G.lieC ∧ D.outer p b.1 b.2 ∈ G.lieC
  cutoff : ∀ p ∈ P, ∀ b ∈ bondsIn 𝔗.X, (b.2 ∈ 𝔗.boundarySites n Y ∨
    b.2 + unit _ b.1 ∈ 𝔗.boundarySites n Y) → D.inner p b.1 b.2 = 0
  rows : ∀ p ∈ P, 𝔗.IsLinkExponent G (D.exponent p) D.b
  nonneg : 0 ≤ D.b
  fields : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ D.a ∧
    (∀ p ∈ P, ∀ y ∈ 𝔗.plusSites, unitNorm U.toConfig (D.inner p) (𝔗.D.spacingAt y) y ≤ u) ∧
    ∀ p ∈ P, ∀ y ∈ 𝔗.boundarySites n Y, unitNorm ((restrict 𝔗.X U).extend 1).toConfig
      (D.outer p) (𝔗.D.spacingAt y) y ≤ v
  analytic : ∀ b ∈ bondsIn 𝔗.X, (AnalyticOnNhd ℂ (fun p ↦ D.inner p b.1 b.2) P ∧
    AnalyticOnNhd ℂ (fun p ↦ D.outer p b.1 b.2) P) ∧
    ∀ p ∈ Pℝ, D.inner p b.1 b.2 ∈ G.lie ∧ D.outer p b.1 b.2 ∈ G.lie
  analyticRows : ∀ i hi, ∀ b ∈ 𝔗.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔗.Y →
    AnalyticOnNhd ℂ (fun p ↦ D.exponent p i b.1 b.2) P ∧ ∀ p ∈ Pℝ, D.exponent p i b.1 b.2 ∈ G.lie
  link : ∃ ϑcol ϑf, 𝔗.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict 𝔗.X U) D.maps ∧
    ∀ p ∈ P, 𝔗.HasStageRestriction n Y hr hG ν ϑf ϑ δ U (D.argument p) (c p) (D.transform p)
  small : 0 ≤ D.τ ∧ D.τ ≤ δ ∧ D.a + D.b ≤ δ ∧ D.γ ≤ 1
  collar : 𝔗.D'.HasCollar 𝔗.Y
  reference : IsReferenceField 𝔗 hG D.maps.refConst (restrict 𝔗.X U)
  refSize : 0 ≤ D.maps.refConst ∧ D.maps.refConst ≤ δ
  centre : 0 ≤ D.maps.centre.bound ∧ D.maps.centre.radius ≤ stageLinkRadius hr hG S.L ∧
    D.maps.centre.bound * D.maps.centre.radius ≤ stageLinkRadius hr hG S.L

end StageFrameData

namespace Label.AreSmallOld

open StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {ν : FlowNumbers}
  {Cl Cfl cg ϑ : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {c : ℕ → E → Config N C.size} {W₂ : E → Config N C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X

/-- Downward induction starting with `exists_lastStageReady`. The same
threshold works at every step. The conclusion retains the input estimates
and gives the output configurations of all the links. -/
theorem exists_ready_run {L : StageFrameData G C.toScales E}
    {I : ℕ → StageFrameData G C.toScales E → Prop} (hI : I P.depth L)
    (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl) (hϑ : 0 < ϑ)
    (hN : L.Ready (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
      Q Qℝ Cl Cfl cg Cβ (c P.depth))
    (hlast : ∀ p ∈ Q, (L.base p).config = W₂ p) :
    ∃ δ > (0 : ℝ), δ ≤ ϑ ∧
      ((∀ m < P.depth, ∀ T : StageFrameData G C.toScales E, I (m + 1) T →
        T.Ready (Rₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ (m + 1))
          Q Qℝ Cl Cfl cg Cβ (c (m + 1)) →
        ∃ D : StageFrameData G C.toScales E, I m D ∧
          Follows 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Rₘ (m + 1)) (Rₘ m) n (Yₘ m)
            (Yₘ (m + 1)) ν U Q Qℝ Cl Cfl cg Cβ (c m) D T δ ϑ) →
      ∃ D, h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ D ∧
        D P.depth = L ∧ ∀ m ≤ P.depth, I m (D m) ∧
          (D m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG
          ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ (c m)) := by
  obtain ⟨δ, hδ, hδϑ, H⟩ := Ready.exists_ready_step 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L hl hf hϑ
  refine ⟨δ, hδ, hδϑ, fun step ↦ ?_⟩
  refine exists_stageFrameRun (I := fun m D ↦ I m D ∧ D.Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG
    ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ (c m)) ⟨hI, hN⟩ hN.state hlast ?_
  intro m hm T ⟨hiT, hT⟩ _
  obtain ⟨D, hiD, hd⟩ := step m hm T hiT hT
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  obtain ⟨u, v, hu, hv, huv, hi, ho⟩ := hd.fields
  obtain ⟨_, _, hM, hres⟩ := hd.link
  obtain ⟨hτ, hτδ, hs, hγ⟩ := hd.small
  have hready : D.Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m) := by
    refine H rfl hT hn hd.parent hd.base
      (fun p hp x hx hy ↦ (hd.form p hp x hx hy).trans hd.inside) ?_
      (fun x hx _ ↦ hd.units x hx) hd.gauge hd.realGauge hd.mem hd.cutoff hd.rows
      hd.nonneg hu hv huv hi ho hd.analytic hd.analyticRows hM hres hτ hτδ hs hγ
      hd.collar hd.reference hd.refSize.1 hd.refSize.2 hd.centre.1 hd.centre.2.1 hd.centre.2.2
    intro p hp x hx hx'
    obtain ⟨hstar, he⟩ := hd.star p hp x hx hx'
    rw [unitNorm_congr_form he]
    exact (hT.base_at_hole hp hn hx hx' hstar (hd.units x hx) hd.tau hd.cost).trans hd.outside
  exact ⟨D, ⟨hiD, hready⟩, hready, fun p _ ↦ hd.parent p⟩

end Label.AreSmallOld


/-- Core `lem:stage-frame` (d) on the coordinate discs. The additional
charge is at most `N K r_⋄` and tends to zero uniformly in the order.
Setting `ρ = 0` recovers the real bound. -/
theorem AdmissibleConstants.eventually_stage_disc_sum_le (a : AdmissibleConstants)
    {L : ℕ} (hL : 1 < L) {K δ ε : ℝ} (B : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ h N, h + N = n → N = S.depth a ĝ n →
      ∀ ρ ≤ √(ĝ n), ∀ s : ℕ → ℝ, (∀ m < N, s m ≤ K * (a.opThreshold ĝ (h + m) + ρ) +
        B * Real.exp (-(δ * (S.L * (S.M : ℝ) * S.R (h + 1)))) +
        B * Real.exp (-(δ * (S.M * (S.R n : ℝ))))) →
      (∑ m ∈ range (N + 1), s m) ≤ s N + N * ((K + 2) *
        (⨆ i : Set.Icc h n, a.opThreshold ĝ i) + K * ρ) ∧
      (∑ m ∈ range (N + 1), s m) ≤ s N + ε := by
  have hsmall : ∀ᶠ x : ℝ in atTop, K * (x * Real.exp (-(1 / 4) * x)) ≤ ε / 2 := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 4)
      (by norm_num)).const_mul K
    simp only [Real.rpow_one, mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  filter_upwards [a.eventually_stage_size_sum_le hL B hK hδ (half_pos hε),
    a.eventually_mul_depth_le_rpow hL 1 one_pos, a.eventually_forall_log_ref hsmall]
    with γ H hdepth hx S ĝ hS hg hL' n hn h N he hN ρ hρ s hs
  have hd := hdepth hS hg hL' n hn
  rw [Real.rpow_one, one_mul, ← hN] at hd
  have hcost : (N : ℝ) * (K * ρ) ≤ ε / 2 := by
    refine le_trans (b := (N : ℝ) * (K * √(ĝ n))) (by gcongr) ?_
    rw [sqrt_eq_exp_log_zpow (hS.ref_pos hn), mul_left_comm]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le) hK) (hx hS hg n hn)
  let t := fun m ↦ if m = N then s m else s m - K * ρ
  obtain ⟨h₁, h₂⟩ := H hS hg hL' n hn h N he hN t (fun m hm ↦ by
    rw [show t m = s m - K * ρ from ite_eq_right hm.ne]
    linarith only [hs m hm])
  have hsum : ∑ m ∈ range (N + 1), t m = (∑ m ∈ range (N + 1), s m) - N * (K * ρ) := by
    rw [sum_range_succ, sum_range_succ, sum_congr rfl
      (g := fun m ↦ s m - K * ρ) (fun m hm ↦ ite_eq_right (mem_range.1 hm).ne),
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, show t N = s N from ite_eq_left rfl]
    ring
  rw [hsum, show t N = s N from ite_eq_left rfl] at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂, hcost]⟩


namespace Label.AreSmallOld

open StageFrameData

variable {N : ℕ} {G : GaugeGroup N} {E : Type}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {hX : X ∈ 𝒳}
  {m : ℕ} {T : StageFrameData G C.toScales E} {p : E} {x : Site C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 𝔟 hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ P X

/-- One step of erosion puts the entire stencil of every child test site
outside the parent's outer strip. The remaining test is at order zero only. -/
theorem holeStar_of_zero (hm : m < P.depth) (hx : x ∈ (Rₘ m).plusSites)
    (hz : ∀ μ (y : Site C.size), dinf x y ≤ 1 → (μ, y) ∈ bondsIn (Rₘ (m + 1)).Y →
      T.exponent p 0 μ (y.cast C.cellNum_zero.symm) = 0) :
    HoleStar (Rₘ (m + 1)) n (Yₘ (m + 1)) T p x := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hw' : w ∈ Yₘ m := (mem_sdiff.1 hw).1
  have hside := 𝔟.sq_mul_le_pi_side hL (Nat.zero_le C.k)
  rw [CubeSystem.pi_side, pow_zero, mul_one, mul_one] at hside
  have hr : 6 * C.L ^ 𝔟.eMc * C.L ^ n + 3 ≤ ((C.pi n ℓ.ord_le).side * 1) := by
    rw [mul_one, CubeSystem.pi_side]
    have := pow_pos C.L_pos 𝔟.eMc
    have hM : 6 * C.L ^ 𝔟.eMc + 3 ≤ C.M := by omega
    have h₁ := Nat.mul_le_mul_right (C.L ^ n) hM
    rw [add_mul] at h₁
    have := pow_pos C.L_pos n
    omega
  have hy {y} (hd : dinf y x ≤ 2) :
      y ∈ (Rₘ (m + 1)).X ∧ y ∉ (Rₘ (m + 1)).boundarySites n (Yₘ (m + 1)) := by
    have hin (v) (hv : dinf v y ≤ 6 * C.L ^ 𝔟.eMc * C.L ^ n) : v ∈ Yₘ (m + 1) := by
      refine enlargeSites_stageFrameDomain_subset (by omega : m ≤ P.depth + 1)
        ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw', ?_⟩))
      have hvw := dinf_triangle v y w
      have := dinf_triangle y x w
      omega
    refine ⟨(C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (hin y (by simp)), fun hb ↦ ?_⟩
    obtain ⟨z, hz, hd'⟩ := mem_siteNbhd.1 (mem_inter.1 hb).2
    exact (mem_compl.1 hz) (hin z ((dinf_comm z y).trans_le hd'))
  intro μ y hd
  rw [dinf_comm] at hd
  have h₁ := hy (hd.trans (by decide))
  have h₂ := hy ((dinf_triangle (y + unit _ μ) y x).trans (add_le_add (dinf_add_unit y μ) hd))
  refine ⟨mem_bondsIn.2 ⟨h₁.1, h₂.1⟩, fun hb ↦ ⟨?_, hz μ y ((dinf_comm x y).trans_le hd) hb⟩⟩
  exact fun h ↦ (Scales.mem_bondsMeeting_zero_cast_iff.1 h).elim h₁.2 h₂.2

/-- The comparison of the units also holds on the collar outside the support. -/
theorem stageFrame_unit_le (x : Site C.size) :
    (Rₘ m).D.spacingAt x ≤ (Rₘ (m + 1)).D.spacingAt x :=
  DomainSeq.spacingAt_le_of_Ω_subset ((h𝒳 X hX).stageΩ_mono (Nat.le_succ m)) x

end Label.AreSmallOld


end CoreLean.WilsonLoop

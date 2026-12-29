module

public import CoreLean.WilsonLoop.Core.StageFrameReadyBase
public import CoreLean.WilsonLoop.Core.StageFrameReadyGauge

/-!
# Passing from the preceding link to the input tests for a stage

## Main statements

`Ready.exists_ready_step` gives a single smallness threshold for the new
reference, base, fields and rows. It uses the continuation from the preceding
link on the whole enlarged domain.

## Implementation notes

The two fields are estimated on different sets. Only the base estimate on
the extra sites next to the common hole is needed in addition to the estimate
on the preceding support. The gauge budget is tested at the uniform threshold.

## References

Core `lem:stage-frame` (a)–(d), `eq:link-smallness`, `eq:base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StageFrameData

open LocalisedSetting SupportField AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Cl Cfl ϑ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- One threshold for `eq:link-smallness` and the real regularity required after
the link. It is independent of the number of stages. -/
theorem exists_stageThreshold (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl) (hϑ : 0 < ϑ) :
    ∃ δ > (0 : ℝ), δ ≤ ϑ ∧ ∀ {t τ s : ℝ}, t ≤ δ → τ ≤ δ → s ≤ δ →
      t + 20 * (τ + Cfl * stageFlowSize Cl s) ≤ stageLinkRadius hr hG L := by
  obtain ⟨δ, hδ, he⟩ := exists_pos_forall_mul_le
    [(1, ϑ), (1 + 20 * (1 + Cfl * (2 + 2 * Cl)), stageLinkRadius hr hG L)]
    (by simp [hϑ, stageLinkRadius_pos])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, one_mul] at he
  refine ⟨δ, hδ, he.1, fun {t τ s} ht hτ hs ↦ ?_⟩
  refine le_trans ?_ he.2
  unfold stageFlowSize
  calc _ ≤ δ + 20 * (δ + Cfl * ((2 + 2 * Cl) * δ)) := by gcongr
       _ = _ := by ring

/-- Input of the downward induction in `lem:stage-frame`. Use the base from
`State.exists_nestedBase` and the restriction from `exists_hasStageRestriction`.
In the one-site thickening lying outside the old support we require the
corresponding form bound explicitly. The analytic and real tests below
concern only the new fields and rows. -/
theorem Ready.exists_ready_step (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    (hl : 0 ≤ Cl) (hf : 0 ≤ Cfl) (hϑ : 0 < ϑ) :
    ∃ δ > (0 : ℝ), δ ≤ ϑ ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
        {𝔖 𝔗 : LocalisedSetting he R he' R'} {n : ℕ} {Y Y' : Finset (Site S.size)}
        {ν : FlowNumbers} {U : GField G S.size} {E : Type} [NormedAddCommGroup E]
        [NormedSpace ℂ E] {P Pℝ : Set E} {cg : ℝ} {Cβ : ℝ → ℝ}
        {c c' : E → Config N S.size} {D T : StageFrameData G S E},
      T.Ready 𝔖 hr hG ν U n Y' P Pℝ Cl Cfl cg Cβ c' → 𝔗.IsNested 𝔖 →
      (∀ p, (D.base p).config = T.config p) →
      (∀ p ∈ P, 𝔗.IsFlowBase hG ν (restrict 𝔗.X U) D.maps.centre D.τ (D.base p)) →
      (∀ p ∈ P, ∀ x ∈ 𝔗.plusSites, x ∈ 𝔖.Y →
        unitNorm U.toConfig (D.base p).form (𝔖.D.spacingAt x) x ≤ D.τ) →
      (∀ p ∈ P, ∀ x ∈ 𝔗.plusSites, x ∉ 𝔖.Y →
        unitNorm U.toConfig (D.base p).form (𝔗.D.spacingAt x) x ≤ D.τ) →
      (∀ x ∈ 𝔗.plusSites, x ∈ 𝔖.Y → 𝔗.D.spacingAt x ≤ 𝔖.D.spacingAt x) →
      (∀ p ∈ P, ∀ x ∈ 𝔗.Y, ‖((D.base p).gauge x : Mat) - 1‖ ≤ D.γ) →
      (∀ p ∈ Pℝ, ∀ x ∈ 𝔗.Y, (D.base p).gauge x ∈ G.carrier) →
      (∀ p ∈ P, ∀ b ∈ bondsIn 𝔗.X, D.inner p b.1 b.2 ∈ G.lieC ∧ D.outer p b.1 b.2 ∈ G.lieC) →
      (∀ p ∈ P, ∀ b ∈ bondsIn 𝔗.X, (b.2 ∈ 𝔗.boundarySites n Y ∨
        b.2 + unit _ b.1 ∈ 𝔗.boundarySites n Y) → D.inner p b.1 b.2 = 0) →
      (∀ p ∈ P, 𝔗.IsSmallLinkArgument n Y (D.argument p)) →
      (∀ p ∈ P, 𝔗.IsLinkExponent G (D.exponent p) D.b) → 0 ≤ D.b →
      ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u + v ≤ D.a →
      (∀ p ∈ P, ∀ y ∈ 𝔗.plusSites, unitNorm U.toConfig (D.inner p) (𝔗.D.spacingAt y) y ≤ u) →
      (∀ p ∈ P, ∀ y ∈ 𝔗.boundarySites n Y, unitNorm ((restrict 𝔗.X U).extend 1).toConfig
        (D.outer p) (𝔗.D.spacingAt y) y ≤ v) →
      (∀ b ∈ bondsIn 𝔗.X, (AnalyticOnNhd ℂ (fun p ↦ D.inner p b.1 b.2) P ∧
        AnalyticOnNhd ℂ (fun p ↦ D.outer p b.1 b.2) P) ∧
        ∀ p ∈ Pℝ, D.inner p b.1 b.2 ∈ G.lie ∧ D.outer p b.1 b.2 ∈ G.lie) →
      (∀ i hi, ∀ b ∈ 𝔗.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔗.Y →
        AnalyticOnNhd ℂ (fun p ↦ D.exponent p i b.1 b.2) P ∧
        ∀ p ∈ Pℝ, D.exponent p i b.1 b.2 ∈ G.lie) →
      ∀ {ϑcol ϑf : ℝ}, 𝔗.AreLinkMaps n Y hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict 𝔗.X U) D.maps →
      (∀ p ∈ P, 𝔗.HasStageRestriction n Y hr hG ν ϑf ϑ δ U (D.argument p) (c p)
        (D.transform p)) →
      0 ≤ D.τ → D.τ ≤ δ → D.a + D.b ≤ δ → D.γ ≤ 1 →
      𝔗.D'.HasCollar 𝔗.Y → IsReferenceField 𝔗 hG D.maps.refConst (restrict 𝔗.X U) →
      0 ≤ D.maps.refConst → D.maps.refConst ≤ δ → 0 ≤ D.maps.centre.bound →
      D.maps.centre.radius ≤ stageLinkRadius hr hG L →
      D.maps.centre.bound * D.maps.centre.radius ≤ stageLinkRadius hr hG L →
      D.Ready 𝔗 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c := by
  obtain ⟨δ, hδ, hδϑ, H⟩ := exists_stageThreshold hr hG L hl hf hϑ
  refine ⟨δ, hδ, hδϑ, ?_⟩
  intro S hSL e e' R R' he he' _ _ 𝔖 𝔗 n Y Y' ν U E _ _ P Pℝ cg Cβ c c' D T h hn
    heq hbase hplus hhole hunit hg hgr hmem hcut hsm hrows hb u v hu hv huv hi ho ha ha'
    ϑcol ϑf hM hres hτ hτδ hsδ hγ hcol hU ht htδ hB hr' hBr
  subst L
  obtain ⟨han, hre⟩ := h.config_on_X
  have hd := h.rate
  refine {
    inputs := ?_
    link := ⟨ϑcol, ϑf, ϑ, hM, hτδ.trans hδϑ, hsδ.trans hδϑ, ?_⟩
    base_nonneg := hτ
    size_nonneg := add_nonneg ((add_nonneg hu hv).trans huv) hb
    gauge_le := hγ
    rate := hd
    link_nonneg := hl
    flow_nonneg := hf
    volume := h.volume
    width := h.width
    collar := hcol
    reference := hU
    ref_nonneg := ht
    vac_nonneg := h.vac_nonneg
    vac_le := h.vac_le
    bound_nonneg := hB
    radius := hr'
    bound := hBr
    small := H htδ hτδ hsδ }
  · refine { h.inputs.toHasRealPoints with
      base := hbase
      plus := ?_
      gauge := hg
      inner := fun p hp b h' ↦ (hmem p hp b h').1
      outer := fun p hp b h' ↦ (hmem p hp b h').2
      cutoff := hcut
      rows := hrows
      nonneg := hb
      fields := ?_
      isSmall := hsm
      analytic := ?_
      real_config := ?_
      real_gauge := hgr
      real_fields := fun p hp b h' ↦ (ha b h').2 p hp
      real_rows := fun p hp i hi b h' hy ↦ (ha' i hi b h' hy).2 p hp }
    · intro p hp x hx
      by_cases hy : x ∈ 𝔖.Y
      · exact (unitNorm_mono_unit (𝔗.D.spacingAt_pos x).le (hunit x hx hy)).trans
          (hplus p hp x hx hy)
      exact hhole p hp x hx hy
    · intro p hp x _
      refine (add_le_add (weightedUnitNorm_le_of_unitNorm_le hd hu ?_ x)
        ((unitNormOn_le_iff hv).2 ?_)).trans huv
      · intro y hy
        rw [𝔗.unitNorm_congr_of_mem_plusSites (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hy]
        exact hi p hp y hy
      intro y hy
      exact (mul_le_of_le_one_left (unitNorm_nonneg (𝔗.D.spacingAt_pos y).le)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd)
          (𝔗.D'.siteDist_nonneg x y)))).trans (ho p hp y hy)
    · intro p hp
      refine ⟨?_, fun _ _ ↦ analyticAt_const, fun b h' ↦ (ha b h').1.1 p hp,
        fun b h' ↦ (ha b h').1.2 p hp, fun i hi b h' hy ↦ (ha' i hi b h' hy).1 p hp⟩
      intro b hb
      change AnalyticAt ℂ (fun q ↦ ((D.base q).config b.1 b.2 : Mat)) p
      simp_rw [heq]
      exact han b (bondsIn_mono hn.X_subset_X hb) p hp
    · intro p hp b hb
      rw [heq]
      exact hre p hp b (bondsIn_mono hn.X_subset_X hb)
  intro p hp
  obtain ⟨Z, g, w, V, η, hk, hZ, hw, hη, hη', hv, hc⟩ := (hres p hp).exists_centre
  exact ⟨Z, g, w, V, η, hk, hZ, hw, hη, (add_le_add_left hsδ η).trans hη', hv, hc⟩

end CoreLean.WilsonLoop.StageFrameData

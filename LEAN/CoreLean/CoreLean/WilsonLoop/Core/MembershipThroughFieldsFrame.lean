module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.FrameBaseAtLink
public import CoreLean.WilsonLoop.Core.MembershipThroughFieldsProduct

/-!
# The restricted frame at a level of the first kind

## Main statements

* `LocalisedSetting.IsFrameBase.hasBaseGauges` uses the common field of
  the restriction in the estimates for the minimiser and the current.
* `ThroughFormation.Geometry.frame_of_productAt` combines the three
  applications of `lem:frame-base` with the local product estimates.

## Implementation notes

The field given by the frame lemma can depend on the target setting. On
the ambient set of that setting it agrees with the common field by uniqueness
of the small logarithm. The first condition is used on the whole enlargement,
including the hole. Only the third condition is restricted to the domain.

## References

Core `prop:membership-through`, "The other conditions", `lem:frame-base`,
`eq:through-field`, `def:chain-base`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks SupportField Transports

variable {N : ℕ} {G : GaugeGroup N} {ν : FlowNumbers}
  {C : CubeSystem} {𝔟 : BoundaryParams C G}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LocalisedSetting

variable {S : Scales} {e e' R R' f f' T T' : ℕ} [NeZero T']
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
  {𝔖 : LocalisedSetting he R he' R'} {𝔖₂ : LocalisedSetting hf T hf' T'}
  {U : GField G S.size} {σ : ℝ}

omit [NeZero T'] in
/-- Translate the third condition from physical to lattice distance. -/
theorem isFormBoundAt_of_isTwoUnitBoundAt {F : Form1 N S.size} {x : Site S.size}
    (h : IsTwoUnitBoundAt S U.toConfig F (𝔖₂.D.spacingAt x) (𝔖₂.D'.spacingAt x)
      ((1 + ν.βd) / 2) x σ) : 𝔖₂.IsFormBoundAt ν.βd U.toConfig F x x σ := by
  refine ⟨h.unitNorm_le, fun z _ γ hγ hz ↦ ?_⟩
  have hsp := S.spacing_zero_mul_div_spacing (d1 x z) (𝔖₂.D'.toDomSeq.sc x)
  have h₀ := S.spacing_pos (𝔖₂.D'.toDomSeq.sc x)
  have hz' : (d1 x z : ℝ) / S.L ^ 𝔖₂.D'.toDomSeq.sc x ≤ 1 :=
    (div_le_one (pow_pos (Nat.cast_pos.2 S.L_pos) _)).2 (by exact_mod_cast hz)
  have := h.gradIncrement_le z γ hγ ((div_le_one h₀).1 (hsp.trans_le hz'))
  rwa [DomainSeq.spacingAt, DomainSeq.spacingAt, hsp] at this

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ϑ K t τ₀ τ : ℝ} {Z : MinimiserCentre G S} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {A Aℝ : Set E}
  {W : E → Config N S.size} {B F : E → Form1 N S.size}

/-- **The current and the gauges of the restricted frame.** The field `B`
of the frame lemma need only agree with `F` on bonds of the enlargement
and the bonds starting within two steps of the domain.
The two estimates on `F` use the later units. -/
theorem IsFrameBase.hasBaseGauges {g : E → Site S.size → GLN}
    (h : IsFrameBase 𝔖₂ 𝔖 hG ν ϑ K U t Z τ₀ A W B g)
    (hZ : 𝔖₂.IsReferenceCentre hr hG ν (restrict 𝔖₂.X U) Z)
    (hY : 𝔖₂.D'.ContainsLayerBlocks 𝔖₂.Y)
    (hg : ∀ p ∈ Aℝ, ∀ x ∈ 𝔖₂.Y, 𝔖₂.D'.centreGauge (g p)⁻¹ x ∈ G.carrier)
    (hK : 1 ≤ K) (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hϑ : σ ≤ ϑ) (hτ : K * (t + σ) ≤ τ)
    (heq : ∀ p ∈ A, ∀ x ∈ 𝔖₂.X, ∀ μ,
      x + unit _ μ ∈ 𝔖₂.X ∨ x ∈ siteNbhd 𝔖₂.Y 2 → B p μ x = F p μ x)
    (hu : ∀ p ∈ A, ∀ x ∈ 𝔖₂.X, unitNorm U.toConfig (F p) (𝔖₂.D.spacingAt x) x ≤ σ)
    (hf : ∀ p ∈ A, ∀ x ∈ 𝔖₂.Y, 𝔖₂.IsFormBoundAt ν.βd U.toConfig (F p) x x σ) :
    𝔖₂.HasBaseGauges hr hG ν A Aℝ U F τ := by
  refine ⟨Z, fun p ↦ 𝔖₂.D'.centreGauge (g p)⁻¹, hZ, h.analyticOnNhd_gauge, hg, fun p hp ↦ ?_⟩
  have hp₁ (x) (hx : x ∈ 𝔖₂.plusSites) : unitNorm U.toConfig (B p) (𝔖₂.D.spacingAt x) x ≤ σ := by
    refine (unitNorm_congr_form (c' := F p) ?_).trans_le (hu p hp x (𝔖₂.plusSites_subset_X hx))
    intro μ z hz
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
    have hd : dinf z y ≤ 2 := (dinf_triangle z x y).trans (by rw [dinf_comm z x]; omega)
    refine heq p hp z (𝔖₂.unitCube_subset y hy ?_) μ (.inr (mem_siteNbhd.2 ⟨y, hy, hd⟩))
    rw [DomainSeq.mem_unitCube]
    have := pow_pos S.L_pos (𝔖₂.D.toDomSeq.sc y)
    omega
  have hle := ((le_add_of_nonneg_left ht).trans
    (le_mul_of_one_le_left (add_nonneg ht hσ) hK)).trans hτ
  have hU := eqOnBondsIn_toConfig_extend_restrict 𝔖₂.X U 1
  have hb := h.isFlowBase p hp
  have hB := hb.isBaseRep.congr hU (.refl _ _)
  have hw : EqOnBondsIn 𝔖₂.X (W p) (expMul (S.spacing 0 : ℂ) (F p) U.toConfig) := by
    intro c hc
    exact (hB.eq c hc).trans (by
      change expMul _ (B p) _ _ _ = _
      rw [expMul, expMul, heq p hp c.2 (mem_bondsIn.1 hc).1 c.1 (.inl (mem_bondsIn.1 hc).2)])
  have hbase : IsBaseRep 𝔖₂ hG ν.βd τ U.toConfig (F p) (W p) := by
    refine ⟨hw, ?_, fun x hx ↦ ((hf p hp x hx).1).trans hle,
      fun x hx ↦ (h.current_le p hp σ hϑ hp₁ x hx).trans hτ,
      fun x hx ↦ ((hf p hp x hx).mono hle).2⟩
    intro c hc
    rw [← heq p hp c.2 (mem_bondsIn.1 hc).1 c.1 (.inl (mem_bondsIn.1 hc).2)]
    exact hB.form_mem c hc
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · exact (h.norm_gauge_sub_one_le_of_unitNorm_le hp
      (fun z hz ↦ hp₁ z (𝔖₂.Y_subset_plusSites hz)) hx).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (zero_le_one.trans hK)).trans hτ)
  · have h' := hb.congr hY hw
    exact { h' with isBaseRep := hbase.congr hU.symm hw }

end LocalisedSetting

namespace ThroughFormation.Geometry

variable {R : ℕ} {T : ThroughFormation} {D : T.Geometry 𝔟 R} {s r : Fin (R + 1)}

local notation "Setting" => LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27

/-- The extra sites of all three settings lie in the later domain. Their
given units are at most the new unit there, including inside the hole. -/
theorem setting_subset_and_unit_le {𝔖 : Setting} (h : (D.level r).IsSetting D.large 𝔖) :
    𝔖.X ⊆ (D.level r).Y ∧ ∀ x, 𝔖.D.spacingAt x ≤ D.units r x := by
  have h₃ := (D.level r).collars.third
  have h₂ := ((C.pi (T.n r) (D.level r).term.ord_le).enlargeSites_mono 1
    (D.level r).collars.subset₂₃).trans h₃
  rcases h with rfl | rfl | rfl
  · exact ⟨h₃, fun _ ↦ le_rfl⟩
  · refine ⟨h₂, fun x ↦ ?_⟩
    rw [Label.AreSmallOld.secondSetting_D]
    exact DomainSeq.spacingAt_le_of_Ω_subset Label.chainOldΩ_subset_chainNewΩ x
  · exact ⟨((C.pi (T.n r) (D.level r).term.ord_le).enlargeSites_mono 1
      (D.level r).collars.subset₁₂).trans h₂, fun x ↦
      C.spacing_monotone ((D.level r).o_le_m D.large x)⟩

local notation "Source" =>
  Label.AreSmallOld.thirdSetting (Level.smallOld (D.level s)) 𝔟 D.large (Level.Y₁ (D.level s))

/-- No site of the later domain is in the hole at a level of the first kind. -/
theorem subset_thirdSetting_of_first (hs : s < r) (h : ¬ T.second s.val) :
    (D.level r).Y ⊆ (Source).Y := by
  intro x hx
  refine mem_sdiff.2 ⟨D.Y_subset_Y₁ hs hx, fun h₀ ↦ h ((D.kind s).2
    ⟨x, mem_inter.2 ⟨D.Y_subset_X hs hx, ?_⟩⟩)⟩
  exact mem_siteNbhd.2 ⟨x, h₀, by simp [dinf_self]⟩

variable [NeZero N] [CompactSpace G.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : GField G C.size} {A Aℝ : Set E} {F : E → Form1 N C.size}
  {I : E → FlowArgument N C.toScales} {y : FlowArgument N C.toScales → Form1 N C.size}
  {ϑ K t τ₀ τ σ : ℝ}

local notation "W" =>
  fun p ↦ expMul (C.spacing 0 : ℂ) (y (I p)) (FlowBase.config (FlowArgument.toFlowBase (I p)))

omit [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- Uniqueness of the small logarithm on the bonds of the later domain. -/
private theorem eq_frame_field (hs : s < r) (h : ¬ T.second s.val) {B : E → Form1 N C.size}
    (hB : ∀ p ∈ A, IsBaseRep (Source) 𝔟.hG ν.βd τ₀ U.toConfig (B p) (W p))
    (hw : ∀ p ∈ A, EqOnBondsIn (D.level r).Y (W p)
      (expMul (C.spacing 0 : ℂ) (F p) U.toConfig))
    (hu : ∀ p ∈ A, ∀ x ∈ (D.level r).Y, unitNorm U.toConfig (F p) (D.units r x) x ≤ σ)
    (hτ : τ₀ ≤ 1 / 2) (hσ : σ ≤ 1 / 2) :
    ∀ p ∈ A, EqOnBondsIn (D.level r).Y (B p) (F p) := by
  intro p hp c hc
  obtain ⟨μ, x⟩ := c
  have hx := (mem_bondsIn.1 hc).1
  have hx' := subset_thirdSetting_of_first hs h hx
  have hb := bondsIn_mono ((subset_thirdSetting_of_first hs h).trans (Source).Y_subset_X) hc
  have h₀ := (C.spacing_pos 0).le
  apply eq_of_expU_I_smul_eq (C.spacing_pos 0)
  · exact (mul_norm_le_unitNorm h₀ μ).trans ((unitNorm_mono_unit h₀
      (C.spacing_monotone (Nat.zero_le _))).trans (((hB p hp).unitNorm_le x hx').trans hτ))
  · exact (mul_norm_le_unitNorm h₀ μ).trans ((unitNorm_mono_unit h₀
      (C.spacing_monotone (Nat.zero_le _))).trans ((hu p hp x hx).trans hσ))
  · exact mul_right_cancel (((hB p hp).eq (μ, x) hb).symm.trans (hw p hp (μ, x) hc))

/-- **The field input of the first passage in Core `prop:membership-through`.**
Use the actual flow configuration of the third link. The first estimate is
taken on all of the later domain, even at sites of a setting's enlargement
outside its domain. The Hölder estimates are only required in each setting. -/
theorem frame_of_productAt {O : ∀ i, D.Operation E i} {P : PairSpaceParams N C G}
    {ρ : EvaluationRadii} {v K₀ : ℝ} {g : FlowArgument N C.toScales → Site C.size → GLN}
    (hs : s < r) (h : ¬ T.second s.val) (hA : Aℝ ⊆ A)
    (hw : ∀ p ∈ A, EqOnBondsIn (D.level r).Y (W p)
      (expMul (C.spacing 0 : ℂ) (F p) U.toConfig))
    (hr : ∀ p ∈ Aℝ, ∀ c ∈ bondsIn (D.level r).Y, W p c.1 c.2 ∈ G.carrier)
    (hfb : ∀ 𝔖, (D.level r).IsSetting D.large 𝔖 →
      ∃ Z, 𝔖.IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict 𝔖.X U) Z ∧
        𝔖.D'.ContainsLayerBlocks 𝔖.Y ∧
        𝔖.HasFrameBaseAtLink (Source) 𝔟.hr 𝔟.hG ν ϑ K U t Z τ₀ A Aℝ I y g)
    (hK : 1 ≤ K) (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hϑ : σ ≤ ϑ) (hτ : K * (t + σ) ≤ τ)
    (ht₀ : τ₀ ≤ 1 / 2) (hv : 0 ≤ v) (hn : StrictAnti fun s : Fin (R + 1) ↦ T.n s)
    (hm : ∀ j < r, (O j).Moves P ρ v K₀)
    (hfirst : ∀ p ∈ A, ∀ x ∈ (D.level r).Y, Nonempty (ProductAt O ρ v r U.toConfig
      (F p) (D.units r x) (C.spacing 0 / 2) ((1 + ν.βd) / 2) x σ))
    (hthird : ∀ p ∈ A, ∀ 𝔖, (D.level r).IsSetting D.large 𝔖 → ∀ x ∈ 𝔖.Y,
      Nonempty (ProductAt O ρ v r U.toConfig (F p) (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
        ((1 + ν.βd) / 2) x σ)) :
    D.Frame r ν A Aℝ U F τ := by
  have hu (p) (hp : p ∈ A) (x) (hx : x ∈ (D.level r).Y) :
      unitNorm U.toConfig (F p) (D.units r x) x ≤ σ := by
    obtain ⟨H⟩ := hfirst p hp x hx
    exact (H.condition_b hv hn hm).unitNorm_le
  have heq {B : E → Form1 N C.size}
      (hB : ∀ p ∈ A, IsBaseRep (Source) 𝔟.hG ν.βd τ₀ U.toConfig (B p) (W p))
      (p) (hp : p ∈ A) (c) (hc : c ∈ bondsIn (D.level r).Y) :=
    eq_frame_field hs h hB hw hu ht₀ (by
      obtain ⟨H⟩ := hfirst p hp c.2 (mem_bondsIn.1 hc).1
      linarith [H.small]) p hp c hc
  refine ⟨?_, ?_, fun 𝔖 hS ↦ ?_⟩
  · obtain ⟨_, _, _, hf⟩ := hfb _ (.inl rfl)
    obtain ⟨B, hB⟩ := hf.exists_form
    intro p hp c hc
    rw [← heq hB.isBaseRep p hp c hc]
    exact (hB.isBaseRep p hp).form_mem c
      (bondsIn_mono ((subset_thirdSetting_of_first hs h).trans (Source).Y_subset_X) hc)
  · intro p hp c hc
    rw [← hw p (hA hp) c hc]
    exact hr p hp c hc
  · obtain ⟨Z, hZ, hY, hlink⟩ := hfb 𝔖 hS
    obtain ⟨B, hB⟩ := hlink.exists_form
    obtain ⟨hX, ha⟩ := setting_subset_and_unit_le hS
    have hu' (p) (hp : p ∈ A) (x) (hx : x ∈ 𝔖.X) :=
      (unitNorm_mono_unit (𝔖.D.spacingAt_pos x).le (ha x)).trans (hu p hp x (hX hx))
    have hle := ((le_add_of_nonneg_left ht).trans
      (le_mul_of_one_le_left (add_nonneg ht hσ) hK)).trans hτ
    refine ⟨hB.hasBaseGauges hZ hY hlink.gauge_mem hK ht hσ hϑ hτ
      (fun p hp x hx μ hμ ↦ heq hB.isBaseRep p hp (μ, x) (mem_bondsIn.2 ⟨hX hx, ?_⟩)) hu' ?_,
      fun p hp x hx ↦ (hu' p hp x hx).trans hle⟩
    · rcases hμ with hμ | hμ
      · exact hX hμ
      have h₃ : 𝔖.Y ⊆ (D.level r).Y₃ := by
        rcases hS with rfl | rfl | rfl
        · exact Subset.rfl
        · exact sdiff_subset.trans (D.level r).collars.subset₂₃
        · exact sdiff_subset.trans ((D.level r).collars.subset₁₂.trans (D.level r).collars.subset₂₃)
      have hM : 3 ≤ C.M := by
        have := 𝔟.eMc_add_two_le
        exact (show 3 ≤ C.L by have := D.large; omega).trans (le_self_pow₀ C.L_pos (by omega))
      exact (D.level r).siteNbhd_subset (mem_siteNbhd_of_dinf_le
        (siteNbhd_mono h₃ le_rfl hμ) (dinf_self_add_unit x μ)
        (hM.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))))
    intro p hp x hx
    obtain ⟨H⟩ := hthird p hp 𝔖 hS x hx
    exact LocalisedSetting.isFormBoundAt_of_isTwoUnitBoundAt (H.condition_b hv hn hm)

end ThroughFormation.Geometry

end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.FrameBaseAtLink

/-!
# A link formed over a previous link

## Main statements

* `IsFrameBase.isFlowBase_of_isFormBoundAt` bounds the intermediate base by
  `K (t₂ + τ₂)` using the intermediate first and third conditions of `eq:base`.
* `exists_isFrameBase_over_frame` applies the lemma again at this bound.

## Implementation notes

As in the induction of `prop:membership-through`, the field bound is supplied separately.
The first condition is needed on the sites within one lattice step of the intermediate
domain for the current estimate (MathePhysics#84). The third is needed on the domain.

## References

Core `lem:frame-base`(iii) and the third remark following it, `eq:through-field`,
`prop:membership-through` ("The other conditions").
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SupportField SmallFieldBlocks RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

omit [CompactSpace G.carrier] in
/-- With first and third conditions at `τ₂`, the base in the intermediate setting has
constant `K (t₂ + τ₂)`, independently of the previous bound `τ` (Core `lem:frame-base`(iii)). -/
theorem IsFrameBase.isFlowBase_of_isFormBoundAt {S : Scales} {e e' R R' f f' T T' : ℕ}
    [NeZero T'] {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
    {𝔖 : LocalisedSetting he R he' R'} {𝔖₂ : LocalisedSetting hf T hf' T'}
    {hG : G.LieInput} {ν : FlowNumbers} {ϑ K : ℝ} {U : GField G S.size} {t₂ τ τ₂ : ℝ}
    {Z₂ : MinimiserCentre G S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Set E} {W : E → Config N S.size} {A : E → Form1 N S.size}
    {g : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsFrameBase 𝔖₂ 𝔖 hG ν ϑ K U t₂ Z₂ τ P W A g) (hK : 1 ≤ K) (ht : 0 ≤ t₂)
    (hτ : 0 ≤ τ₂) (hτϑ : τ₂ ≤ ϑ) {p : E} (hp : p ∈ P)
    (hplus : ∀ x ∈ 𝔖₂.plusSites, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂)
    (hform : ∀ x ∈ 𝔖₂.Y, 𝔖₂.IsFormBoundAt ν.βd U.toConfig (A p) x x τ₂) :
    𝔖₂.IsFlowBase hG ν (restrict 𝔖₂.X U) Z₂ (K * (t₂ + τ₂))
      ⟨W p, A p, 𝔖₂.D'.centreGauge (g p)⁻¹⟩ := by
  have hle := (le_add_of_nonneg_left ht).trans (le_mul_of_one_le_left (add_nonneg ht hτ) hK)
  have hU := eqOnBondsIn_toConfig_extend_restrict 𝔖₂.X U 1
  have hB := h.isFlowBase p hp
  have hW := hB.isBaseRep.congr hU (.refl _ _)
  refine { hB with isBaseRep := IsBaseRep.congr ?_ hU.symm (.refl _ _) }
  exact { hW with
    unitNorm_le := fun x hx ↦ (hform x hx).1.trans hle
    current_le := h.current_le p hp τ₂ hτϑ hplus
    gradIncrement_le := fun x hx ↦ ((hform x hx).mono hle).2 }

/-- **Core `lem:frame-base` applied again.** Given the first frame and the local field
estimates at `τ₂`, a flow over its configuration costs `t₂ + K (t₂ + τ₂) + K τ₂ + s`
in smallness. The new base constant omits the gauge term `K τ₂`. -/
theorem exists_isFrameBase_over_frame (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {ν : FlowNumbers} {B₃ Cfl : ℝ} (cg : ℝ),
      ν.IsFrameNumbers B₃ c → 0 ≤ Cfl →
      ∃ ϑfb Kfb : ℝ, 0 < ϑfb ∧ 1 ≤ Kfb ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e e' R R' f f' T T' d d' V V' : ℕ} [NeZero T'] [NeZero V']
        {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
        {hd : d ≤ S.mT} {hd' : d' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
        {𝔖₂ : LocalisedSetting hf T hf' T'} {𝔖₃ : LocalisedSetting hd V hd' V'}
        {U : GField G S.size} {t₂ t₃ : ℝ} {Z₂ Z₃ : MinimiserCentre G S},
      IsFrameSetting 𝔖₃ 𝔖₂ hr hG ν B₃ c U t₂ t₃ Z₂ Z₃ → t₃ ≤ ϑfb →
      ∀ {ϑ K τ τ₂ s ϑcol Cβ y g}, 1 ≤ K → 0 ≤ τ₂ → τ₂ ≤ ϑ → 0 ≤ s →
      K * (t₂ + τ₂) ≤ ϑcol → t₂ + K * (t₂ + τ₂) + K * τ₂ + s ≤ ϑfb →
      𝔖₂.IsCollarFlowMap hG ν ϑcol Cfl cg Cβ (restrict 𝔖₂.X U) Z₂ t₂ y g →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P sℝ : Set E},
      HasRealPoints N P sℝ → ∀ {W A g₁} {I : E → FlowArgument N S},
      IsFrameBase 𝔖₂ 𝔖 hG ν ϑ K U t₂ Z₂ τ P W A g₁ →
      (∀ p ∈ P, (I p).toFlowBase = ⟨W p, A p, 𝔖₂.D'.centreGauge (g₁ p)⁻¹⟩) →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.plusSites, unitNorm U.toConfig (A p) (𝔖₂.D.spacingAt x) x ≤ τ₂) →
      (∀ p ∈ P, ∀ x ∈ 𝔖₂.Y, 𝔖₂.IsFormBoundAt ν.βd U.toConfig (A p) x x τ₂) →
      s ≤ ϑcol →
      (∀ p ∈ P, 𝔖₂.IsFlowSource ν.rate s (restrict 𝔖₂.X U)
        (I p).move (I p).exponent) →
      (∀ p ∈ P, (I p).IsSmallOn 𝔖₂.X) → (∀ p ∈ P, 𝔖₂.IsHolomorphicAt I p) →
      (∀ p ∈ sℝ, ∀ b ∈ bondsIn 𝔖₂.X, (I p).config b.1 b.2 ∈ G.carrier) →
      (∀ p ∈ sℝ, ∀ x ∈ 𝔖₂.Y, (I p).gauge x ∈ G.carrier) →
      (∀ p ∈ sℝ, ∀ b ∈ bondsIn 𝔖₂.X, (I p).move b.1 b.2 ∈ G.lie) →
      (∀ p ∈ sℝ, ∀ i hi, ∀ b ∈ 𝔖₂.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖₂.Y →
        (I p).exponent i b.1 b.2 ∈ G.lie) →
      HasFrameBaseAtLink 𝔖₃ 𝔖₂ hr hG ν ϑfb Kfb U t₃ Z₃
        (Kfb * (t₂ + K * (t₂ + τ₂) + s)) P sℝ I y g := by
  obtain ⟨c, hc, H⟩ := exists_isFrameBase hr hG hGc L
  refine ⟨c, hc, fun {ν B₃ Cfl} cg hν hCfl ↦ ?_⟩
  obtain ⟨ϑfb, Kfb, hfb, hKfb, H⟩ := H cg hν hCfl
  refine ⟨ϑfb, Kfb, hfb, hKfb, ?_⟩
  intro S hS e e' R R' f f' T T' d d' V V' _ _ he he' hf hf' hd hd' 𝔖 𝔖₂ 𝔖₃ U t₂ t₃ Z₂ Z₃
    h ht₃ ϑ K τ τ₂ s ϑcol Cβ y g hK hτ hτϑ hs hcol hsmall hy E _ _ P sℝ hp W A g₁ I
    h₁ hI hplus hform hscol hsrc hsm hhol hW hg hA hE
  have ht := h.nonneg
  have hF : 𝔖₂.IsFlowFamily hG ν ϑcol (restrict 𝔖₂.X U) Z₂ (K * (t₂ + τ₂)) (K * τ₂) s P sℝ I :=
    { hp with
      isFlowArgument := fun p h ↦ ⟨by
          rw [hI p h]
          exact h₁.isFlowBase_of_isFormBoundAt hK ht hτ hτϑ h (hplus p h) (hform p h),
        { hsrc p h with norm_le := fun x hx ↦ ((hsrc p h).norm_le x hx).trans hscol }, hcol,
          hsm p h⟩
      unitNorm_form_le := fun p h x hx ↦ by
        rw [hI p h, 𝔖₂.unitNorm_congr_of_mem_plusSites
          (eqOnBondsIn_toConfig_extend_restrict _ U 1) _ _ hx]
        exact (hplus p h x hx).trans ((le_add_of_nonneg_left ht).trans
          (le_mul_of_one_le_left (add_nonneg ht hτ) hK))
      norm_gauge_sub_one_le := fun p h x hx ↦ by
        rw [hI p h]
        exact h₁.norm_gauge_sub_one_le_of_unitNorm_le h
          (fun z hz ↦ hplus p h z (𝔖₂.Y_subset_plusSites hz)) hx
      source_le := fun p h ↦ (hsrc p h).norm_le
      isHolomorphicAt := hhol
      config_mem := hW
      gauge_mem := hg
      move_mem := hA
      exponent_mem := hE }
  obtain ⟨⟨B, hB⟩, hm⟩ := H hS h ht₃ hy hF (by positivity) (by positivity) hs hsmall
  refine ⟨⟨B, hB⟩, fun p h' ↦ hB.gauge_mem p (hp.real_subset h') ?_, hm⟩
  exact fun x hx ↦ (hy.real _ _ (hF.isFlowArgument p (hp.real_subset h')) (hW p h') (hg p h')
    (hA p h') (hE p h')).1 x (h.isFiner.Y_subset hx)

end CoreLean.WilsonLoop.LocalisedSetting

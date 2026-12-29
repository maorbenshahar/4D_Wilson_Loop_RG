module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.CutSourceSizes
public import CoreLean.WilsonLoop.Core.MembershipThroughLinks
public import CoreLean.WilsonLoop.Core.ThirdPairBaseBounds

/-!
# Factors after a reset in a formation

## Main statements

* `Label.AreSmallOld.IsLinkChain.linkFactor` estimates the field of the third
  link in a finer unit, using the source estimate in `prop:chain-excess`.
* `Label.IsThirdPairOperation.exists_reset_linkFactor` gives the first factor
  after the last reset, with the gain on the later set.

## Implementation notes

The source estimate uses the supremum `𝔫₁` already available in `ChainExcess`.
The minimum of the refined estimates in `prop:membership-chain` is a separate issue.
The ball in the reset estimate has to belong to the later set only at the sites
where the unit norms are tested.

## References

Core `prop:membership-through`, `eq:nested-links`, `eq:nested-units`,
`eq:third-base-reset`, `prop:third-pair`, `lem:link-product`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U V : Config N S.size}
  {a b β p q : ℝ} {A : Form1 N S.size} {x : Site S.size}

/-- Increase the common constant of `eq:link-product`. -/
theorem IsLinkFactorAt.mono (h : IsLinkFactorAt S U A a b β x p) (hb : 0 ≤ b) (hp : p ≤ q) :
    IsLinkFactorAt S U A a b β x q :=
  ⟨h.toIsTwoUnitBoundAt.mono hb hp, fun z hz ↦ (h.near z hz).trans hp⟩

/-- Changing the ambient reference off the bonds issuing from the ball has no
effect on either condition of Core `eq:link-product`. -/
theorem IsLinkFactorAt.congr_config (h : IsLinkFactorAt S U A a b β x p) (hb : 0 ≤ b)
    (he : ∀ z, S.spacing 0 * d1 x z ≤ b → ∀ μ, U μ z = V μ z) :
    IsLinkFactorAt S V A a b β x p := by
  refine ⟨h.toIsTwoUnitBoundAt.congr hb
    (fun z hz μ ↦ ⟨he z hz μ, rfl, fun _ ↦ rfl⟩), fun z hz ↦ ?_⟩
  simpa only [unitNorm, gradU, Dfw, he z hz] using h.near z hz

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {hL : 28 ≤ C.L}

namespace AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {Λ₁ Λ₂ Λ₃ : LinkObjects N C.toScales G}

local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

local notation "𝔫ᶜ" => nearChainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z (LinkObjects.cutoff Λ₁)
  (LinkObjects.cutoff Λ₂) (LinkObjects.cutoff Λ₃) (LinkObjects.argument Λ₁)
  (LinkObjects.argument Λ₂) (LinkObjects.argument Λ₃)

local notation "V₁" =>
  GField.toConfig (SupportField.extend 1 (SupportField.restrict (LocalisedSetting.X 𝔖₁)
    (ChainCentre.base Z)))

/-- **One factor from the local sources**, Core `eq:nested-links`.
Any uniform estimate on the finer ball suffices. In particular the estimate
can use the minimum of the three bounds in `prop:chain-excess` at its centre. -/
theorem IsLinkChain.linkFactor_of_source
    (H : h𝒳.IsLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃)
    {x : Site C.size} (ha : 0 < a) (ha' : a ≤ ℓ.toDomainSeq.spacingAt x)
    (hb : 0 < b) (hb' : b ≤ (𝔖₁).D'.spacingAt x) (hba : b ≤ a)
    (hβ : 0 ≤ (1 + ν.βd) / 2)
    (hy : ∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ (𝔖₁).Y) {K m : ℝ}
    (hs : ∀ z ∈ (𝔖₁).Y, d1 z x ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc x →
      (𝔖₁).weightedUnitNorm ν.rate V₁ Λ₁.move z + (𝔖₁).dataNorm ν.rate Λ₁.exponent z ≤ K * m) :
    IsLinkFactorAt C.toScales Z.base.toConfig Λ₁.field a b ((1 + ν.βd) / 2) x
      ((C.L : ℝ) ^ 2 * (Cfl * K) *
        (a / ℓ.toDomainSeq.spacingAt x * m)) := by
  have hM : C.L ≤ 27 * C.L ^ C.eM := by
    have := 𝔫.toBoundaryParams.eMc_add_two_le
    exact (le_self_pow₀ C.L_pos (by omega : C.eM ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have key (z) (hz : C.spacing 0 * d1 x z ≤ b) := by
    have hd := (div_le_one (ℓ.toDomainSeq.spacingAt_pos x)).2 (hz.trans (hba.trans ha'))
    rw [spacing_mul_div_spacingAt] at hd
    have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    have hdist : d1 x z ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x := by
      exact_mod_cast (div_le_one (by positivity)).1 hd
    exact H.flow₁.nested_links (hy z hz) H.flowConst_nonneg
      (hs z (hy z hz) (by rw [d1_comm]; omega))
  have h := (key x (by simpa [d1_self] using hb.le)).linkFactor_of_near ℓ.toDomainSeq hM
    ha ha' hb hb' hba hβ le_rfl fun z hz ↦ (key z hz).unitNorm_le
  rw [show (C.L : ℝ) ^ 2 * (Cfl * K) *
      (a / ℓ.toDomainSeq.spacingAt x * m) = a / ℓ.toDomainSeq.spacingAt x *
        ((C.L : ℝ) ^ 2 * (Cfl * K * m)) by ring]
  refine h.congr_config hb.le fun z hz μ ↦ ?_
  refine SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1 (μ, z) ?_
  exact mem_bondsIn.2 ⟨(𝔖₁).Y_subset_X (hy z hz),
    (𝔖₁).unitCube_subset z (hy z hz) (by
      rw [DomainSeq.mem_unitCube]
      have := pow_pos C.L_pos ((𝔖₁).D.toDomSeq.sc z)
      exact (dinf_add_unit z μ).trans (by omega))⟩

/-- **One third link of Core `eq:through-product`.** At every site of the finer ball
inside `Y₁ ∖ 𝒲₂` use `chain_source_le` from the proof of `prop:chain-excess`.
The ball fits in the supremum defining `𝔫₁(x)`, so no shift of that supremum is needed.
The Hölder bound uses the flow estimate at the centre only. -/
theorem IsLinkChain.linkFactor
    (H : h𝒳.IsLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃)
    {x : Site C.size} (ha : 0 < a) (ha' : a ≤ ℓ.toDomainSeq.spacingAt x)
    (hb : 0 < b) (hb' : b ≤ (𝔖₁).D'.spacingAt x) (hba : b ≤ a)
    (hβ : 0 ≤ (1 + ν.βd) / 2)
    (hy : ∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ (𝔖₁).Y) :
    IsLinkFactorAt C.toScales Z.base.toConfig Λ₁.field a b ((1 + ν.βd) / 2) x
      ((C.L : ℝ) ^ 2 * (Cfl * chainSourceConst C.L ν.rate Cfl Cl) *
        (a / ℓ.toDomainSeq.spacingAt x * 𝔫ᶜ x)) := by
  have hC := chainSourceConst_nonneg (C := C) (ν := ν) H.flowConst_nonneg H.linkConst_nonneg
  have hf := (chain_source_le H.toAreChainLinks).2.2
  exact H.linkFactor_of_source ha ha' hb hb' hba hβ hy fun z hz hd ↦
    (hf z hz).trans (mul_le_mul_of_nonneg_left (chainSource_le_nearChainSource hz hd) hC)

end AreSmallOld

/-- **Reset factor of Core `eq:through-product`.** The centre is within
`(9M_c - 3)a_h` of the hole. The bound of `eq:third-base-reset` in the later
units applies throughout the ball, with the gain on the later set `X`.
The numbers are uniform in the operation and the later sequence. -/
theorem IsThirdPairOperation.exists_reset_linkFactor (N : ℕ) [NeZero N] :
    ∃ K > 0, ∃ ρ > 0,
    ∀ {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
      {hG : G.LieInput} {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
      {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {w : Site C.size → G.carrier}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      {D : ThirdPairData N C.toScales}
      (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
      (hL : 28 ≤ C.L), e ≤ ρ → ∀ {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ x, u x ∈ G.carrier) → ∀ {X : Finset (Site C.size)}
        {F : DomainSeq C.toScales C.eM C.eM_le_mT 27} {x : Site C.size} {a b : ℝ},
      X ⊆ (C.pi n ℓ.ord_le).unionSites Y →
      (∀ z ∈ X, F.spacingAt z ≤ (h.areSmallOld.chainOldSeq hL).spacingAt z) →
      x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        ((9 * C.L ^ eMc - 3) * C.L ^ P.oldOrder n) →
      (∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ X) →
      0 < b → b ≤ a → a ≤ F.spacingAt x →
      IsLinkFactorAt C.toScales (D.gaugeField.gauge u) (AdF1 u D.form) a b β x
        ((C.L : ℝ) ^ 2 * (K * (e * ℓ.unitGainOn P 𝒳 Y X F.spacingAt))) := by
  obtain ⟨K, hK, ρ, hρ, H⟩ := IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge N
  refine ⟨K, hK, ρ, hρ, ?_⟩
  intro G C n ℓ P 𝒳 Y eMc hG β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A B v w h₀ D
    h hL he u hu X F x a b hX hF hx hball hb hba ha
  have hM : C.L ≤ 27 * C.L ^ C.eM := by
    have := h.eMc_add_two_le
    exact (le_self_pow₀ C.L_pos (by omega : C.eM ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hx₀ : C.spacing 0 * d1 x x ≤ b := by simpa [d1_self] using hb.le
  have ht := h.areSmallOld.sc_le_oldOrder hL h.eMc_add_two_le (x := x) (z := x)
    (by simp [d1_self]) (siteNbhd_mono Subset.rfl (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hx)
  have hbh := hba.trans (ha.trans ((hF x (hball x hx₀)).trans (C.spacing_monotone ht)))
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have he₀ := h.bound_nonneg
  have key (z) (hz : C.spacing 0 * d1 x z ≤ b) :
      IsTwoUnitBoundAt C.toScales (D.gaugeField.gauge u) (AdF1 u D.form)
        (F.spacingAt z) (F.spacingAt z) β z (K * (e * ℓ.unitGainOn P 𝒳 Y X F.spacingAt)) := by
    have hd := (div_le_one (C.spacing_pos _)).2 (hz.trans hbh)
    rw [Scales.spacing_zero_mul_div_spacing] at hd
    have hd' : d1 x z ≤ C.L ^ P.oldOrder n := by exact_mod_cast (div_le_one (by positivity)).1 hd
    have hnear : z ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (9 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
      refine mem_siteNbhd_of_dinf_le hx ((dinf_le_d1 x z).trans hd') ?_
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by have := pow_pos C.L_pos eMc; omega)
    have hzX := hball z hz
    have hzY := hX hzX
    have hg := mem_union_thirdSurface_of_mem_siteNbhd (by omega) h.fourteen_le
      h.eMc_add_two_le hzY hnear
    have hu' := unitGain_le_unitGainOn (a' := F.spacingAt) hzX hg
    refine (H h hL he hu hzY hnear (F.spacingAt_pos z) le_rfl (hF z hzX)).mono
      (F.spacingAt_pos z).le ?_
    rw [mul_assoc, mul_comm (ℓ.unitGain _ _ _)]
    gcongr
  have h₁ := (key x hx₀).linkFactor_of_near F hM (hb.trans_le hba) ha hb (hba.trans ha)
    hba h.exponent_nonneg le_rfl (fun z hz ↦ (key z hz).unitNorm_le)
  have hm := (unitNorm_nonneg (F.spacingAt_pos x).le).trans (key x hx₀).unitNorm_le
  exact h₁.mono hb.le (mul_le_of_le_one_left (by positivity)
    ((div_le_one (F.spacingAt_pos x)).2 ha))

end Label

end CoreLean.WilsonLoop

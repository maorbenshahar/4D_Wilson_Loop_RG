module

public import CoreLean.WilsonLoop.Core.ThroughLayersRegular
public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# A common field for the operations through the layers

Core `cor:through-layers`. Index the operations by any type, for example
`Fin (R + 1)`. Only the short sequences, sets of rows and bounds depend on
the operation. The form is evaluated for the **original** sequence throughout.

* `MinimiserConstants.IsLayerConstants.through_layers` gives a base at every
  level, the site norm on all of its domain, and regularity in its new units.
* `MinimiserConstants.IsMinimalOrbit.through_layers_old` compares an earlier
  old sequence with the new sequence of any later level.

## References

Core `eq:layer-weighted-data`, `lem:layer-representative`, `eq:nested-layers`,
`eq:unit-regular`, `cor:through-layers`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedVariational SequenceIndex SupportField Label.AreSmallOld WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {U : GField G C.size} {α : ℕ → ℝ}

namespace MinimiserConstants.IsLayerConstants

variable {ν : FlowNumbers} {cQ CQ CQ' KΛ Klr C₀ εB σ : ℝ} {β : ℕ → ℝ}
  {e R : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ hM₁ K.R₂}
  {ι : Type*} {n : ι → ℕ} {ℓ : ∀ r, Label C (n r)} {P : ι → OperationParams}
  {𝒳 : ∀ r, Finset (Finset (C.pi (n r) (ℓ r).ord_le).Idx)}
  {Y₁ Y₂ Y₃ : ∀ r, Finset (C.pi (n r) (ℓ r).ord_le).Idx}
  {Y : ι → Finset (Site C.size)}

local notation "V" => Data.averages 𝔟.hr U

/-- **Core `cor:through-layers`(i)**. At the first operation the first conjunct
is the required base. At every operation its three fields `first`, `second`,
`third` give the third condition of `eq:base` through `IsFlowBase.isBaseRep`.
The estimate on all of `Y r` uses the decay and the lower bound on `M_c` used
to choose the constants in `eventually_exists_isLayerConstants`.

Support regularity holds on all of `Y r`. The last conjunct applies to every
part whose bonds are inner bonds of the given support, in particular to all
of `Y r` for the torus or for the identity field. -/
theorem through_layers (h : K.IsLayerConstants 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ CQ' KΛ Klr)
    (hO : 𝔟.IsOfMinimiser K) (hdec : HasSupportFieldDecay K 𝔟.hr 𝔟.hG Kd C₀)
    (hC₀ : 0 ≤ C₀)
    (hr1 : summationR1 C.L (1 / 2) (Kd.δ₂ / 2) ≤ ((C.L ^ 𝔟.eMc : ℕ) : ℝ))
    (hKlr : 16 * C₀ * summationC1 C.L (1 / 2) (Kd.δ₂ / 2) ≤ Klr)
    (h𝒳 : ∀ r, (ℓ r).AreSmallOld (P r) (𝒳 r))
    (hR : ∀ r, C.L ≤ C.R (n r)) (h1 : ∀ r, 1 ≤ (P r).oldOrder (n r))
    (hn : ∀ r, (P r).oldOrder (n r) < n r)
    (hY₁ : ∀ r, (ℓ r).IsConfigDomain (𝒳 r) (Y₁ r))
    (hY₂ : ∀ r, (ℓ r).IsConfigDomain (𝒳 r) (Y₂ r)) (hY₃ : ∀ r, Cubes.IsConn (Y₃ r))
    (hY : ∀ r, (ℓ r).HasChainCollars 𝔟 ((C.pi (n r) (ℓ r).ord_le).unionSites (Y₁ r))
      ((C.pi (n r) (ℓ r).ord_le).unionSites (Y₂ r))
      ((C.pi (n r) (ℓ r).ord_le).unionSites (Y₃ r)) (Y r))
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : ∀ r, Y r ⊆ W.sites)
    (hsc : ∀ r, ∀ x ∈ Y r, ((h𝒳 r).chainNewSeq hL).toDomSeq.sc x ≤ D.toDomSeq.sc x)
    (hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG K.a₀v)
    (hax : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hcrit : IsStationary D W.sites 𝔟.hG (restrict W.sites U))
    (hα : ∀ r, 0 ≤ α (n r)) (hm : ∀ r, MonotoneOn α (Set.Iic (n r)))
    (hp : ∀ r, ∀ i ≤ n r, ∀ p ∈ plaquettesIn (W.sites ∩ D.Ω i),
      (plaqDev U p : ℝ) ≤ α i * (C.spacing 0 / C.spacing i) ^ 2)
    (hε : ∀ r, 2 * ((C.L : ℝ) ^ 2 * α (n r)) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M)
    (hεB : 0 ≤ εB) (hεBa : Kd.Cd' * εB ≤ K.a₁v)
    (hV : IsRegularData 𝔟.hr D W.sites V εB) (hσ : 0 ≤ σ) (hβ₀ : 0 ≤ β 0)
    (hβm : ∀ r, MonotoneOn β (Set.Iic (n r)))
    (hsmall : ∀ r, Klr * (α (n r) + β (n r) + σ) ≤ 1) :
    ∀ r, (h𝒳 r).IsChainBase 𝔟 hL ν (Y₁ r) (Y₂ r) (Y₃ r) (Y r)
        (D.layerPolydiscC G (Y r) Kd.δ₂ (n r) σ β (Kd.Cd * εB))
        (D.layerPolydisc G (Y r) Kd.δ₂ (n r) σ β (Kd.Cd * εB)) U
        (D.backgroundForm 𝔟.hG W.sites V U (Kd.Cd * εB) Kd.B₆) KΛ
        (2 * (C.L : ℝ) ^ 2 * CQ * α (n r)) (Klr * (α (n r) + β (n r))) ∧
      (∀ B ∈ D.layerPolydiscC G (Y r) Kd.δ₂ (n r) σ β (Kd.Cd * εB), ∀ x ∈ Y r,
        unitNorm U.toConfig (D.backgroundForm 𝔟.hG W.sites V U (Kd.Cd * εB) Kd.B₆ B)
          (((h𝒳 r).chainNewSeq hL).spacingAt x) x ≤ Klr * (α (n r) + β (n r))) ∧
      restrict (Y r) U ∈ regularFields ((h𝒳 r).chainNewSeq hL) (Y r) 𝔟.hG
        (2 * (C.L : ℝ) ^ 2 * K.B₃ * α (n r)) ∧
      ∀ Z ⊆ Y r, bondsIn Z ⊆ innerBondsIn W.sites ∨ U = 1 →
        IsUnitRegularOn C.toScales 𝔟.hG Z ((h𝒳 r).chainNewSeq hL).spacingAt
          (2 * (C.L : ℝ) ^ 2 * K.B₃ * α (n r)) U.toConfig := by
  have hfit := K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec D
  have H := h.isMinimalOrbit.minimiserHyp hfit W
  have ha := Kd.le_of_Cd'_mul_le hεB hεBa
  have hmin : IsMinimal 𝔟.hr D W.sites 𝔟.hG K.a₀v V (restrict W.sites U) := by
    rw [DomainSeq.eq_axialMinimiser_averages H hreg hax hcrit (hV.mono ha)]
    exact H.isMinimal_axialMinimiser _ (hV.mono ha)
  have hMe := hO.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos hec)
  have hb := h.hasSupportMovedMinimiser D hfit hM₁ W hMe hsep _ _ εB hεB hεBa hV hmin U rfl
  have hd := hdec D hfit hM₁ W hMe hsep _ _ εB hεB hεBa hV hmin U rfl
  intro r
  have hΩ (i) : ((h𝒳 r).chainNewSeq hL).Ω i ∩ Y r ⊆ D.Ω i := by
    intro x hx
    obtain ⟨he, hy⟩ := mem_inter.1 hx
    exact (D.toDomSeq.mem_iff x i).2
      ((((h𝒳 r).chainNewSeq hL).toDomSeq.mem_iff x i).1 he |>.trans (hsc r x hy))
  have hc := DomainSeq.hasSmallPlaquettesOn_cut (D := D) (hα r) (hm r) (hp r)
  refine ⟨h.layer_representative (h𝒳 := h𝒳 r) (hL := hL) hO (hR r) (h1 r) (hn r)
    (hY₁ r) (hY₂ r) (hY₃ r) (hY r) hec hsize hsep (hW r) hΩ hreg hax hcrit hc (hα r)
    (hε r) hεB hεBa hV hσ hβ₀ (hβm r) (hsmall r), ?_, ?_⟩
  · intro B hB x hx
    have hβ (i) (hi : i ≤ n r) := hβm r (Set.mem_Iic.2 hi) (Set.mem_Iic.2 le_rfl) hi
    have hβn := hβ₀.trans (hβ 0 (Nat.zero_le _))
    have hRMe : C.L ^ 𝔟.eMc ≤ R * C.L ^ e :=
      (Nat.pow_le_pow_right C.L_pos hec).trans (Nat.le_mul_of_pos_left _ (NeZero.pos R))
    have hx' : ((h𝒳 r).chainNewSeq hL).toDomSeq.sc x ≤ n r :=
      DomainSeq.sc_le_of_notMem (by rw [chainNewSeq_Ω_succ]; exact notMem_empty _)
    have hf := hd.hasFormBounds_of_layerWeightedLE hb Kd.δ₂_pos hC₀
      (by have := H.two_mul_L_le; omega) (hr1.trans (by exact_mod_cast hRMe))
      hB hβn hβ hx hx' (hsc r x hx)
    have hk := (mul_nonneg (mul_nonneg (by norm_num) hC₀)
      (summationC1_nonneg _ _ _)).trans hKlr
    refine (hf.unitNorm_le (C.spacing_pos _)).trans ?_
    rw [show 2 * (8 * C₀ * summationC1 C.L (1 / 2) (Kd.δ₂ / 2) * β (n r)) =
      16 * C₀ * summationC1 C.L (1 / 2) (Kd.δ₂ / 2) * β (n r) by ring]
    exact (mul_le_mul_of_nonneg_right hKlr hβn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hα r)) hk)
  · obtain ⟨hc₂, hs, -⟩ := le_layerBaseThreshold_iff.1 (hε r)
    have hcut := h.isMinimalOrbit.regularFields_cut (W := W) hO hec hsep
      hreg hax hcrit hc (hα r) hc₂ hs
    have hnn := mul_nonneg (mul_nonneg (show 0 ≤ 2 * (C.L : ℝ) ^ 2 by positivity)
      K.B₃_nonneg) (hα r)
    refine ⟨restrict_mem_regularFields_of_inter_subset (hW r) ?_ hcut, ?_⟩
    · intro i
      by_cases hi : i ≤ n r
      · rw [DomainSeq.truncate_Ω_of_le hi]
        exact hΩ i
      have he : ((h𝒳 r).chainNewSeq hL).Ω i = ∅ := subset_empty.1
        ((((h𝒳 r).chainNewSeq hL).Ω_anti (Nat.lt_of_not_ge hi)).trans_eq chainNewSeq_Ω_succ)
      simp [he]
    rintro Z hZ (hJ | rfl)
    · exact DomainSeq.isUnitRegularOn_of_cut hnn hcut chainNewSeq_Ω_succ
        (fun i ↦ (inter_subset_inter Subset.rfl hZ).trans (hΩ i)) (hZ.trans (hW r)) hJ
    · exact isUnitRegularOn_one _ _ _ _ hnn

end MinimiserConstants.IsLayerConstants

namespace MinimiserConstants.IsMinimalOrbit

variable {m n : ℕ} {ℓ : Label C m} {ℓ' : Label C n} {P P' : OperationParams}
  {𝒳 : Finset (Finset (C.pi m ℓ.ord_le).Idx)} {𝒳' : Finset (Finset (C.pi n ℓ'.ord_le).Idx)}
  {Y : Finset (Site C.size)} {V : Data G C.toScales}

/-- **Core `cor:through-layers`(iii)** for any pair of levels `s < r`, with
`m = n_s`, `n = n_r`. The input `hsc` is the comparison with the label at
level `s` in `eq:nested-layers`. The old sequence contains this label.
For the critical background on the torus the argument gives all of `Y`,
including the plaquettes and bonds with a corner or end in `𝒲₂`. -/
theorem through_layers_old (h : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hO : 𝔟.IsOfMinimiser K)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (h𝒳' : ℓ'.AreSmallOld P' 𝒳') (hn : n ≤ m)
    (hsc : ∀ x ∈ Y, (h𝒳'.chainNewSeq hL).toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc x)
    (hcrit : IsCritical 𝔟.hr (h𝒳.chainOldSeq hL) univ 𝔟.hG K.a₀v V (restrict univ U))
    (hax : (h𝒳.chainOldSeq hL).IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U)
    (hp : ∀ i ≤ m, ∀ p ∈ plaquettesIn ((h𝒳.chainOldSeq hL).Ω i),
      (plaqDev U p : ℝ) ≤ α i * (C.spacing 0 / C.spacing i) ^ 2)
    (ha : 0 ≤ α n) (hm : MonotoneOn α (Set.Iic m))
    (hε : 2 * ((C.L : ℝ) ^ 2 * α n) ≤ min (2 * regAvgSmallConst G 𝔟.r C.L)
      (K.εStar Kd 𝔟.eMc)) :
    IsUnitRegularOn C.toScales 𝔟.hG Y (h𝒳'.chainNewSeq hL).spacingAt
      (2 * (C.L : ℝ) ^ 2 * K.B₃ * α n) U.toConfig := by
  have hc := DomainSeq.hasSmallPlaquettesOn_cut (D := h𝒳.chainOldSeq hL) (W := univ) ha
    (hm.mono (Set.Iic_subset_Iic.2 hn))
    (fun i hi p hq ↦ hp i (hi.trans hn) p (plaquettesIn_mono inter_subset_right hq))
  have hcut := h.regularFields_cut
    (W := DomainSeq.Support.univ (h𝒳.chainOldSeq hL) K.eM₁ hO.eM₁_le K.R₂)
    hO 𝔟.eMc_le_eM le_rfl hcrit.1.1 hax hcrit.isStationary hc ha
      (hε.trans (min_le_left _ _)) (hε.trans (min_le_right _ _))
  refine DomainSeq.isUnitRegularOn_of_cut
    (mul_nonneg (mul_nonneg (by positivity) K.B₃_nonneg) ha) hcut chainNewSeq_Ω_succ ?_
      (subset_univ _) (fun b _ ↦ mem_innerBondsIn_univ b)
  intro i x hx
  obtain ⟨he, hy⟩ := mem_inter.1 hx
  exact h𝒳.Ω_subset_chainOldΩ i (ℓ.le_sc_iff.1
    ((((h𝒳'.chainNewSeq hL).toDomSeq.mem_iff x i).1 he).trans (hsc x hy)))

end MinimiserConstants.IsMinimalOrbit

end CoreLean.WilsonLoop

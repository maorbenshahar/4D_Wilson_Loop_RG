module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.LayerConstantsBase
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# A base for the chain at the new background

The new background `U_n` of an operation is the minimal configuration, in the axial gauge, of the
new sequence of the chain on `W⁺ ∪ 𝒵`.  So `lem:layer-base` applies to it with this sequence: if
`U_n ∈ 𝔘(α)` with `2L²α` small, then `U_n` and its first representatives `e^{ia₀𝓗(𝔟_B)}U_n` form a
base for the chain (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-base`) on all
domains of the chain in `W⁺ ∪ 𝒵`, with constants proportional to `α`.  The rows `B` are the
parameters; `B = 0` is a real one, at which the base is the pair `(U_n, U_n)`.

## Main statements

* `Label.RChoice.isAxialGauge_of_restrict_eq_chainNewMember`: a continuation of the new background
  is in the axial gauge of the new sequence.
* `MinimiserConstants.IsLayerConstants.isChainBase_newBackground`: the base for the chain.

## References

* Core, `def:chain-base`, `lem:layer-base`, `def:chain-members`, `thm:minimiser`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {K : MinimiserConstants G 𝔟.r C.L} {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
  {U : GField G C.size}

/-- **The new background is in the axial gauge of the new sequence** (Core, `def:chain-members`,
`def:chain-base`(i)): this holds for every gauge field which continues it from `W⁺ ∪ 𝒵`, since the
domains `Ω_j`, `j ≥ 1`, of the new sequence lie in this set. -/
theorem Label.RChoice.isAxialGauge_of_restrict_eq_chainNewMember (hO : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hV : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) (ρ.newData V Vn)
      𝔟.a₁v)
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    (hρ.chainNewSeq hL).IsAxialGauge 𝔟.𝔱 𝔟.hr U := by
  have HU := (hO.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have h := HU.isAxialGaugeOn_axialMinimiser 𝔟.𝔱 hV
  rw [← HU.measurableAxialMinimiser_eq] at h
  change (hρ.chainNewSeq hL).IsAxialGaugeOn _ _ _ _ (ρ.chainNewMember 𝔟 hL hρ V Vn) at h
  rw [← hU] at h
  exact (DomainSeq.isAxialGauge_congr HU.containsΩOneBonds.Ω_one_subset
    fun _ hb ↦ extend_of_mem _ _ hb).1 h

/-- **A base for the chain at the new background** (Core, `def:chain-base`, `lem:layer-base`), at
constants of the bases (`MinimiserConstants.IsLayerConstants`): let `𝖵^n` be regular with `a^v_1`
for the new sequence on `W⁺ ∪ 𝒵`, and let `U` be a continuation of the new background, which lies in
`𝔘(α)`, where `ε₁ = 2L²α` is at most the bound `MinimiserConstants.layerBaseThreshold`.  Then on all
domains of the chain in `W⁺ ∪ 𝒵`, `U` and `e^{ia₀𝓗(𝔟_B)}U` form a base for the chain with the
constants `C_Q ε₁` and `C'_Q ε₁`, for the rows `B` in `𝔤^c` with `‖B(c)‖ ≤ C_d ε₁`, and so do `U`
and `U`.  The function `𝓗` is that of the new sequence at the averages of `U`. -/
theorem MinimiserConstants.IsLayerConstants.isChainBase_newBackground {Kd : BackgroundFieldNumbers}
    {ν : FlowNumbers} {cQ CQ CQ' KΛ Klr α : ℝ}
    (h : K.IsLayerConstants 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ CQ' KΛ Klr) (hO : 𝔟.IsOfMinimiser K)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) (hR : C.L ≤ C.R n)
    (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hV : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) (ρ.newData V Vn)
      𝔟.a₁v)
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    (hreg : restrict (ℓ.chainNewSupport ρ.treated) U ∈
      regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG α) (hα : 0 ≤ α)
    (hε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.layerBaseThreshold Kd 𝔟.eMc cQ CQ' C.M)
    {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
    (hY₁ : ℓ.IsConfigDomain ρ.treated Y₁) (hY₂ : ℓ.IsConfigDomain ρ.treated Y₂)
    (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((C.pi n ℓ.ord_le).unionSites Y₁)
      ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) Y)
    (hYW : Y ⊆ ℓ.chainNewSupport ρ.treated) :
    hρ.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α)))) U
        (((hρ.chainNewSeq hL).truncate n).backgroundForm 𝔟.hG (ℓ.chainNewSupport ρ.treated)
          (Data.averages 𝔟.hr U) U (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α))) Kd.B₆) KΛ
        (CQ * (2 * ((C.L : ℝ) ^ 2 * α))) (CQ' * (2 * ((C.L : ℝ) ^ 2 * α))) ∧
      hρ.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y
        (rowPolydiscC G (LBond ((hρ.chainNewSeq hL).truncate n).toSeqDom)
          (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α))))
        (rowPolydisc G _ (Kd.Cd * (2 * ((C.L : ℝ) ^ 2 * α)))) U 0 KΛ
        (CQ * (2 * ((C.L : ℝ) ^ 2 * α))) (CQ' * (2 * ((C.L : ℝ) ^ 2 * α))) := by
  have hK := h.isMinimalOrbit
  have HU := (hO.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hmin : IsMinimal 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.a₀v
      (ρ.newData V Vn) (restrict (ℓ.chainNewSupport ρ.treated) U) := by
    rw [hU, Label.RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]
    exact HU.isMinimal_axialMinimiser _ hV
  have hcrit := (HU.minimalOrbit.isCritical_of_isMinimal HU.a₁v_nonneg le_rfl hV hmin).isStationary
  have hax := Label.RChoice.isAxialGauge_of_restrict_eq_chainNewMember hO hK hV hU
  rw [h𝔱] at hax
  have hp : ((hρ.chainNewSeq hL).truncate n).HasSmallPlaquettesOn (ℓ.chainNewSupport ρ.treated) U
      α := fun j hj x μ ν hp ↦
    DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα hreg j hj x μ ν
      (hp.trans (inter_subset_inter_left ((hρ.chainNewSeq hL).truncate_Ω_subset n j)))
  obtain ⟨W, hW⟩ := hO.exists_support_chainNewSeq_eq_chainNewSupport hρ hL
  have hreg₀ := hmin.1.1
  rw [hO.a₀v_eq] at hreg₀
  rw [← hW] at hYW hp hcrit hreg₀ ⊢
  exact (h.layer_base (W := W) hO hR h1 hn hY₁ hY₂ hY₃ hY 𝔟.eMc_le_eM (.inl le_rfl) le_rfl hYW
    (fun i ↦ inter_subset_left) hreg₀ hax hcrit hp hα hε).2.2

end CoreLean.WilsonLoop

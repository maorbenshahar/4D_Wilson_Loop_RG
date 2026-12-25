module

public import CoreLean.WilsonLoop.Core.ChainIdentities
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.LinkRestriction

/-!
# The members of the chain as gauged moves — `cor:chain-gauged`

The Core writes the identities of the chain (`prop:chain-identities`) without a gauge
transformation to be found: `U_1 = 𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ})` on `𝒴` and
`U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` (`eq:members-gauged`).  The right sides are the minimisers in the axial
gauge of `def:chain-pair`(ii) (`DomainSeq.complexAxialMinimiser`) at the data of the members, so
that they have a meaning at complex data as well.

This file proves the second identity, at every continuation of `U_n`, a base of the background field
by `thm:background-field` on the supports.  The background field has the Dirichlet domain `W ∪ 𝒵`
of the identity (ii) of the chain.  There the two sides are minimal configurations for the same
data in the axial gauge, hence equal (`DomainSeq.complexAxialMinimiser_toLayer`); on the other bonds
of `W⁺ ∪ 𝒵`, which have no end in the first domain, both sides are the moved configuration
(`ChainHyp.exists_chainBoxMember_eq_of_hasSupportBackgroundField`).

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.chainBoxMember_eq_complexAxialMinimiser`:
  `U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` on the bonds of `W⁺ ∪ 𝒵`.

## References

* Core, `cor:chain-gauged`, `eq:members-gauged`, `prop:chain-identities`(ii), `def:chain-pair`(ii),
  `lem:support`, `thm:support`,
  the hypotheses (H1)–(H3) of the chain.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}

/-- **The member `U_{n,Λ}` is a gauged move of the new background** (Core, `cor:chain-gauged`,
the second identity of `eq:members-gauged`): under (H1)–(H3) and `thm:background-field` on the
supports, for the transport rule `m`, at every continuation `U` of `U_n` off `W⁺ ∪ 𝒵`,
`U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U)` on the bonds of `W⁺ ∪ 𝒵`, with `𝓗_n(𝔟_Λ)` the background field with the
Dirichlet domain `W ∪ 𝒵` at the rows of `𝖵^Λ` and `𝖵^n`. -/
theorem ChainHyp.chainBoxMember_eq_complexAxialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.chainNewSupport ρ.treated)) :
    (hρ.chainBoxMember 𝔟 hL V VΛ ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      (hρ.chainNewSeq hL).complexAxialMinimiser 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) b.1 b.2 := by
  by_cases hbW : b ∈ bondsIn (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
  · -- on the Dirichlet domain both are the minimiser in the axial gauge
    have hWW : ℓ.support ∪ ℓ.treatedRegion ρ.treated ⊆ ℓ.chainNewSupport ρ.treated :=
      Finset.union_subset_union_left ℓ.support_subset_supportPlus
    have hV₀ := H.isRegularData_new.mono H.ε₁_le_a₁v
    have hV := H.isRegularData_box.mono H.ε₁_le_a₁v
    have hq := H.norm_toLayer_chainBoxData_newData_sub_one_le
    have hres := fun {V U} ↦ HUn.restrict_eq_axialMinimiser_of_subset (𝔱 := 𝔟.𝔱) (V := V) (U := U)
      HU H.hasCollar_chainNewSupport H.hasCollar_chainNewUnion hWW
    have hΛ := hres hV (U := (hρ.chainBoxMember 𝔟 hL V VΛ).extend 1) (by
      rw [SupportField.restrict_extend, ← HUn.measurableAxialMinimiser_eq]
      rfl)
    have hU₀ := hres hV₀ (U := U) (by
      rw [hU, ← HUn.measurableAxialMinimiser_eq]
      rfl)
    rw [h𝔱] at hΛ hU₀
    rw [DomainSeq.complexAxialMinimiser_toLayer HU H.hasCollar_chainNewUnion
      (H.isSupportBackgroundBase_chainNew hS HU HUn hU) (hV₀.mono_set hWW) hU₀ (hV.mono_set hWW)
      (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg hq
        H.norm_dataRows_chainBoxData_newData_le)
      (fun c ↦ (hq c).trans_lt 𝔟.hr.lt_one) hbW, ← hΛ]
    exact congrArg Subtype.val (SupportField.extend_of_mem 1 _ hb).symm
  · -- off it no end lies in the first domain, where the gauge transformations are trivial
    obtain ⟨w, -, hw, h⟩ := H.exists_chainBoxMember_eq_of_hasSupportBackgroundField hS HU HUn hU
    obtain ⟨μ, y⟩ := b
    obtain ⟨hy, hye⟩ := H.hasCollar_chainNewUnion.notMem_Ω_one_of_notMem_bondsIn hbW
    have h' := SupportField.eqOnBondsIn_of_toSupported_eq h 1 (μ, y) hb
    rw [GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb, Config.cast_apply_eq,
      Config.gauge, hw _ (by rwa [Site.cast_symm_cast]), ← Site.cast_add_unit,
      hw _ (by rwa [Site.cast_symm_cast]), one_mul, inv_one, mul_one] at h'
    rw [h', DomainSeq.complexAxialMinimiser_toLayer_apply_of_notMem_Ω_one hy hye]

end RChoice
end Label
end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.ChainIdentities
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser

/-!
# The members of the chain as gauged moves — `cor:chain-gauged`

The Core writes the identities of the chain (`prop:chain-identities`) without a gauge
transformation to be found: `U_1 = 𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ})` on `𝒴` and
`U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` (`eq:members-gauged`).  The right sides are the minimisers in the axial
gauge of `def:chain-pair`(ii) (`DomainSeq.complexAxialMinimiser`) at the data of the members, so
that they have a meaning at complex data as well.

This file proves the second identity.  The first needs in addition that the restriction of a minimal
configuration of the cut sequence to `𝒴 ∩ W⁺` is minimal for the outer part (the proof of
`prop:chain-identities`(i), by the argument of `lem:support`).

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.chainBoxMember_eq_complexAxialMinimiser`:
  `U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` on the bonds of `W⁺ ∪ 𝒵`.

## References

* Core, `cor:chain-gauged`, `eq:members-gauged`, `prop:chain-identities`(ii), `def:chain-pair`(ii),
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

/-- (H2) `‖𝖵^Λ(𝖵^n)⁻¹ - 1‖ ≤ r_G` on the bonds of the layers of the new sequence: the two data agree
off the boxes, and on them this is the bound of `V_n(V^r_Λ)⁻¹` (`norm_box_sub_one_le`). -/
theorem ChainHyp.norm_chainBoxData_mul_newData_inv_sub_one_le
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (c : SequenceIndex.LBond (hρ.chainNewSeq hL).toSeqDom) :
    ‖(((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL) c *
      ((ρ.newData V Vn).toLayer (hρ.chainNewSeq hL) c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 𝔟.r := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := (hρ.chainNewSeq hL).layerBondEquiv.surjective c
  have hjk : j ≤ C.k := Nat.le_of_lt_succ hj
  rw [DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  have key : bondDeviation (ℓ.chainBoxData P ρ.treated V VΛ j) (ρ.newData V Vn j) b ≤
      ENNReal.ofReal 𝔟.r := by
    by_cases hjn : j = n
    · subst hjn
      by_cases hm : b ∈ C.bondsMeeting j hjk (ℓ.treatedBoxRegion P ρ.treated)
      · rw [bondDeviation_comm, bondDeviation_congr (newData_self_of_mem
          (Scales.bondsMeeting_mono (AreSmallOld.treatedBoxRegion_subset_treatedRegion hρ) hm))
          (chainBoxData_self_of_mem hm)]
        exact (bondDeviation_le_ofReal_iff 𝔟.hr.pos.le).2 (H.norm_box_sub_one_le hm)
      · rw [bondDeviation_congr rfl (newData_self_eq_chainBoxData_self rfl H.newField_eq hm),
          bondDeviation_self]
        exact zero_le
    · rw [chainBoxData_of_ne hjn, newData_of_ne hjn, bondDeviation_self]
      exact zero_le
  exact (bondDeviation_le_ofReal_iff 𝔟.hr.pos.le).1 key

variable [NeZero N]

/-- **The member `U_{n,Λ}` is a gauged move of the new background** (Core, `cor:chain-gauged`,
the second identity of `eq:members-gauged`): under (H1)–(H3) and for the transport rule `m`, at
every continuation `U` of `U_n` off `W⁺ ∪ 𝒵` which is a base of the background field of the new
sequence, `U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U)` on the bonds of `W⁺ ∪ 𝒵`, with `𝓗_n(𝔟_Λ)` the background field
at the rows of `𝖵^Λ` and `𝖵^n`. -/
theorem ChainHyp.chainBoxMember_eq_complexAxialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (HU : (hρ.chainNewSeq hL).MinimiserHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    (hbase : (hρ.chainNewSeq hL).IsSupportBackgroundBase 𝔟.hG (ℓ.chainNewSupport ρ.treated)
      𝔟.a₀v (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.chainNewSupport ρ.treated)) :
    (hρ.chainBoxMember 𝔟 hL V VΛ ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      (hρ.chainNewSeq hL).complexAxialMinimiser 𝔟.hG (ℓ.chainNewSupport ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) b.1 b.2 := by
  have hq := H.norm_chainBoxData_mul_newData_inv_sub_one_le
  rw [RChoice.chainNewMember, HU.measurableAxialMinimiser_eq, h𝔱] at hU
  have hΛ : hρ.chainBoxMember 𝔟 hL V VΛ = axialMinimiser 𝔟.hr (hρ.chainNewSeq hL)
      (ℓ.chainNewSupport ρ.treated) 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
      (ℓ.chainBoxData P ρ.treated V VΛ) := by
    rw [← h𝔱, ← HU.measurableAxialMinimiser_eq]
    rfl
  rw [hΛ]
  exact (DomainSeq.complexAxialMinimiser_toLayer HU.toMinimiserUniquenessHyp HU.hasCollar hbase
    (H.isRegularData_new.mono H.ε₁_le_a₁v) hU (H.isRegularData_box.mono H.ε₁_le_a₁v)
    (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg hq
      H.norm_dataRows_chainBoxData_newData_le)
    (fun c ↦ (hq c).trans_lt 𝔟.hr.lt_one) hb).symm

end RChoice
end Label
end CoreLean.WilsonLoop

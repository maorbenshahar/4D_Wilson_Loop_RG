module

public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

/-!
# The identities of the chain — `prop:chain-identities`(i), (ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:chain-identities`) expresses each member
of the chain (`def:chain-members`) through the next, under the hypotheses (H1)–(H3)
(`Label.RChoice.ChainHyp`):

* (i) `U_1 = (e^{ia₀𝓗_𝒴(𝔟_1)}U_{n,Λ})^{w_1}` on the bonds of `𝒴`, where `𝓗_𝒴` is the function `𝓗`
  of `def:background-field` of the outer part of the cut sequence on the support `𝒴`, at the
  restriction of the pair `(U_{n,Λ}, J(U_{n,Λ}))`, and `𝔟_1 = 𝖻(𝖵^c, 𝖵^Λ_𝒴)`;
* (ii) `U_{n,Λ} = (e^{ia₀𝓗_n(𝔟_Λ)}U_n)^{w_2}`, where `𝓗_n` is the function `𝓗` of the new sequence
  at the pair `(U_n, J(U_n))` and `𝔟_Λ = 𝖻(𝖵^Λ, 𝖵^n)`.

This file states (i) and (ii), with `𝓗` the background field on a support
(`DomainSeq.supportMovedConfig`) at a continuation of the member which is a base of
`thm:background-field` on the support (`DomainSeq.IsSupportBackgroundBase`, provided by
`HasSupportBackgroundField` once the supports of the chain are supports of `def:support`), on the
polydisc `‖B‖_∞ ≤ C_dε₁` of (H2).  The proofs are open.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.norm_dataRows_chainBoxData_newData_le`,
  `ChainHyp.norm_dataRows_chainCutData_chainOuterAverages_le`: the rows of (ii) and (i) are bounded
  by `C_dε₁` (H2); those of (ii) vanish off the boxes.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_chainOuterMember_eq`: (i).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_chainBoxMember_eq`: (ii).

## Implementation notes

* **The rows.**  The background fields are read at the rows of the two data (`DomainSeq.dataRows`):
  in (ii) at `(1/i) log(𝖵^Λ (𝖵^n)⁻¹)`, which is the Core's `B = -B_Λ` on the bonds with an end in
  `Λ_𝒳` and `0` on the others (where the two data agree), and in (i) at
  `B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)`.
* **The support of (i).**  (H1) asks the regularity of `𝖵^Λ_𝒴` on `𝒴 ∩ W⁺` only
  (`ChainHyp.isRegularData_outer`), the data being irregular in the regions of large fields outside
  the first domain; (i) is stated on the bonds of `𝒴 ∩ W⁺`, for the restriction of `U_1` (the
  restriction of `U_{1,2}`, continued off `W⁺` by its datum).
* **The continuation.**  The identities hold at every continuation of the member which is a base
  of the background field on the support: the moved configuration on the support is then minimal
  for the moved data, and two minimal configurations differ by a gauge transformation
  (`thm:minimiser`(ii) on the support, `DomainSeq.MinimiserUniquenessHyp`).

## References

* Core, `prop:chain-identities`(i), (ii), `def:chain-members`, (H1)–(H3), `prop:comparison`,
  `thm:background-field`(iii), `thm:support`, `eq:chain-box-field`.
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

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {εStar Cd : ℝ}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ B₆ : ℝ}

/-! ### The rows of (ii) -/

omit [CompactSpace G.carrier] in
/-- **The rows of (ii) vanish off the boxes** (Core, `prop:chain-identities`(ii): `𝔟_Λ` is
supported on the bonds with an end in `Λ_𝒳`): on a bond of a layer of the new sequence with no end
in `Λ_𝒳`, `𝖵^Λ = 𝖵^n`, if `V_n` equals `V''` on the bonds of `T^{(n)}` with an end in `𝒵` and none
in `Λ_𝒳` (`newData_self_eq_chainBoxData_self`). -/
theorem dataRows_chainBoxData_newData_toLBond_of_notMem
    (hVn : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedRegion ρ.treated),
      b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated) → Vn b.1 b.2 = V n b.1 b.2)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds j hj)
    (hΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBoxRegion P ρ.treated)) :
    (hρ.chainNewSeq hL).dataRows (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn)
      ((hρ.chainNewSeq hL).toLBond hj b hb) = 0 := by
  rw [DomainSeq.dataRows_toLBond]
  by_cases hjn : j = n
  · subst hjn
    exact (bondLog_congr rfl (newData_self_eq_chainBoxData_self rfl hVn hΛ)).trans
      (bondLog_self _ b)
  · rw [chainBoxData_of_ne hjn, newData_of_ne hjn, bondLog_self]

omit [CompactSpace G.carrier] in
/-- **The rows of (ii) on the boxes are `-B_Λ`** (Core, `prop:chain-identities`(ii),
`eq:chain-box-field`): on a bond of `T^{(n)}` with an end in `Λ_𝒳`, the rows of `𝖵^Λ` and `𝖵^n`
are `(1/i) log(V^r_Λ V_n⁻¹)`. -/
theorem dataRows_chainBoxData_newData_toLBond_self_of_mem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds n ℓ.ord_le)
    (hΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated)) :
    (hρ.chainNewSeq hL).dataRows (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn)
      ((hρ.chainNewSeq hL).toLBond ℓ.ord_le b hb) = bondLog VΛ Vn b := by
  rw [DomainSeq.dataRows_toLBond]
  exact bondLog_congr (chainBoxData_self_of_mem hΛ) (newData_self_of_mem
    (Scales.bondsMeeting_mono (AreSmallOld.treatedBoxRegion_subset_treatedRegion hρ) hΛ))

/-- **The rows of (ii) are bounded by `C_dε₁`** (Core, (H2) and `prop:chain-identities`(ii)): under
(H1)–(H3), if `V_n` equals `V''` on the bonds of `T^{(n)}` with an end in `𝒵` and none in `Λ_𝒳`,
and `V_n(V^r_Λ)⁻¹` lies in the ball of radius `r_G` about `1` on the bonds with an end in `Λ_𝒳`
(where the logarithm of the Core is read), the rows of `𝖵^Λ` and `𝖵^n` are bounded by `C_dε₁`:
they vanish off the boxes and are `-B_Λ` on them. -/
theorem ChainHyp.norm_dataRows_chainBoxData_newData_le
    (H : ρ.ChainHyp 𝔟 hL hρ εStar Cd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hCd : 0 ≤ Cd)
    (hVn : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedRegion ρ.treated),
      b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated) → Vn b.1 b.2 = V n b.1 b.2)
    (hΛ : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
      ‖(((Vn b.1 b.2 * (VΛ b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 𝔟.r)
    (c : SequenceIndex.LBond (hρ.chainNewSeq hL).toSeqDom) :
    ‖(hρ.chainNewSeq hL).dataRows (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn) c‖ ≤
      Cd * ε₁ := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := (hρ.chainNewSeq hL).layerBondEquiv.surjective c
  have hjk : j ≤ C.k := Nat.le_of_lt_succ hj
  rw [DomainSeq.layerBondEquiv_apply]
  by_cases hm : b ∈ C.bondsMeeting j hjk (ℓ.treatedBoxRegion P ρ.treated)
  · by_cases hjn : j = n
    · subst hjn
      rw [dataRows_chainBoxData_newData_toLBond_self_of_mem hb hm,
        norm_bondLog_swap 𝔟.hr (hΛ b hm)]
      exact H.norm_boxField_le b hm
    · rw [DomainSeq.dataRows_toLBond, chainBoxData_of_ne hjn, newData_of_ne hjn, bondLog_self,
        norm_zero]
      exact mul_nonneg hCd H.ε₁_pos.le
  · rw [dataRows_chainBoxData_newData_toLBond_of_notMem hVn hjk hb hm, norm_zero]
    exact mul_nonneg hCd H.ε₁_pos.le

/-! ### The rows of (i) -/

/-- **The rows of (i) are bounded by `C_dε₁`** (Core, (H2)): the rows of `𝖵^c` and `𝖵^Λ_𝒴` on the
bonds of the layers of the outer part of the cut sequence are the field `B_1`
(`AreSmallOld.chainOuterField`), which (H2) bounds by `C_dε₁`. -/
theorem ChainHyp.norm_dataRows_chainCutData_chainOuterAverages_le
    (H : ρ.ChainHyp 𝔟 hL hρ εStar Cd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (c : SequenceIndex.LBond (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) :
    ‖(hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).dataRows
      (ℓ.chainCutData P ρ.treated V W₀) (hρ.chainOuterAverages 𝔟 hL V VΛ) c‖ ≤ Cd * ε₁ := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ :=
    (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBondEquiv.surjective c
  rw [DomainSeq.layerBondEquiv_apply, DomainSeq.dataRows_toLBond]
  exact H.norm_outerField_le j _ b hb

variable [NeZero N]

namespace ChainHyp

/-- **The identity (ii) of the chain** (Core, `prop:chain-identities`(ii)): under (H1)–(H3), for a
continuation `U` of the new background `U_n` off `W⁺ ∪ 𝒵` which is a base of the background field
of the new sequence on `W⁺ ∪ 𝒵` for the data `𝖵^n` on the polydisc `‖B‖_∞ ≤ C_dε₁`, there is a
gauge transformation `w_2` with values in `G` such that
`U_{n,Λ} = (e^{ia₀𝓗_n(𝔟_Λ)}U)^{w_2}` on the bonds of `W⁺ ∪ 𝒵`, with `𝓗_n` the background field at
`(U, J(U))` and `𝔟_Λ` the constraint of `𝖵^Λ` and `𝖵^n`.

The rows `𝔟_Λ` are read with the logarithm of the Core, which the Core writes for `V_n` equal to
`V''` off the boxes in `𝒵` (the field of the operation) and `V_n(V^r_Λ)⁻¹` in the ball of radius
`r_G` about `1` on the boxes; these are the hypotheses `hVn` and `hΛ`, under which the rows lie in
the polydisc (`norm_dataRows_chainBoxData_newData_le`), and `0 ≤ C_d`. -/
theorem exists_chainBoxMember_eq (H : ρ.ChainHyp 𝔟 hL hρ εStar Cd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hCd : 0 ≤ Cd)
    (hVn : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedRegion ρ.treated),
      b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated) → Vn b.1 b.2 = V n b.1 b.2)
    (hΛ : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated),
      ‖(((Vn b.1 b.2 * (VΛ b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 𝔟.r)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    (hbase : (hρ.chainNewSeq hL).IsSupportBackgroundBase 𝔟.hG (ℓ.chainNewSupport ρ.treated)
      𝔟.a₀v (ρ.newData V Vn) U (Cd * ε₁) B₆) :
    ∃ w : Site (SequenceAverages.N0 (hρ.chainNewSeq hL).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (hρ.chainBoxMember 𝔟 hL V VΛ).toSupported (hρ.chainNewSeq hL).toSeqDom
          (hρ.chainNewSeq hL).size_eq_N0 =
        restrictSupport (hρ.chainNewSeq hL).toSeqDom
          (Site.cast (hρ.chainNewSeq hL).size_eq_N0 ''
            ((ℓ.chainNewSupport ρ.treated : Finset (Site C.size)) : Set (Site C.size)))
          (((hρ.chainNewSeq hL).supportMovedConfig 𝔟.hG (ℓ.chainNewSupport ρ.treated)
            (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn) U (Cd * ε₁) B₆).gauge w) := by
  sorry

/-- **The identity (i) of the chain** (Core, `prop:chain-identities`(i)): under (H1)–(H3), for a
continuation `U` of `U_{n,Λ}` off `W⁺ ∪ 𝒵` which is a base of the background field of the outer
part of the cut sequence on `𝒴 ∩ W⁺` for the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` on the polydisc
`‖B‖_∞ ≤ C_dε₁`, there is a gauge transformation `w_1` with values in `G` such that
`U_1 = (e^{ia₀𝓗_𝒴(𝔟_1)}U)^{w_1}` on the bonds of `𝒴 ∩ W⁺`, with `𝓗_𝒴` the background field at the
restriction of `(U, J(U))` and `𝔟_1` the constraint of `𝖵^c` and `𝖵^Λ_𝒴`.  `U_1` is the
restriction of `U_{1,2}`, continued off `W⁺` by its datum (`AreSmallOld.chainOuterMember`).

The rows `𝔟_1 = B_1` are read with the logarithm of the Core, which the Core writes for
`𝖵^c(𝖵^Λ_𝒴)⁻¹` in the ball of radius `r_G` about `1` on the bonds of the layers of the outer part
(the hypothesis `hball`); with (H2) the rows lie in the polydisc
(`norm_dataRows_chainCutData_chainOuterAverages_le`), if `0 ≤ C_d`. -/
theorem exists_chainOuterMember_eq (H : ρ.ChainHyp 𝔟 hL hρ εStar Cd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hCd : 0 ≤ Cd)
    (hball : ∀ j (hj : j ≤ C.k),
      ∀ b ∈ (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBonds j hj,
        ‖(((ℓ.chainCutData P ρ.treated V W₀ j b.1 b.2 *
          (hρ.chainOuterAverages 𝔟 hL V VΛ j b.1 b.2)⁻¹ : G.carrier) :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 𝔟.r)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ)
    (hbase : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsSupportBackgroundBase 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) U
      (Cd * ε₁) B₆) :
    ∃ w : Site (SequenceAverages.N0
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (SupportField.restrict (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)
          ((hρ.chainCutMember 𝔟 hL V W₀).extend
            (ℓ.chainCutData P ρ.treated V W₀).background)).toSupported
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 =
        restrictSupport (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
            ((ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus : Finset (Site C.size)) :
              Set (Site C.size)))
          (((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedConfig 𝔟.hG
            (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) (ℓ.chainCutData P ρ.treated V W₀)
            (hρ.chainOuterAverages 𝔟 hL V VΛ) U (Cd * ε₁) B₆).gauge w) := by
  sorry

end ChainHyp

end RChoice

end Label

end CoreLean.WilsonLoop

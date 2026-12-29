module

public import CoreLean.WilsonLoop.Core.BodySecondConfig
public import CoreLean.WilsonLoop.Core.ChainCentreReference
public import CoreLean.WilsonLoop.Core.ChainCentres

/-!
# The reference field of the first two configurations, on the domains of the chain

The chain at a pair (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-pair`) is formed on
domains `Y₂` and `Y₃`, unions of cubes of `π_n` which contain every treated component that they
meet.  This file proves the hypotheses of `prop:first-configuration` on `Y₃` and those of
`prop:second-configuration` on `Y₂` on the reference field, at a centre of the chain formed at the
new background `U_n`, for all such domains with `Y₃^∼ ⊂ W⁺ ∪ 𝒵`, the set on which `U_n` is given.
There may be any number of treated components in the domains, or none.

One centre `(M(U_n), U_n)` with the radius `C_dε` and the bound `B₆` serves the reference fields of
both configurations.  Two things stay hypotheses: `lem:local-reference`(i), as
`MinimiserConstants.IsLocalReferenceConstants`, and the gauges of the boxes (`IsBoxFrame`), which in
the Core are `lem:box-gauge` (`Core/TreatedBoxFrame.lean`).

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.exists_isFirstCentre_isSecondCentre_of_areConfigDomains`: the
  hypotheses on the reference field, at every centre of the chain formed at the new background.

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `def:chain-pair`,
  `lem:reference-field`, `lem:local-reference`, `lem:box-gauge`, `prop:chain-real`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The hypotheses of the first two configurations on the reference field hold at the new
background** (Core, `prop:first-configuration`, `prop:second-configuration`), for all domains `Y₂`
and `Y₃` of `def:chain-pair` (`AreConfigDomains`) with `Y₃^∼ ⊂ W⁺ ∪ 𝒵`.  There are `c > 0` and
`A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let
`prop:chain-regular` hold at the fields of a term (`IsChainRegularTerm`), with the numbers of the
chain; let `lem:local-reference`(i) hold with the numbers `c_R` and `C_R`; let
`A (B₃ + B₆C_d(1 + B₆))ε₁ ≤ ε` and `C'_dε ≤ a^v_1`; and let the radius of the numbers `ν` be at most
`C_dε`, and their bound `B₆`.

Let `Z` be a centre of the chain formed at the new background on these domains
(`IsNewBackgroundCentre`).  Then, with the centre `(M(U_n), U_n)` of the reference field for both
configurations and the centres `z` of the boxes:

* `U_n ∈ 𝔘(B₃ε₁)`;
* for every `α' ≤ c_R` with `U_n ∈ 𝔘(α')`, for example `B₃ε₁`, the hypotheses of
  `prop:first-configuration` hold with the constant `C_Rα'`, and those of
  `prop:second-configuration` with the same constant, if the boxes of the components `X ⊆ Y₂` have
  gauges as in (b) of this proposition, with a constant `t_Λ`;
* the numbers are small (`ChainCentre.HasSmallNumbers`), if `a^v_0`, `C_dε` and `B₆C_dε` are. -/
theorem exists_isFirstCentre_isSecondCentre_of_areConfigDomains {r : ℝ} (hr : G.IsLogRadius r)
    (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {cR CR : ℝ}, K'.IsLocalReferenceConstants 𝔫.cubeTest.hG eMc cR CR →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆)) * ε₁) ≤ ε → Kd.Cd' * ε ≤ K'.a₁v →
      ∀ {ν : FlowNumbers}, ν.a₀v = K'.a₀v → ν.a₁v = K'.a₁v → ν.radius ≤ Kd.Cd * ε →
      ν.bound = Kd.B₆ →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      -- the domains
      1 ≤ P.oldOrder n → P.oldOrder n < n → ∀ {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.AreConfigDomains ρ.treated ℓ.supportPlus Y₂ Y₃ →
      (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
        ℓ.chainNewSupport ρ.treated →
      ∀ {Z : ℓ.ChainCentre G},
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
        (ρ.boxesBackground 𝔫 R s P Vt) Vn ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((C.pi n ℓ.ord_le).unionSites Y₃) Z →
      SupportField.restrict (ℓ.chainNewSupport ρ.treated) Z.base ∈ regularFields
        (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG (K'.B₃ * ε₁) ∧
      (∀ {α' : ℝ}, 0 ≤ α' → α' ≤ cR →
        SupportField.restrict (ℓ.chainNewSupport ρ.treated) Z.base ∈ regularFields
          (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α' →
        hρ.IsFirstCentre hL 𝔫 R s ν Y₃ z
          ⟨Data.averages 𝔫.cubeTest.hr Z.base, Z.base, Kd.Cd * ε, Kd.B₆⟩ Z (CR * α') ∧
        ∀ {tΛ : ℝ}, (∀ X ∈ ρ.treated, X ⊆ Y₂ → ∃ w A', IsBoxFrame C.toScales G n
          ((1 + ν.βd) / 2) tΛ (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig w A') →
        hρ.IsSecondCentre hL 𝔫 R s ν Y₂ z
          ⟨Data.averages 𝔫.cubeTest.hr Z.base, Z.base, Kd.Cd * ε, Kd.B₆⟩ Z (CR * α') tΛ) ∧
      ∀ {aᵥ : ℝ}, K'.a₀v ≤ aᵥ → Kd.Cd * ε ≤ aᵥ → Kd.B₆ * (Kd.Cd * ε) ≤ aᵥ →
        Z.HasSmallNumbers ⟨Data.averages 𝔫.cubeTest.hr Z.base, Z.base, Kd.Cd * ε, Kd.B₆⟩
          ν.a₀v aᵥ := by
  obtain ⟨c, A, hc, hA, hlinks⟩ := ChainHyp.exists_isCentreFor_firstLink_secondLink (G := G) hr L
  refine ⟨c, max A (2 * (L : ℝ) ^ 2), hc, le_max_of_le_left hA, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ H PN hN
    hCd hO hsmall cR CR hR ε hAε hε ν hν₀ hν₁ hνr hνb Vn hVn h1 hhn Y₂ Y₃ hD hYW Z hZ
  subst hCL
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hO.minimiserSetting.eMc_eq
  have Hc := H.chainHyp hsmall hVn
  have hK := hO.minimiserSetting.isMinimalOrbit
  have h𝔱 := hO.usesMeanTransports
  have ha₀ : 𝔫.cubeTest.a₀v = K'.a₀v := Hc.isOfMinimiser.a₀v_eq
  have ha₁ : 𝔫.cubeTest.a₁v = K'.a₁v := Hc.isOfMinimiser.a₁v_eq
  rw [← ha₁] at hε hν₁
  rw [← ha₀] at hν₀
  -- the numbers
  have hB₆ := Kd.B₆_nonneg
  have hCd₀ := zero_le_one.trans Kd.one_le_Cd
  have hB₃ := K'.B₃_nonneg
  have hε₁ := Hc.ε₁_pos.le
  have hsum : 0 ≤ (K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆)) * ε₁ := by positivity
  have hε₂ : 2 * ((C.L : ℝ) ^ 2 * (K'.B₃ * ε₁)) ≤ ε := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (le_max_right _ _) hsum).trans hAε)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hε₁) (by positivity)
  -- the links are regular; they do not read `Y₁`, which is empty here
  have hY₃W := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hYW
  have hY₂Y₃ := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) hD.second_subset_first
  have hun (Y) := CubeGrid.isUnion_unionSites (g := C.pi n ℓ.ord_le) Y
  have hcol : ℓ.HasChainCollars 𝔫.toBoundaryParams ∅ ((C.pi n ℓ.ord_le).unionSites Y₂)
      ((C.pi n ℓ.ord_le).unionSites Y₃)
        ((C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃)) :=
    { first := .inl ⟨CubeGrid.isUnion_empty, by simp [CubeGrid.enlargeSites_empty]⟩
      second := hD.enlargeSites_subset
      third := subset_rfl }
  obtain ⟨h₃, h₂⟩ := hlinks rfl h𝔫 Hc hK hN.hasSupportBackgroundField h𝔱.transport_eq
    (ha₁ ▸ hN.B₃_mul_a₁v_le) hCd (hun Y₂) (hun Y₃) hcol hYW
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hsum).trans hAε) hε hZ
  refine ⟨Hc.restrict_mem_regularFields_of_eq_chainNewMember hK hZ.restrict_base,
    fun hα hαc hreg ↦ ⟨Hc.isFirstCentre hK hN.hasSupportMovedMinimiser h𝔱 (Nat.ne_zero_of_lt hhn) hR
      hε₂ hε hν₀ hν₁ hνr hνb hD.first.isConn hYW hZ h₃.isRegularCentre
      (fun X hX _ b hb ↦ ?_) hα hαc hreg, fun {tΛ} hframe ↦
    Hc.isSecondCentre hK hN.hasSupportMovedMinimiser h𝔱 h1 hhn hR hε₂ hε hν₀ hν₁ hνr hνb hD.second
      (hD.enlargeSites_subset.trans hY₃W) (hρ.sdiff_chainNbhd_subset_supportPlus
        (hY₂Y₃.trans hD.subset_union_treatedRegion)) hZ h₂.isRegularCentre
      (fun X hX _ b hb ↦ ?_) hα hαc hreg hframe⟩, fun h₀ hr hB ↦ ?_⟩
  · rw [hZ.boxField_eq]
    exact H.boxesBackground_eq_boxPairBackgroundAt hK hsmall hVn hZ.restrict_base hX hb
  · rw [hZ.cutReference_eq]
    exact H.reference_eq_boxPairReferenceAt hK hsmall hVn hZ.restrict_base hX hb
  · exact { a₀v_le := (hν₀.trans ha₀).trans_le h₀
            radius_le := hZ.radius_eq.trans_le hr
            bound_mul_radius_le := by rwa [hZ.radius_eq, hZ.bound_eq]
            bound_mul_radius_reference_le := hB }

end CoreLean.WilsonLoop.Label.RChoice

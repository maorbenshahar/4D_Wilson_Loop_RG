module

public import CoreLean.WilsonLoop.Core.ChainCentreDomains

/-!
# The conditions of the first two configurations on the centre of the body

The Wilson part of a component `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:wilson-part`) is formed with a chain on the domains `𝖻_X^{∼1}` and `𝖻_X^{∼2}` whose centre is
the new background `U_n`.  This file proves at this centre the hypotheses of
`prop:first-configuration` and of `prop:second-configuration` on the reference field, in the form in
which `MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument` takes them.

One centre of the chain serves both configurations, and one centre `(M(U_n), U_n)` the reference
fields of both, with one radius `C_dε` and one bound `B₆`.  Two things stay hypotheses:
`lem:local-reference`(i), as `MinimiserConstants.IsLocalReferenceConstants`, and the gauge of the
box of `X` (`IsBoxFrame`), which in the Core is `lem:box-gauge`.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.IsNewBackgroundCentre.chainAt`: the field of the label does not
  matter for a centre formed at the new background.
* `CoreLean.WilsonLoop.Label.RChoice.exists_isFirstCentre_isSecondCentre`: the hypotheses on the
  reference field, at every centre of the body whose chain is formed at the new background.

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `lem:reference-field`,
  `lem:local-reference`, `lem:box-gauge`, `prop:chain-real`, `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- **The first two links do not read the field of the label** (Core, `def:chain-pair`(iii), (iv)):
if the chain of a centre of the body is formed at the new background, so is the chain with the field
of the label of a component. -/
theorem IsNewBackgroundCentre.chainAt {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {ρ : ℓ.RChoice} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
    {hρ : ρ.TreatsSmallOld P} {Kd : BackgroundFieldNumbers} {ε : ℝ} {V W₀ : Data G C.toScales}
    {VΛ Vn : GField G (C.cellNum n)} {Y₂ Y₃ : Finset (Site C.size)} {hG : G.LieInput}
    {𝒵 : ℓ.BodyCentre P G hG}
    (h : ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ 𝒵.chain)
    (f : ComponentFields C n P G) :
    ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn Y₂ Y₃ (𝒵.chainAt f) :=
  { h with }

/-- **The hypotheses of the first two configurations on the reference field hold at the new
background** (Core, `prop:first-configuration`, `prop:second-configuration`), for the domains
`𝖻_X^{∼2}` and `𝖻_X^{∼1}` of the body of a component `X`.  There are `c > 0` and `A ≥ 1`, depending
on `G`, `r_G` and `L` only, with the following property.  Let `prop:chain-regular` hold at the
fields of a term (`IsChainRegularTerm`), with the numbers of the chain; let `lem:local-reference`(i)
hold with the numbers `c_R` and `C_R`; let `A (B₃ + B₆C_d(1 + B₆))ε₁ ≤ ε` and `C'_dε ≤ a^v_1`; and
let the radius of the numbers `ν` be at most `C_dε`, and their bound `B₆`.

Let `𝒵` be a centre of the body with the centres `z` of the boxes and a chain formed at the new
background (`IsNewBackgroundCentre`), such as those of `lem:wilson-part`
(`IsNewBackgroundBodyCentre`).  Then at the chain with the fields `f` of a component, with the
centre `(M(U_n), U_n)` of the reference field for both configurations:

* `U_n ∈ 𝔘(B₃ε₁)`;
* for every `α' ≤ c_R` with `U_n ∈ 𝔘(α')`, for example `B₃ε₁`, the hypotheses of
  `prop:first-configuration` hold with the constant `C_Rα'`, and those of
  `prop:second-configuration` with the same constant, if the box of `X` has a gauge as in (b) of
  this proposition, with a constant `t_Λ`;
* the numbers are small (`ChainCentre.HasSmallNumbers`), if `a^v_0`, `C_dε` and `B₆C_dε` are. -/
theorem exists_isFirstCentre_isSecondCentre {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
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
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}, 𝒵.box = z →
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
        (ρ.boxesBackground 𝔫 R s P Vt) Vn (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) 𝒵.chain →
      SupportField.restrict (ℓ.chainNewSupport ρ.treated) 𝒵.chain.base ∈ regularFields
        (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG (K'.B₃ * ε₁) ∧
      ∀ f : ComponentFields C n P.toOperationParams G,
      (∀ {α' : ℝ}, 0 ≤ α' → α' ≤ cR →
        SupportField.restrict (ℓ.chainNewSupport ρ.treated) 𝒵.chain.base ∈ regularFields
          (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α' →
        hρ.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box
          ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩
            (𝒵.chainAt f) (CR * α') ∧
        ∀ {tΛ : ℝ}, (∃ w A', IsBoxFrame C.toScales G n ((1 + ν.βd) / 2) tΛ
          (ℓ.treatedBox P.toOperationParams X) 𝒵.chain.base.toConfig w A') →
        hρ.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X 1) 𝒵.box
          ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩
            (𝒵.chainAt f) (CR * α') tΛ) ∧
      ∀ {aᵥ : ℝ}, K'.a₀v ≤ aᵥ → Kd.Cd * ε ≤ aᵥ → Kd.B₆ * (Kd.Cd * ε) ≤ aᵥ →
        (𝒵.chainAt f).HasSmallNumbers
          ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩ ν.a₀v aᵥ := by
  obtain ⟨c, A, hc, hA, H⟩ := exists_isFirstCentre_isSecondCentre_of_areConfigDomains (G := G) hr L
  refine ⟨c, A, hc, hA, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ hT PN hN
    hCd hO hsmall cR CR hR ε hAε hε ν hν₀ hν₁ hνr hνb Vn hVn X hX 𝒵 hbox hchain
  subst hbox
  have H (f : ComponentFields C n P.toOperationParams G) :=
    H hCL h𝔫 hT hN hCd hO hsmall hR hAε hε hν₀ hν₁ hνr hνb hVn (hρ X hX).isActive.one_le_oldOrder
      (hρ X hX).oldOrder_lt (hρ.areConfigDomains_bodyCubes hX)
      (enlargeSites_bodyDomain.subset.trans (hρ.bodyDomain_subset_chainNewSupport hX le_rfl))
      (hchain.chainAt f)
  refine ⟨(H ⟨V, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩).1, fun f ↦ ⟨fun hα hαc hreg ↦ ?_, (H f).2.2⟩⟩
  obtain ⟨h₁, h₂⟩ := (H f).2.1 hα hαc hreg
  refine ⟨h₁, fun hframe ↦ h₂ fun X' hX' h ↦ ?_⟩
  obtain rfl := hρ.eq_of_subset_bodyCubes hX (by norm_num) hX' h
  exact hframe

end CoreLean.WilsonLoop.Label.RChoice

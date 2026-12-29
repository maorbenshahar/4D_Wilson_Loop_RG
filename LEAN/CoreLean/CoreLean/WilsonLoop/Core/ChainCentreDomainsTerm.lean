module

public import CoreLean.WilsonLoop.Core.ChainCentreDomainsThird
public import CoreLean.WilsonLoop.Core.ChainRealTerm
public import CoreLean.WilsonLoop.Core.TreatedBoxFrame

/-!
# The centre of the chain on its domains, at the fields of a term

`lem:third-exists` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) at the new background
`U_n` of an operation needs a centre of the chain there, for every triple of domains
`Y₁ ⊂ Y₂ ⊂ Y₃` of `def:chain-pair`.  This file finds one at the fields of a term, from

* `prop:chain-real` (`RChoice.exists_isChainRealTerm`), which gives the chain;
* the hypotheses of the first two configurations on the reference field
  (`RChoice.exists_isFirstCentre_isSecondCentre_of_areConfigDomains_of_boxGauge`);
* the regularity of the data of the third link
  (`RChoice.IsChainRegularTerm.exists_isRegularData_thirdLink_of_isChainDomains`);
* `lem:label-data-real`(i) in all components of `Y₁`
  (`MinimiserConstants.IsChainCentreConstants`).

## Main definitions

* `Label.RChoice.IsChainCentreTerm`: there are centres of the chain on all domains, at the fields of
  a term.

## Main statements

* `Label.RChoice.exists_isChainCentreTerm`: this holds where `prop:chain-regular` holds.

## References

* Core, `lem:third-exists`, `def:chain-pair`, `prop:chain-real`, `prop:first-configuration`,
  `prop:second-configuration`, `lem:label-data-real`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.RChoice

/-- **There are centres of the chain on all its domains, at the fields of a term** (Core,
`lem:third-exists`, `def:chain-pair`, `prop:chain-real`), for the data `V` of the label, the block
field `Vt`, centres `z` of the boxes, a transformation `v` into the gauge of the boxes and reference
data `W₀`, as in `RChoice.IsChainRealTerm`; the bound `e` of the plaquettes of the averages, the
number `ε` of the links, the numbers `ν` of the flows, and `ϑ₁`, `aᵥ`, `C_R`, `B_Λ` and `α`.

Let `V_n` be a field after the operation, and `U` a continuation of its new background `U_n`, which
lies in `𝔘(α)`.  For all domains `Y₁ ⊂ Y₂ ⊂ Y₃` of `def:chain-pair` whose last collar lies in
`W⁺ ∪ 𝒵`, and the fields `f X` of the term at `U` in the treated components `X ⊆ Y₁`, there are a
chain `Z` as in `prop:chain-real` and centres `𝒵` of the data of the label and of the boxes, with
which the condition of `lem:third-exists` on the centre holds at `U`
(`Label.AreSmallOld.IsChainCentreAt`), for `t = C_Rα`, `t_Λ = B_Λ((1 + β_d)/2) M α` and the centre
`(M(U), U)` of the reference field.  `Y₁` may contain any number of components.  In every treated
component, also outside `Y₁`,

* the fields of the term at `U` satisfy the hypotheses of `lem:label-data-real`
  (`Label.IsSmallOld.IsRealFields`): the plaquettes of `M^n(U)` are at most `e`, the field of the
  box is in `𝔤` and at most `δ'_n`, and the coordinates of the stage `j` are at most `δ'_j`;
* the centre of the box is that of `prop:box-pair` at `M^n(U)` and `e`, as in the hypotheses of
  `prop:first-configuration` on the boxes (`Label.IsBoxArgument`). -/
def IsChainCentreTerm {r : ℝ} {L : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (c₉ B₈ : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (ν : FlowNumbers) (ϑ₁ aᵥ e ε α CR : ℝ) (BΛ : ℝ → ℝ) (v : Site C.size → G.carrier)
    (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)},
  ρ.IsOperationField (P := P) 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V Vn → ∀ {U : GField G C.size},
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
    (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  SupportField.restrict (ℓ.chainNewSupport ρ.treated) U ∈ regularFields (hρ.chainNewSeq hL)
    (ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.hG α →
  ∀ {Y₁ Y : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
  ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
    ((C.pi n ℓ.ord_le).unionSites Y₃) Y →
  Y ⊆ ℓ.chainNewSupport ρ.treated → ℓ.AreConfigDomains ρ.treated ℓ.supportPlus Y₂ Y₃ →
  ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
  (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
    f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (V.gauge v) U) →
  ∃ (ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Z : ℓ.ChainCentre G)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG), 𝒵.chain = Z ∧
    (∀ X (hX : X ∈ ρ.treated), (hρ X hX).IsRealFields hL 𝔫 e (Data.averages 𝔫.cubeTest.hr U n)
        (V.gauge v) ((hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
          (V.gauge v) U).box ((hρ X hX).labelCoordinates hL 𝔫 (V.gauge v)) ∧
      𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ e
        (Data.averages 𝔫.cubeTest.hr U n)) ∧
    ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd ε
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (V.gauge v) (ρ.boxesBackground 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) P Vt) Vn U R
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
      ((C.pi n ℓ.ord_le).unionSites Y₃) ZX Z ∧
    hρ.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ e ε (CR * α)
      (BΛ ((1 + ν.βd) / 2) * (C.M * α)) ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * ε, Kd.B₆⟩
      ⟨Data.averages 𝔫.cubeTest.hr U, U, Kd.Cd * ε, Kd.B₆⟩ U Z

/-- **There are centres of the chain on all its domains, where `prop:chain-regular` holds** (Core,
`lem:third-exists`, `def:chain-pair`, `prop:chain-real`): there are `m₀`, `c > 0`, `A ≥ 1`,
`c_Λ > 0` and `B_Λ`, depending on `G`, `r_G` and `L`, with the following property.  Let the
hypotheses of `prop:chain-real` hold at the fields of a term (as in `exists_isChainRealTerm`), with
the bound of the chain for `ε`, and let `M ≥ L^{m₀}` and `R_n ≥ L`.  Let `c_R`, `C_R` be the numbers
of `lem:local-reference`(i), `ν` numbers of the flows with those of `thm:minimiser`, the bound `B₆`,
a radius of at most `C_dε` and `|β_d| < 1`, and let `e > 0` be small for the data of the label
(`MinimiserConstants.IsChainCentreConstants`).  Then for every `α ≥ 0` with `α ≤ c_R`,
`Mα ≤ c_Λ`, `C_Rα ≤ ϑ₁` and `2L²α ≤ e, a^v_1` there are the centres (`IsChainCentreTerm`). -/
theorem exists_isChainCentreTerm [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL₅ : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c A cΛ : ℝ) (BΛ : ℝ → ℝ), 0 < c ∧ 1 ≤ A ∧ 0 < cΛ ∧ (∀ β, 0 ≤ BΛ β) ∧
      ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM → ∀ {n : ℕ}, C.L ≤ C.R n → ∀ {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {c₉ B₈ B₃ ϑ εp εb αb : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      0 < a → a ≤ ε₁ → K'.B₃ * a ≤ α₀ → 0 ≤ α₁ →
      IsChainRegularTerm 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hρ hL B₃ ϑ εp εb αb a z Vt V K' Kd ε₁ α₀ Θ v
        W₀ →
      HasThirdLinkBound hρ 𝔫.toBoundaryParams hL
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        α₁ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      𝔫.ε (P.oldOrder n) ≠ ⊤ → P.δ' n ≤ 𝔫.cubeTest.r →
      1 ≤ P.oldOrder n → P.oldOrder n < n →
      -- the number `ε` of the links and those of the flows
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c') ≤ ε → Kd.Cd' * ε ≤ K'.a₁v →
      ∀ {ν : FlowNumbers}, ν.a₀v = K'.a₀v → ν.a₁v = K'.a₁v → ν.radius ≤ Kd.Cd * ε →
      ν.bound = Kd.B₆ → -1 < ν.βd → ν.βd < 1 →
      ∀ {aᵥ : ℝ}, K'.a₀v ≤ aᵥ → Kd.Cd * ε ≤ aᵥ → Kd.B₆ * (Kd.Cd * ε) ≤ aᵥ →
      -- the bound `e` of the plaquettes in the components
      ∀ {δ c₁₀' cX : ℝ}, K'.IsChainCentreConstants 𝔫.cubeTest.hr 𝔫.cubeTest.hG Kd eMc c₉ B₈ δ
        P.aStar c₁₀' cX →
      ∀ {e : ℝ}, 0 < e → (C.M : ℝ) ^ 16 * e ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * e ≤ 5 * c₁₀' →
      labelDataSize C P n δ e ≤ cX →
      -- the regularity `α` of the new background
      ∀ {cR CR : ℝ}, K'.IsLocalReferenceConstants 𝔫.cubeTest.hG eMc cR CR →
      ∀ {α ϑ₁ : ℝ}, 0 ≤ α → α ≤ cR → C.M * α ≤ cΛ → CR * α ≤ ϑ₁ →
      2 * ((C.L : ℝ) ^ 2 * α) ≤ e → 2 * ((C.L : ℝ) ^ 2 * α) ≤ K'.a₁v →
      IsChainCentreTerm hρ hL 𝔫 R c₉ B₈ z Vt V K' Kd ν ϑ₁ aᵥ e ε α CR BΛ v W₀ := by
  obtain ⟨c₁, A₁, hc₁, hA₁, Hreal⟩ := exists_isChainRealTerm (G := G) hr L
  obtain ⟨m₀, c₂, A₂, cΛ, BΛ, hc₂, hA₂, hcΛ, hBΛ, Hcentre⟩ :=
    exists_isFirstCentre_isSecondCentre_of_areConfigDomains_of_boxGauge (G := G) hr hG hL₅
  obtain ⟨c₃, A₃, hc₃, hA₃, Hlink⟩ :=
    IsChainRegularTerm.exists_isRegularData_thirdLink_of_isChainDomains (G := G) hr L
  obtain ⟨c₄, hc₄, Havg⟩ := IsChainRegularTerm.exists_averages_eq_field (G := G) hr L
  refine ⟨m₀, min (min c₁ c₂) (min c₃ c₄), max (max A₁ A₂) A₃, cΛ, BΛ, by positivity,
    le_max_of_le_left (le_max_of_le_left hA₁), hcΛ, hBΛ, ?_⟩
  intro C hCL hm₀ n hRn ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R c₉ B₈ B₃ ϑ εp εb αb z Vt V W₀
    v Θ ha haε haα hα₁ H hthird PN hN hCd hO hsm hεt hδr h1 hhn ε hAε hε ν hν₀ hν₁ hνr hνb hβ hβ₁ aᵥ
    haᵥ haᵥ₁ haᵥ₂ δ c₁₀' cX hK e he h16 h5 hsize cR CR hRf α ϑ₁ hα hαc hαΛ hαϑ hαe hαa Vn hVn U hU
    hreg Y₁ Y Y₂ Y₃ hY hYW hD f hf
  have hstage := hO.toIsStageSetting
  have hn : n ≠ 0 := by omega
  have hN' := hN.B₃_mul_a₁v_le
  simp only [le_min_iff] at hN'
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩ := hN'
  have hB₃ := K'.one_le_B₃
  have hε₁ : 0 ≤ ε₁ := ha.le.trans haε
  have hα₀ : 0 ≤ α₀ := (mul_nonneg (by linarith) ha.le).trans haα
  have hB₆ := Kd.B₆_nonneg
  have hCd₀ := Kd.Cd_nonneg
  have hc' := hN.c_pos
  have hB₂ := hN.isPos.B₂_nonneg
  have hCpf := hN.isPos.Cpf_nonneg
  have h₆ : Kd.B₆ * Kd.Cd * (1 + Kd.B₆) * ε₁ ≤ Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2 * ε₁ := by
    gcongr
    exact le_self_pow₀ (by linarith) two_ne_zero
  have h₇ : 0 ≤ Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c' := by positivity
  have hS : 0 ≤ (K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
      Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c' := by positivity
  have hbound {A' q : ℝ} (hA' : A' ≤ max (max A₁ A₂) A₃) (hA₀ : 1 ≤ A') (hq : q ≤
      (K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
        Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K'.B₃ + 4) * c') : A' * q ≤ ε :=
    (mul_le_mul_of_nonneg_left hq (by linarith)).trans
      ((mul_le_mul_of_nonneg_right hA' hS).trans hAε)
  -- the chain, the data of its third link and the first two configurations
  obtain ⟨ZX, Z, HZ, -⟩ := Hreal hCL h𝔫 hn ha haε haα hα₁ H hthird (hN.of_B₃_mul_a₁v_le hN₁)
    hstage hsm (hbound ((le_max_left _ _).trans (le_max_left _ _)) hA₁ le_rfl) hε hVn hY hYW hU
    (F := V) fun _ _ _ _ _ _ _ ↦ rfl
  have hlink := Hlink hCL h𝔫 hn ha haε haα hα₁ H hthird (hN.of_B₃_mul_a₁v_le hN₃) hCd hstage hsm
    (hbound (le_max_right _ _) hA₃ le_rfl) hε hVn hhn hY hYW (F := V) (fun _ _ _ _ _ _ _ ↦ rfl) HZ
  obtain ⟨-, h₁₂, h₃⟩ := Hcentre hCL hm₀ hRn h𝔫 H (hN.of_B₃_mul_a₁v_le hN₂) hCd hstage hsm hRf
    (hbound ((le_max_right _ _).trans (le_max_left _ _)) hA₂ (by rw [add_mul]; linarith)) hε hν₀ hν₁
    hνr hνb hβ hβ₁ hVn h1 hhn hD (hY.third.trans hYW) HZ.toIsNewBackgroundCentre
  obtain ⟨h₁, h₂⟩ := h₁₂ hα hαc hαΛ (by rw [HZ.base_eq]; exact hreg)
  have h₃ := h₃ haᵥ haᵥ₁ haᵥ₂
  rw [HZ.base_eq] at h₁ h₂ h₃
  -- the fields of the term
  have hmin := hstage.minimiserSetting.isMinimalOrbit
  have Hc := H.chainHyp hsm hVn
  have havg (X) (hX : X ∈ ρ.treated) := Havg hCL h𝔫 H hmin hN₄ hsm hVn hU hX
  have hplaq (X) (hX : X ∈ ρ.treated) :
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) e
        (Data.averages 𝔫.cubeTest.hr U n) :=
    (Hc.plaqSmallOn_averages hmin hα (hαa.trans_eq Hc.isOfMinimiser.a₁v_eq.symm) hreg hX).mono hαe
  have hreal (X) (hX : X ∈ ρ.treated) := H.isRealFields_newBackgroundFields hX hO hεt hδr
    (fun b hb ↦ (havg X hX b hb).2) (hplaq X hX)
  obtain ⟨𝒵, hchain, hbox, h⟩ := hK hstage.minimiserSetting hO.usesMeanTransports rfl he h16 h5
    hsize HZ (H.isInGaugeOfBoxes.isBoxAt) havg hplaq
    (fun X hX ↦ ⟨hf X hX, by
      rw [hf X hX]
      exact hreal X (mem_componentsIn.1 hX).1⟩)
    hε hlink h₁ h₂ h₃ hαϑ (mul_nonneg (hBΛ _) (mul_nonneg (Nat.cast_nonneg _) hα))
  rw [HZ.withThirdData_eq hY hYW] at h
  exact ⟨ZX, Z, 𝒵, hchain, fun X hX ↦ ⟨hreal X hX, hbox X⟩, HZ, h⟩

end Label.RChoice

end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.ThirdExistsDomains
public import CoreLean.WilsonLoop.Core.WilsonTailCentreExists

/-!
# The centre of the chain on its domains, at the new background

`lem:third-exists` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is for every domain `Y₁`
of the chain, with the fields of the term given in all treated components `X ⊆ Y₁`.  Its centre is
the condition `Label.AreSmallOld.IsChainCentreAt`.  This file proves that condition at the new
background `U_n` of an operation, for any number of components in `Y₁`.

The chain of the centre is that of `prop:chain-real` (`RChoice.IsNewBackgroundChainCentre`), formed
at centres `z` of the boxes with a bound `5ε_n` of the plaquettes and at the data of the label in
the gauge of the boxes.  The condition asks for the centres of `lem:label-data-complex`, with
another bound `ε` of the plaquettes.  Each component has its own centre of the data of the label and
of the box, so that the centres of the components are put together into one `Label.BodyCentre`; the
data of the label and the fields of the boxes at the two centres are equal, because the data read
the box through its reference field only.

## Main definitions

* `MinimiserConstants.IsChainCentreConstants`: the numbers with which there are centres of the
  chain, on all domains, at the new background of an operation.

## Main statements

* `Label.RChoice.IsNewBackgroundChainCentre.isThirdCentreAt`: the chain of the new background is a
  centre of the third link on `Y₁`, for all components in `Y₁` at once.
* `Label.AreSmallOld.exists_forall_isLabelCentreAt`: one centre for the data of the label in all
  components of a domain.
* `HasSupportMovedMinimiser.exists_isChainCentreConstants`: there are such numbers.

## References

* Core, `lem:third-exists`, `def:chain-pair`, `prop:chain-real`, `lem:label-data-real`(i),
  `lem:label-data-background`, `lem:label-data-complex`, `def:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ}
  {Y₁ : Finset (Site C.size)}

/-- **One centre for the data of the label in all components of a domain** (Core,
`lem:label-data-complex`): centres of the boxes and of the data of the label at `V` in the single
components `X ⊆ Y₁` give one centre, with any given chain, which has these data in every such
component, and whose centre of the box is that of `V` and `ε` in every component. -/
theorem AreSmallOld.exists_forall_isLabelCentreAt {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {V : GField G (C.cellNum n)}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (𝒵₀ : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (H : ∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁),
      ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG,
        h𝒳.IsLabelCentreAt hL 𝔫 R (mem_componentsIn.1 hX).1 𝒵 f K Kd c₉ B₈ ε V) :
    ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG, 𝒵.chain = 𝒵₀.chain ∧
      (∀ X, 𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) ∧
      ∀ X (hX : X ∈ ℓ.componentsIn 𝒳 Y₁),
        h𝒳.IsLabelCentreAt hL 𝔫 R (mem_componentsIn.1 hX).1 𝒵 f K Kd c₉ B₈ ε V := by
  classical
  choose 𝒵 h𝒵 using H
  refine ⟨{ 𝒵₀ with
    label := fun X ↦ if hX : X ∈ ℓ.componentsIn 𝒳 Y₁ then (𝒵 X hX).label X else 𝒵₀.label X
    box := fun X ↦ ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V },
    rfl, fun _ ↦ rfl, fun X hX ↦ ?_⟩
  obtain ⟨-, hdata, hcoord, hreg⟩ := h𝒵 X hX
  constructor <;> simp only [dite_eq_left hX]
  exacts [hdata, hcoord, hreg]

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

/-- **The chain of the new background is a centre of the third link on `Y₁`** (Core,
`lem:third-exists`, `def:chain-pair`(i), (v), `prop:chain-real`), for all treated components
`X ⊆ Y₁` at once.  Let `Z` be the chain formed at a continuation `U` of the new background, and `𝒵`
centres of the data of the label in these components at `M^n(U)`, for the fields of the term there.
Let the centres of the boxes in `z` and `𝒵` have the same outer field, which is the field of the
averages of `U`.  If the regular data of the third link of `Z` are regular with `ε_⋆`, then `Z` is a
centre of the third link: the data of the label in every component are those at its centre in
`𝒵`. -/
theorem IsNewBackgroundChainCentre.isThirdCentreAt {Va W₀ V₀ : Data G C.toScales}
    {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size} {Y₂ Y₃ : Finset (Site C.size)}
    {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}
    (H : ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs Va W₀ V₀ V₀ VΛ Vn U R
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁ Y₂ Y₃ ZX Z)
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (hf : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
        (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) V₀ U)
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    (H' : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      hρ.IsLabelCentreAt hL 𝔫 R (mem_componentsIn.1 hX).1 𝒵 f K Kd c₉ B₈ ε
        (Data.averages 𝔫.cubeTest.hr U n))
    (hz : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
      ℓ.AreBoxCentres P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (𝒵.box X))
    (hV : ∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
      ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X),
          Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = (z X).outer b.1 b.2 ∧
            C.complexAverages U.toConfig n b.1 b.2 = (z X).outer.toConfig b.1 b.2)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
      (Y₁ ∩ ℓ.chainNewSupport ρ.treated)
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data εs) :
    hρ.IsThirdCentreAt hL 𝔫 R Y₁ 𝒵 f K Kd c₉ B₈ ε εs U Z where
  base_eq := H.base_eq
  label := H'
  labelData_eq X hX := by
    obtain ⟨hdata, hcoord⟩ := (H.isLabelDataCentre X hX).data_eq_and_coord_eq
      (mem_componentsIn.1 hX).1 (hf X hX) (H' X hX) (hz X hX) (fun b hb ↦ (hV X hX b hb).1)
      fun b hb ↦ (hV X hX b hb).2
    rw [H.hasLabelData X hX, hdata, hcoord]
  oldField_eq X hX i hi _ b _ := by
    rw [H.oldField_eq, hf X hX]
    rfl
  isRegularData := hreg
  isCentreAt :=
    { data_eq := rfl
      restrict_field := (congrArg _ H.field₁_eq).trans (SupportField.restrict_extend _ _)
      radius_eq := H.radius_eq
      bound_eq := H.bound_eq }

end RChoice

end Label

open Label Label.RChoice in
/-- **The numbers with which there are centres of the chain on its domains** (Core,
`lem:third-exists`, `prop:chain-real`), for `δ`, `a = a_⋆`, `c₁₀'` and `c_X`, as in
`MinimiserConstants.IsWilsonTailCentreConstants`, which is for the body of one component.

Let `Z` be a chain formed at a continuation `U` of the new background of an operation, on domains
`Y₁`, `Y₂`, `Y₃`, with the centres `z` of the boxes and the radius `C_dε_⋆`.  Let `z X` be for every
treated component the centre of the box at a block field `Vt`, whose values on the bonds in `X` with
no end in the box are the averages of `U`, and let the plaquettes of the averages in `X` be at most
`ε`.  In the components `X ⊆ Y₁` let `f X` be the fields of the term at `U`, with the hypotheses of
`lem:label-data-real`.  Let the regular data of the third link of `Z` be regular with `ε_⋆`, and let
the hypotheses of the first two configurations on the reference field hold on `Y₃` and `Y₂`.  Then
there is a centre `𝒵` of the data of the label and of the boxes, formed with `ε`, in every component
at the averages of `U` for the boxes, with which the condition of `lem:third-exists` on the centre
holds (`Label.AreSmallOld.IsChainCentreAt`). -/
def MinimiserConstants.IsChainCentreConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ)
    (c₉ B₈ δ a c₁₀' cX : ℝ) : Prop :=
  ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}, P.aStar = a → ∀ {ε : ℝ}, 0 < ε →
    (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
    labelDataSize C P n δ ε ≤ cX →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {εs : ℝ}
      {Va W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
      {Y₁ : Finset (Site C.size)} {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
      {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G},
    ρ.IsNewBackgroundChainCentre 𝔫 hL hρ Kd εs Va W₀ V₀ V₀ VΛ Vn U R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y₁
      ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y₃) ZX Z →
    -- the boxes and the averages in all treated components
    ∀ {B₃ ϑ εp εb α : ℝ} {Vt : GField G (C.cellNum n)},
    (∀ X (hX : X ∈ ρ.treated),
      (hρ X hX).IsBoxAt hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) B₃ ϑ εp εb α (z X) Vt) →
    (∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
      Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = Vt b.1 b.2 ∧
        C.complexAverages U.toConfig n b.1 b.2 = Vt.toConfig b.1 b.2) →
    (∀ X ∈ ρ.treated, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
      (Data.averages 𝔫.cubeTest.hr U n)) →
    -- the fields of the term in the components in `Y₁`
    ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
    (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
      f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X)
          (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) V₀ U ∧
        (hρ X (mem_componentsIn.1 hX).1).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U n)
          (f X).old (f X).box ((hρ X (mem_componentsIn.1 hX).1).labelCoordinates hL 𝔫 V₀)) →
    Kd.Cd' * εs ≤ K.a₁v →
    IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁)
      (Y₁ ∩ ℓ.chainNewSupport ρ.treated)
      (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z).data εs →
    -- the hypotheses of the first two configurations
    ∀ {ν : FlowNumbers} {ϑ₁ aᵥ t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales},
    hρ.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₃ z Zr Z t →
    hρ.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z Zr₂ Z t tΛ →
    Z.HasSmallNumbers Zr ν.a₀v aᵥ → t ≤ ϑ₁ → 0 ≤ tΛ →
    ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG, 𝒵.chain = Z ∧
      (∀ X, 𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε
        (Data.averages 𝔫.cubeTest.hr U n)) ∧
      hρ.IsChainCentreAt hL 𝔫 R Y₁ Y₂ Y₃ 𝒵 f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U Z

open Label Label.RChoice in
/-- **The centres of the chain exist on its domains at the new background** (Core,
`lem:third-exists`, `prop:chain-real`, by `lem:label-data-real`(i) in every component of `Y₁`):
there are `a₀, δ > 0`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0` with the
property `MinimiserConstants.IsChainCentreConstants`. -/
theorem HasSupportMovedMinimiser.exists_isChainCentreConstants {r : ℝ} {L : ℕ} (hL28 : 28 ≤ L)
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Kd' : BackgroundFieldNumbers}
    {Q : LocalisedBackgroundConstants} (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧
      c₁₀' ≤ c₁₀ ∧ 0 < cX ∧ K.IsChainCentreConstants hr hG Kd eMc c₉ B₈ δ a c₁₀' cX := by
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isWilsonCentreAt hK hMc hc hb hQ
  obtain ⟨c₂, hc₂, hc₂le, Hbox⟩ := hS.exists_isBoxPairCentreAt_isBoxGaugeAt hL28 hK hMc hc hb
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, -, hcX, H⟩ := H a ha haa
  refine ⟨min c₁ c₂, cX, lt_min hc₁ hc₂, (min_le_right _ _).trans hc₂le, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P ρ hρ hPa ε hε h16 h5 hsize R z εs Va W₀ V₀ VΛ Vn U Y₁ Y₂ Y₃ ZX Z HZ B₃ ϑ
    εp εb α Vt HB hV hplaq f hf hεs hreg ν ϑ₁ aᵥ t tΛ Zr Zr₂ h₁ h₂ hsmall ht htΛ
  have hle₁ : 5 * min c₁ c₂ ≤ 5 * c₁ := by linarith [min_le_left c₁ c₂]
  have hle₂ : 5 * min c₁ c₂ ≤ 5 * c₂ := by linarith [min_le_right c₁ c₂]
  -- the centres of the data of the label, with those of the boxes; the other two do not matter
  obtain ⟨𝒵, hchain, hbox, Hlabel⟩ := AreSmallOld.exists_forall_isLabelCentreAt (h𝒳 := hρ)
    (hL := hL) (R := R) (K := K) (Kd := Kd) (c₉ := c₉) (B₈ := B₈) (ε := ε) (Y₁ := Y₁) (f := f)
    (V := Data.averages 𝔫.cubeTest.hr U n)
    ⟨Z, ZX, z, hρ.firstLink 𝔫.toBoundaryParams hL Z, hρ.firstLink 𝔫.toBoundaryParams hL Z⟩
    fun X hX ↦
      have ⟨𝒵, _, H'⟩ := H h𝔫 h𝔱 (h𝒳 := hρ) (hX := (mem_componentsIn.1 hX).1) hPa hε
        (h16.trans hle₁) (h5.trans hle₁) hsize
          (by rw [(hf X hX).1, IsSmallOld.starForms_newBackgroundFields]) (hf X hX).2 R
        ⟨Z, ZX, z, hρ.firstLink 𝔫.toBoundaryParams hL Z, hρ.firstLink 𝔫.toBoundaryParams hL Z⟩
      ⟨𝒵, H'.label⟩
  -- the two boxes of every component
  obtain ⟨tr, htr⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hz (X) (hX : X ∈ ρ.treated) :
      ℓ.AreBoxCentres P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (𝒵.box X) := by
    obtain ⟨hz', hu'⟩ := Hbox C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ tr htr.symm n ℓ P X
      (hρ X hX) ε hε (h16.trans hle₂) (h5.trans hle₂) _ (hplaq X hX) (R X)
    rw [← hbox X] at hz' hu'
    exact (HB X hX).areBoxCentres hz' hu' fun b hb ↦ by rw [hbox X]; exact (hV X hX b hb).1
  have hV₁ (X) (hX : X ∈ ρ.treated) (b)
      (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) :
      Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = (z X).outer b.1 b.2 ∧
        C.complexAverages U.toConfig n b.1 b.2 = (z X).outer.toConfig b.1 b.2 :=
    ⟨(hV X hX b hb).1.trans ((HB X hX).outer_eq hb).symm, (hV X hX b hb).2.trans
      (congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) ((HB X hX).outer_eq hb)).symm⟩
  have hV₂ (X) (hX : X ∈ ρ.treated) (b)
      (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) :
      Data.averages 𝔫.cubeTest.hr Z.base n b.1 b.2 = (z X).outer b.1 b.2 := by
    rw [HZ.base_eq]
    exact (hV₁ X hX b hb).1
  exact ⟨𝒵, hchain, hbox,
    { isThirdCentreAt := HZ.isThirdCentreAt (fun X hX ↦ (hf X hX).1) Hlabel
        (fun X hX ↦ hz X (mem_componentsIn.1 hX).1) (fun X hX ↦ hV₁ X (mem_componentsIn.1 hX).1)
          hreg
      star_le := hεs
      t_le := ht
      tΛ_nonneg := htΛ
      isFirstCentre := h₁.of_forall_areBoxCentres (fun X hX _ ↦ hz X hX) fun X hX _ ↦ hV₂ X hX
      isSecondCentre := h₂.of_forall_areBoxCentres (fun X hX _ ↦ hz X hX) fun X hX _ ↦ hV₂ X hX
      hasSmallNumbers := hsmall }⟩

end CoreLean.WilsonLoop

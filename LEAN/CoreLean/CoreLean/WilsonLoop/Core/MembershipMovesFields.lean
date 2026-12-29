module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsNumbers
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsProfile
public import CoreLean.WilsonLoop.Core.BoundaryFieldsInputsSecond

/-!
# The sources of the moves from the boundary fields — Core, `prop:membership-moves`

`prop:membership-moves` (Core) supposes `eq:boundary-field-condition` for the three boundary fields,
and `prop:boundary-fields` proves it.  Here the first two fields are composed at the first
configuration of the chain, with the numbers of `BoundaryScale.IsMoveScale`: the hypotheses
`move`, `first` and `second` of `Label.AreSmallOld.HasMoveSources` hold for the links whose data are
`𝔄`, `𝐇₃` and `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂`, as `Label.AreSmallOld.IsMovePair.links_of_moveSmallness` forms
them.  The condition for the third field, `Label.SuppliesThirdBoundary`, stays a hypothesis.

## Main statements

* `MinimiserConstants.SuppliesSecondBoundaryAt.hasMoveSources`: the sources of the moves.

## Implementation notes

The exponent is `β_d = 1/2`: the families of `LocalisationWalkConstants.IsSupplied` have the
exponent `1/2`, the function of the second field needs `1/2 ≤ β_d`, and the condition for `β_d`
follows from that for the exponent of the families only if `β_d` is not larger.

## References

* Core `prop:membership-moves`, `prop:boundary-fields`, `eq:boundary-field-condition`,
  `eq:factor-field`, `eq:move-condition`, `lem:first-frame-admissible`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid SequenceIndex SmallFieldBlocks Transports
open scoped Label

variable {L N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {r : ℝ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **The sources of the moves of the chain from the first two boundary fields** (Core
`prop:membership-moves`, `prop:boundary-fields`).  Let the scale have the numerical hypotheses
`IsMoveScale` at the radii `ρ` of the constructions, with `b ≤ c_∂ν₁`, `c_∂ = 1/1368`, and let `U`
be the gauge field of a base for the chain.  Let `𝔶₃`, `k₃` be a first configuration with the
constant `K₁` and the number `ς₃`; let the current of the base have the forms `F₀`
(`IsConstructionPair.exists_forms`); let the reference data `V₀[𝐔]` be formed in all components in
`Y₃`.  Let `𝔄` be a factor field with the bound `σ2^{-(n-i)}ρ_{0,i}`, `96L⁴σ ≤ ν₁`, let `𝐇₃` satisfy
the conclusion of the first field (`SuppliesFirstBoundary.of_explicitConditions`), and let `𝐇₂` be
the second field in the frame of the first configuration.  If the third boundary field satisfies
`eq:boundary-field-condition`, the links with the data `𝔄`, `𝐇₃` and `Ad_{k₃}⁻¹𝐇₂` have the sources
of `prop:membership-moves`. -/
theorem MinimiserConstants.SuppliesSecondBoundaryAt.hasMoveSources
    {W : LocalisationWalkConstants L} {ν : FlowNumbers} {C₂₄ a₁ c K₁ K𝔟 C₃₇ : ℝ}
    (H : K.SuppliesSecondBoundaryAt hr hG W ν eMc C₂₄ a₁ c K₁ K𝔟 C₃₇)
    {B : BoundaryFieldNumbers} (hC₂₄ : (B.C₂₄ : ℝ) = C₂₄) (hK𝔟 : (B.K𝔟 : ℝ) = K𝔟)
    (hC₃₇ : (B.C₃₇ : ℝ) = C₃₇) (hK₁ : 0 ≤ K₁) (hframe : K₁ ≤ B.frame)
    (hC₂₆ : 5125 * (N : ℝ) ≤ B.C₂₆) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {Y₃ Y₂ Y₁ : Finset (C.pi n ℓ.ord_le).Idx} {Wp T : Finset (Site C.size)}
    (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃)
    (hcol : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).HasCollar
      ((C.pi n ℓ.ord_le).unionSites Y₃))
    -- the numbers
    (S : BoundaryScale B W C.M n) {ρ : EvaluationRadii} {c' C₃ ν₁ σ : ℝ}
    (hS : S.IsMoveScale N ρ c c' C₃) (hC₃ : 0 ≤ C₃) (hb : S.b ≤ ν₁ / 1368) (hν₁ : 0 ≤ ν₁)
    (hprof : HasMoveProfile C n ν.rate ρ.ρ₀) (hσ : 0 ≤ σ) (hσν : 96 * (C.L : ℝ) ^ 4 * σ ≤ ν₁)
    (hβ : ν.βd = 1 / 2)
    -- the centres and the base
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
    {Z : ℓ.ChainCentre G} (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Zr Z S.t) (hZ₀ : 0 ≤ Z.bound)
    (hpol : Z.HasSmallPolydisc ν.a₀v a₁)
    (hz : ∀ X ∈ 𝒳, X ⊆ Y₃ → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {s' sℝ : Set E'}
    {F : E' → Form1 N C.size} {KΛ : ℝ}
    (hbase : h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν Y₁ Y₂ Y₃ T s' sℝ Z.base F KΛ S.t S.τ)
    (hKΛ : KΛ * C.M * S.t ≤ S.tΛ)
    -- the first configuration
    {Cfl Cl e : ℝ} {V : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hout : h𝒳.IsFirstOutput hL 𝔫 R s ν Y₃ Y₂ z Zr Z Wp Cfl Cl e K₁
      (C₂₄ * (C.M : ℝ) ^ 7 * S.ε) S.τ S.link V 𝔄 A h₀ y₃ k₃)
    (href : ∀ X ∈ 𝒳, X ⊆ Y₃ → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2)
    {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ)
      ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
      ((C.pi n ℓ.ord_le).unionSites Y₃)
      fun b ↦ current (C.spacing 0 : ℂ) hG V.config b.1.1 b.1.2)
    (hs₀ : ∀ m ≤ n, F₀.IsOfSizeOn
      ((SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y₃) Z.base).extend 1).toConfig
      ((C.pi n ℓ.ord_le).unionSites Y₃)
      (layerOf (h𝒳.chainNewSeq hL).Ω n ((C.pi n ℓ.ord_le).unionSites Y₃) m) m ν.βd (ρ.ρ₀ m))
    -- the field of the move
    {ι : Type*} {f : ι → Form1 N C.size} {l : List ι}
    (h𝔄 : IsFactorField G ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X f l n
          (fun i ↦ σ * (1 / 2) ^ (n - i) * ρ.ρ₀ i) 𝔄)
    -- the first field
    {β₃ : ℝ} (hβ₃ : 1 / 2 ≤ β₃) (hH₃ : (h𝒳.firstSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundarySmall β₃ Z.base.toConfig A.form₃
        ((C.pi n ℓ.ord_le).unionSites Y₃) (7 * (C.L ^ eMc * C.L ^ n)) n S.b S.ρ)
    -- the second field
    (hA : S.A.Supplies hG C.L)
    (hwalk : S.A.IsWalkFor outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] n (200 * L) W.w)
    {hw : W.w ≤ 𝔫.toBoundaryParams.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG C.eM n S.κ}
    (hE : W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E) {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃)
      (Cubes.shrink 1 Y₃) s₂)
    (hH₂ : A.form₂ = h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E A.cutReference A.config
      (V.pairFrame y₃ k₃ (V.movedForms hG ((SupportField.restrict (h𝒳.firstSetting
        𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig y₃ F₀
          ((C.pi n ℓ.ord_le).unionSites Y₃))))
    -- the links and the third field
    {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N C.toScales}
    (hχ₃ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₃) χ₃)
    (hχ₂ : IsLayerCutoff C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ n
      ((C.pi n ℓ.ord_le).unionSites Y₂) χ₂)
    (hJ₃ : J₃.fluctuation = 𝔄) (hJ₃' : J₃.outer = A.form₃)
    (hJ₂ : J₂.outer = AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂)
    (third : h𝒳.BoundaryProfile hL 𝔫 ν ρ.ρ₀ ν₁ Y₁
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁))
      ((SupportField.restrict (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y₁)).X Z.base).extend 1).toConfig χ₁ J₁.outer) :
    h𝒳.HasMoveSources hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ ρ.ρ₀ ν₁ := by
  have hMc : 𝔫.toBoundaryParams.eMc = eMc := h𝔫.eMc_eq
  have hmono : MonotoneOn ρ.ρ₀ (Set.Iic n) := fun i _ j hj hij ↦ hprof.mono i j hij hj
  have hρ₀ (i : ℕ) (_ : i ≤ n) : 0 ≤ ρ.ρ₀ i := (ρ.ρ₀_pos i).le
  have hdef := hout.isCubeFieldDefined_of_scale hK₁ hframe hC₂₆ h𝔫.L_eq
    hD.first.subset_of_nonempty_inter S (h𝔫.L_eq ▸ hS.frame_le) hbase.first.reference
    (fun i hi ↦ by rw [hS.radii]; exact hS.mono i hi) hA hwalk hβ.ge (by rw [hβ]; norm_num)
    hF₀ (by rw [hS.radii]; exact hs₀) hE hs
  have h₂ := (H hC₂₄ hK𝔟 hC₃₇ h𝔫 hD hcol S hS.scale_le (hS.eps_pos hC₃).le hZ hZ₀ hpol hout hz
    (fun X hX hXY ↦ by
      obtain ⟨tΛ, ht, v, A₀, h⟩ := hbase.boxes X hX hXY
      exact ⟨v, A₀, h.mono_const (ht.trans hKΛ)⟩) href hE _ s₂ hdef).2
    (.ofSeqOn outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] univ) rfl
  rw [hS.radii, ← hH₂] at h₂
  rw [hS.radii, ← hMc] at hH₃
  refine ⟨hprof, by rw [hβ]; norm_num, hν₁,
    Label.AreSmallOld.moveSource_le_of_isFactorField hprof hσ hσν (hJ₃ ▸ h𝔄), ?_, ?_, third⟩
  · rw [hJ₃']
    exact Label.AreSmallOld.boundaryProfile_first hH₃ hχ₃ (by rw [hβ]; norm_num)
      (hβ.trans_le hβ₃) hρ₀ hmono S.hb.1 hb
  · rw [hJ₂]
    exact Label.AreSmallOld.boundaryProfile_second hD.second.subset_of_nonempty_inter h₂ hχ₂
      (by rw [hβ]; norm_num) (by rw [hβ, hE.β_eq]) hρ₀ hmono S.hb.1 hb

end CoreLean.WilsonLoop

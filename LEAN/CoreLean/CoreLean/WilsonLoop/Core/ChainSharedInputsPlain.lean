module

public import CoreLean.WilsonLoop.Core.ChainFarSupported
public import CoreLean.WilsonLoop.Core.PlainChainLinks
public import CoreLean.WilsonLoop.Core.ChainSecondSource

/-!
# The prescriptions of the chain and the plain chain

## Main statements

* `LinkMaps.IsFor.eval_centre_eq` compares evaluations over the same reference centre.
* `AreChainLinks.prescribes_plainSecond` and `AreChainLinks.prescribes_plainThird`
  identify the plain prescriptions on the localised domains.
* `IsSecondSource.prescribes` restores the reference transformation in the second link.
* `IsSecondConfig.prescribes_third` identifies the third prescription off the components.

## References

Core `def:plain-chain`, `eq:link-data`, `prop:second-configuration`,
`prop:third-configuration`, `lem:chain-far`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- The reference centre survives evaluation, also for distinct maps with
different arguments, cut-offs and bounds (Core `lem:chain-far`). -/
theorem LinkMaps.IsFor.eval_centre_eq {M Mp : LinkMaps N S G} {Z : MinimiserCentre G S}
    {t tp : ℝ} {χ χp : Site S.size → ℝ} (hp : Mp.IsFor Z tp χp) (h : M.IsFor Z t χ)
    {τ s τp sp : ℝ} {J Jp : LinkArgument N S} :
    (Mp.eval τp sp Jp).centre = (M.eval τ s J).centre :=
  hp.centre_eq.trans h.centre_eq.symm

/-- Core `def:plain-chain`: the preceding fluctuation is kept, and the three
additional sources vanish. -/
def LinkArgument.plain (B : FlowBase N S) (A : Form1 N S.size) : LinkArgument N S :=
  ⟨B, A, 0, 0, fun _ _ _ ↦ 0⟩

/-- The prescription of `def:plain-chain` has no extra sources. -/
theorem LinkArgument.plain_isPlain (B : FlowBase N S) (A : Form1 N S.size) :
    (LinkArgument.plain B A).IsPlain := ⟨rfl, rfl, rfl⟩

variable [NeZero N] [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LocalisedSetting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he 27 he' 27} {n : ℕ} {Y : Finset (Site S.size)}
  {r ϑf ϑ η : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {U : SupportField G 𝔖.X} {Λ : LinkObjects N S G}
  {Z : MinimiserCentre G S} {d : ℕ} {hd : d ≤ S.mT} {D : DomainSeq S d hd 27}
  {F V : Config N S.size} {T : Finset (Site S.size)} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [CompactSpace G.carrier] in
/-- Core `def:plain-chain`: the only term in the size of a plain argument
is the weighted norm of the preceding fluctuation. -/
theorem IsFlowBase.isLinkArgument_plain {B : FlowBase N S} {A : Form1 N S.size}
    {τ m : ℝ} (hb : 𝔖.IsFlowBase hG ν U Z τ B)
    (ha : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC)
    (hbs : S.IsSmallForm (bondsIn 𝔖.X) (1 / 2048) B.form)
    (has : S.IsSmallForm (bondsIn 𝔖.X) (1 / 2048) A)
    (hm : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A x ≤ m) :
    𝔖.IsLinkArgument n Y hG ν U Z τ m (LinkArgument.plain B A) := by
  have hz := (G.lieCSubmodule hG).zero_mem
  refine ⟨hb, ha, fun _ _ ↦ hz, fun _ _ ↦ hz, fun _ _ _ _ _ ↦ hz, fun _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ ↦ rfl, ⟨hbs, has, .zero (by norm_num), .zero (by norm_num)⟩, m, 0,
    (add_zero m).le, fun x hx ↦ ?_, le_rfl,
    fun _ _ _ _ _ ↦ norm_zero.le⟩
  change _ + 𝔖.unitNormOn 𝔖.plusSites _ _ 0 _ +
    𝔖.unitNormOn (𝔖.boundarySites n Y) _ _ 0 _ ≤ _
  rw [unitNormOn_zero, unitNormOn_zero, add_zero, add_zero]
  exact hm x hx

/-- In a plain link both parts of the prescription are the averages of
the preceding configuration, in the gauge of its frame. -/
theorem prescribes_plain (hrf : 𝔖.IsReferenceCentre hr hG ν U Λ.centre)
    (hc : 𝔖.IsLinkCentre hr hG ν ϑf U 1 Z) (hp : Λ.argument.IsPlain)
    (hs : Λ.size + η ≤ ϑ)
    (hk : ∀ x ∈ 𝔖.Y, k (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(k (bc 𝔖.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hV : EqOnBondsIn T V (Λ.argument.before.gauge k))
    (hcell : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      S.bondCells hi b ⊆ T)
    (ha : D.AgreeOnInner 𝔖.D' 𝔖.Y F V) :
    𝔖.Prescribes n Y hr hG ν ϑf ϑ U Λ Z (D.linkData (S.complexAverages F) 0 V) 1 := by
  refine ⟨hrf, hc, k, η, hs, hk, ?_⟩
  intro i hi b hb hbY
  have heq : D.linkData (S.complexAverages F) 0 V i b.1 b.2 =
      S.complexAverages V i b.1 b.2 := by
    by_cases h : b ∈ D.layerBonds i hi
    · rw [DomainSeq.linkData_of_mem hi h, ha i hi b hb hbY h]
    rw [DomainSeq.linkData_of_notMem hi h, DomainSeq.gaugedMove_zero,
      Scales.complexAverages_of_le _ hi]
  rw [heq, hp.linkData_eq, ComplexData.transform, dite_eq_left hi,
    Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi,
    Scales.complexAverage_congr (hV.mono (hcell i hi b hb hbY)), Scales.complexAverage_gauge,
    Pi.one_apply, Pi.one_apply, mul_one, mul_one]
  rfl

end LocalisedSetting

namespace Label.AreSmallOld

open CubeGrid Blocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Zp : PlainCentre G C.toScales} {A : ℓ.ChainArguments N}
  {Λ₁ Λ₂ Λp₁ Λp₂ Λp₃ : LinkObjects N C.toScales G}
  {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "p₃" => plainFirst h𝒳 𝔟 hL ℓ.supportPlus D₃ Zp A.config
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL D₂
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁
local notation "c₃" => firstConfig h𝒳 𝔟 hL ℓ.supportPlus D₃ Z A
local notation "O" => outerSeq[h𝒳, hL, 𝔟]
local notation "V₂" => DomainSeq.linkData O
  (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂ c₃
local notation "Vp₂" => DomainSeq.linkData O (C.complexAverages A.config) 0 p₃
local notation "c₂" => secondConfig h𝒳 𝔟 hL ℓ.supportPlus D₂ D₃ Z A
local notation "p₂" => plainSecond h𝒳 𝔟 hL ℓ.supportPlus D₂ D₃ Zp A.config
local notation "V₁" => DomainSeq.linkData ℓ.toDomainSeq
  (Z.pairLabelData P.toOperationParams 𝒳 A D₁) A.form₁ c₂
local notation "Vp₁" => DomainSeq.linkData ℓ.toDomainSeq (C.complexAverages A.config) 0 p₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

variable {η K ς : ℝ} {k₃ k₂ g h : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The box terms of Core `eq:first-smallness` at the two powers of `M`
in the construction of the first configuration. -/
theorem first_box_add_error_le {B₈ ε : ℝ} {p : ℕ}
    (hB : 0 ≤ B₈) (hε : 0 ≤ ε) (hp : p ≤ 7) :
    6400 * B₈ * (C.M : ℝ) ^ p * ε + 2 * (12800 * B₈ * (C.M : ℝ) ^ 7 * ε) ≤
      32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by
  have hM := C.one_le_cast_M
  have h : 6400 * B₈ * (C.M : ℝ) ^ p * ε ≤ 6400 * B₈ * (C.M : ℝ) ^ 7 * ε := by
    gcongr
  linarith only [h]

/-- The two first-link sizes used in `IsBasedLinkChain.exists_chainFarInputs`.
The actual link uses `m + e` and reserves `2η` for the box transformations.
The plain link uses `m` alone (Core `eq:first-smallness`, `def:plain-chain`). -/
theorem IsFirstArgument.exists_link_sizes
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} {c₉ B₈ ρ B₆ C₃ τ ε ϑ₁ e : ℝ}
    {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Zr Z 𝔫.cubeTest.hr c₉ B₈ ρ B₆ C₃
      t τ ε ϑ₁ B 𝔄 A' A)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Zr Z t)
    (hY : ℓ.IsConfigDomain 𝒳 Y₃)
    (hb : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y₃ z Z A.config e η h₀)
    (he : 0 ≤ e) (hη : 0 ≤ η) (hϑ : ϑ₁ ≤ ϑ)
    (hbox : e + 2 * η ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε) :
    ∃ m : ℝ, m + e + 2 * η ≤ ϑ ∧ m ≤ ϑ ∧ τ ≤ ϑ ∧
      (𝔖₃).IsLinkArgument n D₃ (𝔟).hG ν U₃ Zr τ (m + e)
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃) ∧
      (𝔖₃).IsLinkArgument n D₃ (𝔟).hG ν U₃ Zr τ m (LinkArgument.plain B 𝔄) ∧
      A.config = (LinkArgument.plain B 𝔄).before := by
  obtain ⟨m, hm, hle⟩ := hA.exists_le
  have ht := hZ.nonneg hY.isConn.nonempty
  have hτ := hA.nonneg hY.isConn.nonempty
  have hm₀ := hm.nonneg hY.isConn.nonempty
  refine ⟨m, by linarith, by linarith, by linarith,
    isLinkArgument_firstLinkArgument hY.subset_of_nonempty_inter hA he hb.exponent hm,
    hA.isFlowBase.isLinkArgument_plain hA.fluctuation_mem hA.base_small hA.fluctuation_small
      (fun x hx ↦ ?_), hA.config_eq⟩
  exact (le_add_of_nonneg_right LocalisedSetting.unitNormOn_nonneg).trans (hm x hx)

section Plain

variable (H : h𝒳.AreChainLinks hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λp₁ Λp₂ Λp₃)

include H in
/-- The plain prescription in `IsBasedLinkChain.exists_chainFarInputs`.
The first frame is used only on `D₃`. -/
theorem AreChainLinks.prescribes_plainSecond (hp : Λp₂.argument.IsPlain)
    (hrf : (𝔖₂).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₂ Λp₂.centre)
    (hc : (𝔖₂).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₂ 1 (h𝒳.plainLink₂ 𝔟 hL Zp))
    (hconfig : Λp₂.argument.config = Λp₃.argument.config)
    (h₃ : IsFrame G (C.spacing 0 : ℂ) D₃ Λp₃.argument.config p₃
      (expMul (C.spacing 0 : ℂ) Λp₃.field Λp₃.argument.config) k₃)
    (hs : Λp₂.size + η ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₂).Y, ‖(k₃ (bc (𝔖₂).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (ha : (O).AgreeOnInner (𝔖₂).D' (𝔖₂).Y A.config p₃) :
    (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λp₂ (h𝒳.plainLink₂ 𝔟 hL Zp) Vp₂ 1 := by
  have hV : EqOnBondsIn D₃ p₃ (Λp₂.argument.before.gauge k₃) := by
    rw [LinkArgument.before, hconfig, ← H.field₃_eq]
    exact h₃.eq_gauge
  refine LocalisedSetting.prescribes_plain hrf hc hp hs
    (fun x hx ↦ ⟨h₃.mem_complexified _ ?_, hk x hx⟩) hV ?_ ha
  · have hΩ : (𝔖₂).D'.Ω 1 ⊆ D₂ := by
      change (h𝒳.outerSeqOn 𝔟 hL D₂).Ω 1 ⊆ D₂
      rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le H.one_le]
      exact inter_subset_right.trans (minimalDomain_subset (by decide))
    exact H.subset₂₃ ((𝔖₂).D'.bc_mem_of_Ω_one_subset hΩ (mem_sdiff.1 hx).1)
  · intro i hi b hb hbY
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hb
    have hU : (C.cells i hi).IsUnion D₂ :=
      (isUnion_unionSites Y₂).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    exact (C.bondCells_subset hi hU (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1).trans H.subset₂₃

include H in
/-- The plain prescription in `IsBasedLinkChain.third_representatives`.
Only the part of the second frame outside the hole is needed. -/
theorem AreChainLinks.prescribes_plainThird (hp : Λp₁.argument.IsPlain)
    (hrf : (𝔖₁).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₁ Λp₁.centre)
    (hc : (𝔖₁).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₁ 1 (ℓ.plainLink₁ 𝔟 Zp))
    (hconfig : Λp₁.argument.config = Λp₂.argument.config)
    (h₂ : IsFrame G (C.spacing 0 : ℂ) (𝔖₂).Y Λp₂.argument.config p₂
      (expMul (C.spacing 0 : ℂ) Λp₂.field Λp₂.argument.config) k₂)
    (hs : Λp₁.size + η ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, ‖(k₂ (bc (𝔖₁).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : ℓ.toDomainSeq.AgreeOnInner (𝔖₁).D' (𝔖₁).Y A.config p₂) :
    (𝔖₁).Prescribes n D₁ (𝔟).hr (𝔟).hG ν ϑf ϑ U₁ Λp₁ (ℓ.plainLink₁ 𝔟 Zp) Vp₁ 1 := by
  have hV : EqOnBondsIn (𝔖₂).Y p₂ (Λp₁.argument.before.gauge k₂) := by
    rw [LinkArgument.before, hconfig, ← H.field₂_eq]
    exact h₂.eq_gauge
  have hsub : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff H.subset₁₂ subset_rfl
  have hcol' := hcol.of_Ω_one_subset (thirdSetting_Ω_subset_secondSetting
    (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) H.subset₁₂ 1)
  have hcells := hcol'.containsLayerBlocks
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _))
  exact LocalisedSetting.prescribes_plain hrf hc hp hs
    (fun x hx ↦ ⟨h₂.mem_complexified _ ((𝔖₁).D'.bc_mem_of_Ω_one_subset
      hcol'.Ω_one_subset (hsub hx)), hk x hx⟩) hV
    (fun i hi b hb hbY ↦ hcells i hi b hb (hsub (Scales.mem_bondsWithin.1 hbY).1)
      (hsub (Scales.mem_bondsWithin.1 hbY).2)) ha

include H in
/-- Both prescriptions at a common background (Core, remark after
`def:plain-chain`). The frames have identity transformations, so the entire
threshold is available to each link. -/
theorem IsPlainChainOf.prescribes {F : GField G C.size}
    (h : h𝒳.IsPlainChainOf 𝔟 hL ℓ.supportPlus D₁ D₂ D₃ Zp A.config F)
    (hU : EqOnBondsIn D₃ A.config F.toConfig)
    (hWp₃ : D₃ ⊆ ℓ.supportPlus ∪ ℓ.treatedRegion 𝒳) (hWp₂ : (𝔖₂).Y ⊆ ℓ.supportPlus)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hr₂ : (𝔖₂).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₂ Λp₂.centre)
    (hr₁ : (𝔖₁).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₁ Λp₁.centre)
    (hc₂ : (𝔖₂).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₂ 1 (h𝒳.plainLink₂ 𝔟 hL Zp))
    (hc₁ : (𝔖₁).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₁ 1 (ℓ.plainLink₁ 𝔟 Zp))
    (hp₂ : Λp₂.argument.IsPlain) (hp₁ : Λp₁.argument.IsPlain)
    (hu₃ : Λp₃.argument.config = F.toConfig) (hu₂ : Λp₂.argument.config = F.toConfig)
    (hu₁ : Λp₁.argument.config = F.toConfig)
    (hy₃ : Λp₃.field = 0) (hy₂ : Λp₂.field = 0)
    (hs₂ : Λp₂.size ≤ ϑ) (hs₁ : Λp₁.size ≤ ϑ) :
    (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λp₂ (h𝒳.plainLink₂ 𝔟 hL Zp) Vp₂ 1 ∧
    (𝔖₁).Prescribes n D₁ (𝔟).hr (𝔟).hG ν ϑf ϑ U₁ Λp₁ (ℓ.plainLink₁ 𝔟 Zp) Vp₁ 1 := by
  obtain ⟨ha₂, ha₁⟩ := h.agreeOnInner hU hWp₃ hWp₂ H.subset₁₂ H.subset₂₃ hcol
  obtain ⟨hf₃, hf₂, -⟩ := h.isFrame (C.spacing 0 : ℂ)
  rw [inter_eq_left.2 hWp₃] at hf₃
  rw [inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) (T := D₂) hWp₂] at hf₂
  refine ⟨H.prescribes_plainSecond (k₃ := 1) (η := 0) hp₂ hr₂ hc₂
    (hu₂.trans hu₃.symm) ?_ (by simpa using hs₂) (by simp) ha₂,
    H.prescribes_plainThird (k₂ := 1) (η := 0) hp₁ hr₁ hc₁
    (hu₁.trans hu₂.symm) ?_ (by simpa using hs₁) (by simp) hcol ha₁⟩
  · rw [hu₃, hy₃, expMul_zero_left]
    exact hf₃
  · rw [hu₂, hy₂, expMul_zero_left]
    exact hf₂

end Plain

omit [NeZero N] [CompactSpace G.carrier] in
/-- Core `lem:chain-far`: the reference transformation for the second link
is trivial off the boxes when the box transformations are extended by one. -/
theorem secondReference_of_notMem_box
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hoff : ∀ X ∈ 𝒳, ∀ y ∉ (C.cells n ℓ.ord_le).pointsIn
      (ℓ.treatedBox P.toOperationParams X), h₀ X y = 1)
    {x : Site C.size} (hx : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳) :
    h𝒳.secondReference 𝔟 hL D₃ h₀ v x = 1 := by
  rw [secondReference, ite_eq_right (fun h ↦ hx (h𝒳.chainReducedRegion_subset_treatedBoxRegion h))]
  refine h𝒳.glueTransform_of_notMem_box (fun X hX _ y hy ↦
    congrArg Subtype.val (hoff X hX y hy)) ?_
  rwa [bc_firstSetting_mem_iff h𝒳.isUnion_treatedBoxRegion]

/-- Core `prop:second-configuration`(iii), extracting the transformation at the
determining points from its factorisation throughout `D₂`. -/
theorem IsSecondSource.prescribes
    (hsrc : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς Λ₂.argument h g)
    (hrf : (𝔖₂).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₂ Λ₂.centre)
    (hc : (𝔖₂).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₂ g (h𝒳.secondLink 𝔟 hL Z))
    (hs : Λ₂.size + K * ς ≤ ϑ)
    (hdata : ∀ i hi, ∀ b ∈ (𝔖₂).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₂).Y →
      V₂ i b.1 b.2 = ((𝔖₂).linkData n D₂ Λ₂.argument).transform h i b.1 b.2) :
    (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λ₂ (h𝒳.secondLink 𝔟 hL Z) V₂ g := by
  refine ⟨hrf, hc, fun x ↦ h x * (g x)⁻¹, K * ς, hs, ?_, ?_⟩
  · intro x hx
    have hbc : bc (𝔖₂).D'.toDomSeq x ∈ D₂ := by
      refine (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₂) <|
        DomainSeq.sc_le_of_notMem ?_).2 (mem_sdiff.1 hx).1
      rw [secondSetting_D', outerSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
      exact notMem_empty _
    obtain ⟨w, hw, hw', he⟩ := hsrc.transform _ hbc
    simp only [he, mul_inv_cancel_right]
    exact ⟨hw, hw'⟩
  · simpa only [inv_mul_cancel_right] using hdata

/-- The size before enlarging the argument bound to the threshold of the link.
The second half of the allowance is for the transformation in
`prop:second-configuration`(iii). -/
theorem second_size_add_error_le (hK : 0 < K) (hς : 0 ≤ ς)
    (hs : C.M * ς ≤ ϑ / (2 * K)) : K * (C.M * ς) + K * ς ≤ ϑ := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have he := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hς hM) hK.le
  linarith only [he, (le_div_iff₀ (by positivity : 0 < 2 * K)).1 hs]

open AverageHolo

/-- Core `prop:second-configuration` at the pair. The argument, transformation,
size and row identities come from the same choice of the source constants. -/
theorem exists_prescribesSecond {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ),
      ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
      {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G},
      1 ≤ P.oldOrder n → P.oldOrder n < n → ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
        ((C.pi n ℓ.ord_le).unionSites Y) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      0 ≤ ν.rate → 0 ≤ ν.βd → ν.βd ≤ 1 →
      ∀ {Cfl Cl e ϑ τ₀ t tΛ e₃ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ A₀ : Form1 N C.size}
        {A : ℓ.ChainArguments N} {k₃ v g₂ : Site C.size → GLN} {θ : Site C.size → ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z ℓ.supportPlus Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀ →
      IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
        (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ →
      IsReferenceField (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
        𝔫.cubeTest.hG t (SupportField.restrict _ Z.base) →
      h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς B g₂ 𝔄 A k₃ →
      0 ≤ ϑ → 0 ≤ e₃ → 0 ≤ t → 0 ≤ τ₀ → 0 ≤ tΛ → 0 ≤ ς → C.M * ς ≤ c →
      ∀ {ϑf θl : ℝ} {M : LinkMaps N C.toScales G}, M.centre = Zr₂ →
      C.M * ς ≤ θl / (2 * K) →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsReferenceCentre
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr₂ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsLinkCentre
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (SupportField.restrict _ Z.base)
          (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v)
          (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Prescribes n
        ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf θl
        (SupportField.restrict _ Z.base) (M.eval τ₀ (K * (C.M * ς))
          (ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₂ A y₃ k₃))
        (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData
          (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂
          (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus
            ((C.pi n ℓ.ord_le).unionSites Y) Z A))
        (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v) := by
  obtain ⟨a, ha, H⟩ := exists_isSecondSource (G := G) hr hG L
  refine ⟨a, ha, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c, hc, K, hK, H⟩ := H hK₁
  refine ⟨c, hc, K, hK, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Zr₂ Z h₁ hn hD hcol ha₀ hBd hsm
    hδ hβ₀ hβ₁ Cfl Cl e ϑ τ₀ t tΛ e₃ ς B 𝔄 y₃ A₀ A k₃ v g₂ θ h₀ hF hv hθ hU hA hϑ he₃ ht hτ₀
    htΛ hς hsmall ϑf θl M heq hsize hz hcen
  obtain ⟨hs, -, hd⟩ := H hCL hmT h₁ hn hD hcol ha₀ hBd hsm hδ hβ₀ hβ₁ hF hv hθ hU hA
    hϑ he₃ ht hτ₀ htΛ hsmall
  subst Zr₂
  exact IsSecondSource.prescribes hs hz hcen (second_size_add_error_le (by linarith) hς hsize) hd

variable {e : ℝ} {𝔄 y₂ : Form1 N C.size} {J₂ : LinkArgument N C.toScales}
  {B : FlowBase N C.toScales}

local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ B.config
local notation "J₁" => thirdLinkArgument B y₂ k₂ A.form₁

/-- Core `prop:third-configuration` when there is no component in the third
domain. On the inner rows use the averages of the second minimiser, and on
the boundary use covariance on the two end cells. -/
theorem IsSecondConfig.prescribes_third
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z ℓ.supportPlus Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂) (hconfig : J₂.config = B.config)
    (harg : Λ₁.argument = J₁)
    (hrf : (𝔖₁).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₁ Λ₁.centre)
    (hc : (𝔖₁).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₁ 1
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D₁ Z))
    (hs : Λ₁.size + η ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, k₂ (bc (𝔖₁).D'.toDomSeq x) ∈ G.complexified ∧
      ‖(k₂ (bc (𝔖₁).D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η)
    (hmT : 2 ≤ C.mT) (hWp₂ : (𝔖₂).Y ⊆ ℓ.supportPlus) (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hchart : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt (J₁).outer W₂ x)
    (hAd : ∀ z ∈ D₁, ∀ X, ‖Ad (k₂ z) X‖ ≤ 2 * ‖X‖) :
    (𝔖₁).Prescribes n D₁ (𝔟).hr (𝔟).hG ν ϑf ϑ U₁ Λ₁
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D₁ Z) V₁ 1 := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hsub := (C.pi n ℓ.ord_le).subset_enlargeSites 1 D₁
  have hD : (𝔖₁).Y = D₁ := sdiff_eq_self_of_disjoint (hd.symm.mono_left hsub)
  have hW : EqOnBondsIn D₁ c₂ ((W₂).gauge k₂) := by
    rw [← hconfig]
    exact h₂.eq_gauge.mono fun _ hx ↦ mem_sdiff.2
      ⟨h₁₂ (hsub hx), disjoint_right.1 hd (hsub hx)⟩
  have hblock : ℓ.toDomainSeq.IsBlockUnion D₁ :=
    DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le
      ((isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
      fun x _ ↦ sc_toDomainSeq_le x
  have had : AdF1 k₂ (J₁).outer = A.form₁ := funext₂ fun μ x ↦ RetainedUnit.Ad_Ad_inv' _ _
  have hcov : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi D₁ →
      EqOnBondsIn (C.bondCells hi b) (ℓ.toDomainSeq.gaugedMove A.form₁ c₂)
        ((ℓ.toDomainSeq.gaugedMove (J₁).outer W₂).gauge k₂) := by
    intro i hi b hb hbY
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _)
      (mem_sdiff.1 (mem_inter.1 hb).1).1
    have hU : (C.cells i hi).IsUnion D₁ :=
      (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
    have hcell := C.bondCells_subset hi hU hx hy
    have hd' := DomainSeq.gaugedMove_gauge (k := k₂) (hchart i hi b hb hbY)
      (fun x hx z hz ↦ hAd z (hblock x (hcell hx) hz))
    rw [had] at hd'
    intro d hd
    exact (DomainSeq.gaugedMove_congr hblock hW (fun _ _ ↦ rfl)
      (bondsIn_mono hcell hd)).trans (hd' d hd)
  have havg := h₂.averages_eq_of_componentsIn_eq_empty hY h₀ h₁₂ hmT hWp₂ hcol ha hz hp
  refine ⟨hrf, hc, k₂, η, hs, hk, fun i hi b hb hbY ↦ ?_⟩
  simp only [harg, Pi.one_apply, mul_one]
  exact thirdLinkData_eq_transform hY h₀ hW havg hcov i hi b hb (hD ▸ hbY)

end Label.AreSmallOld

end CoreLean.WilsonLoop

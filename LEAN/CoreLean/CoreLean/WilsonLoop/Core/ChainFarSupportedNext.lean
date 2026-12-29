module

public import CoreLean.WilsonLoop.Core.ChainFarSupportedFirst
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# Propagation of the comparison along the chain

## Main statements

* `Comparison.Supported.next` uses the gauged moves supplied by the preceding link.
* `supported_second` and `supported_third` specialise the geometry to the two refinements.

## Implementation notes

Keep the test on the previous centre separate from the decay of the new field.
The scale comparison is needed only on the two cells of each tested bond.

## References

Core `lem:chain-far`, `lem:chain-link`, `prop:second-configuration`,
`prop:third-configuration`, `lem:kept-anchors`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open DomainSeq ChainFar RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 : LocalisedSetting he 27 he' 27} {n : ℕ} {Y : Finset (Site S.size)}
  {r ϑcol ϑf ϑ Cl Cfl cg : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Λ : LinkObjects N S G}
  {Z : MinimiserCentre G S} {V : ComplexData N S}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The data identification used to apply Core `lem:chain-link` in
`prop:second-configuration` and `prop:third-configuration`. The small
factor is measured before restoring the real rotation. -/
structure Prescribes (𝔖 : LocalisedSetting he 27 he' 27) (n : ℕ) (Y : Finset (Site S.size))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers) (ϑf ϑ : ℝ)
    (U : SupportField G 𝔖.X) (Λ : LinkObjects N S G)
    (Z : MinimiserCentre G S) (V : ComplexData N S) (g : Site S.size → GLN) : Prop where
  reference : 𝔖.IsReferenceCentre hr hG ν U Λ.centre
  centre : 𝔖.IsLinkCentre hr hG ν ϑf U g Z
  factor : ∃ (w : Site S.size → GLN) (η : ℝ), Λ.size + η ≤ ϑ ∧
    (∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(w (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
    ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V i b.1 b.2 = (𝔖.linkData n Y Λ.argument).transform (fun z ↦ w z * g z) i b.1 b.2

/-- The representative for an identified prescription (Core `lem:chain-far`). -/
theorem Prescribes.representative (h : 𝔖.Prescribes n Y hr hG ν ϑf ϑ U Λ Z V g)
    (hf : 0 ≤ ϑf)
    (hl : 𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U Λ.centre Λ.cutoff Λ.baseConst Λ.size
      Λ.argument Λ.move Λ.exponent Λ.factor)
    (hc : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Λ.centre Λ.refConst Λ.baseConst
      ⟨Λ.argument.toFlowBase, Λ.move, Λ.exponent⟩ Λ.field Λ.gauge) :
    𝔖.D'.IsLinkRepresentative hG 𝔖.Y ν.a₀v Λ.centre V g (𝔖.D'.minimiserAt hG 𝔖.Y Z V) := by
  obtain ⟨_, _, hs, hw, hv⟩ := h.factor
  exact hl.recentre hc h.reference hf h.centre hw hs hv

end LocalisedSetting

namespace ChainFar.Comparison

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {d k : ℕ} {hd : d ≤ C.mT} {hk : k ≤ C.mT}
  {D : DomainSeq C.toScales d hd 27} {E : DomainSeq C.toScales k hk 27}
  {D' Dp : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
  {𝔖 𝔖p : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
  {X Xp T : Finset (Site C.size)} {W Wp U c cp : Config N C.size}
  {V Vp I Ip : ComplexData N C.toScales} {F : Form1 N C.size}
  {p : Comparison G C.toScales} {Q : Numbers} {m β r ρ M βb : ℝ} {prev : Site C.size → ℝ}
  {Kd : BackgroundFieldNumbers}
  {Zr : MinimiserCentre G C.toScales} {h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "𝒟" => h𝒳.chainNewSeq hL
local notation "g" => Dp.moveGauge p.K p.base.toConfig

/-- Inputs from the preceding centre for Core `lem:chain-far`.
The plaquettes and group membership are needed on its support. -/
structure PreviousCentre (p : Comparison G C.toScales) (D : DomainSeq C.toScales d hd 27)
    (X : Finset (Site C.size)) (Q : Numbers) (r : ℝ) : Prop where
  bounds : ∃ m, p.Bounds D Q m ∧ 2 * m ≤ r
  covered : D.Ω 1 ⊆ X
  plaq : D.PlaqDevLE X r p.base
  gauge : ∀ x ∈ X, D.moveGauge p.K p.base.toConfig x ∈ G.complexified

/-- The part of the boundary field tested in Core `lem:chain-far`. -/
def OuterField (G : GaugeGroup N) (D : DomainSeq C.toScales d hd 27)
    (D' : DomainSeq C.toScales k hk 27) (X T Z : Finset (Site C.size)) (r : ℝ)
    (F : Form1 N C.size) : Prop :=
  ∀ i hi, ∀ b ∈ D'.layerBonds i hi, (C.cells i hi).centre b.2 ∉ Z →
    b ∈ C.bondsWithin i hi X → b ∉ D.layerBonds i hi →
    D.outerBlocks hi b ⊆ T ∧ D.InBlockDisc G (D.outerBlocks hi b) (r / 2) F

omit [CompactSpace G.carrier] in
/-- A supported comparison propagates to either remaining link of Core
`lem:chain-far`. On the outer blocks use the inverse of the preceding move
gauge, which acts on the new field with norm at most two. -/
theorem Supported.next
    (hp : p.Supported Q h𝒳 hL 𝔟 E Dp 𝔖p Xp V Vp W Wp prev β r 1)
    (hprev : PreviousCentre p Dp Xp Q r) (hr : 0 ≤ r)
    (hresp : GivesResponse 𝔟.hG C.L ρ M)
    (hchart : CentreChart D' 𝔟.hG X Zr Kd Q ρ M βb)
    (hh : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, h₀ x = 1)
    (hc : D'.IsLinkRepresentative 𝔟.hG X 𝔟.a₀v Zr (D.linkData I F W) h₀ c)
    (hcp : D'.IsLinkRepresentative 𝔟.hG X 𝔟.a₀v Zr (D.linkData Ip 0 Wp) 1 cp)
    (hdec : 𝔖.UnitDecaysFrom 𝒟 T (ℓ.treatedRegion 𝒳) β (Q.δ₅ / 2) Q.KH U F)
    (hf : OuterField G D D' X T (ℓ.treatedRegion 𝒳) r F)
    (hd' : ∀ j, D.Ω j ⊆ 𝔖.D.Ω j) (hsub : ∀ j, D.Ω j ⊆ (𝒟).Ω j)
    (hn : Dp.Ω (n + 1) = ∅) (hn' : D'.Ω (n + 1) = ∅)
    (hcell : ∀ i hi, i ≤ n → ∀ b ∈ D'.layerBonds i hi,
      (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳 →
      b ∈ C.bondsWithin i hi X → b ∉ D.layerBonds i hi →
      C.bondCells hi b ⊆ Xp ∧ C.bondCells hi b ⊆ D.Ω i ∧
        ∀ x ∈ C.bondCells hi b, D.toDomSeq.sc x ≤ Dp.toDomSeq.sc x) :
    (atCentre D' 𝔟.hG X Zr (D.linkData I F W) (D.linkData Ip 0 Wp) h₀ F (g)⁻¹ U T).Supported
      Q h𝒳 hL 𝔟 D D' 𝔖 X (D.linkData I F W) (D.linkData Ip 0 Wp) c cp (p.error Dp) β r 1 := by
  refine ⟨⟨_, _, hh, hc, hcp, rfl⟩, ⟨_, hresp rfl hchart hc hcp _ _ _ _⟩, hdec, ?_⟩
  intro i hi b hb hz hx ho
  have hin := le_of_mem_layerBonds hn' hb
  obtain ⟨hy, hf'⟩ := hf i hi b hb hz hx ho
  obtain ⟨hw, hΩ, hs⟩ := hcell i hi hin b hb hz hx ho
  obtain ⟨_, hbd, hm⟩ := hprev.bounds
  exact hp.patch_atCentre hbd hr hm ho hin hz hx hh hw hprev.covered hprev.plaq hΩ hs hd'
    hsub hn hy hf' fun x he ↦ hprev.gauge x
      (outerBlocks_subset (isBlockUnion_of_Ω_one_subset hprev.covered) hw hs he)

end ChainFar.Comparison

namespace Label.AreSmallOld

open CubeGrid

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Zp : PlainCentre G C.toScales} {A : ℓ.ChainArguments N}
  {Λ₁ Λ₂ Λ₃ Λp₁ Λp₂ Λp₃ : LinkObjects N C.toScales G}
  {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ}
  {Q : Numbers} {Kd : BackgroundFieldNumbers} {ρ M β r : ℝ}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "E₃" => newSeqOn h𝒳 𝔟 hL D₃
local notation "V₃" => DomainSeq.linkData 𝒟
  (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config) A.form₃ A.config
local notation "Vp₃" => DomainSeq.linkData 𝒟 (C.complexAverages A.config) 0 A.config
local notation "c₃" => firstConfig h𝒳 𝔟 hL ℓ.supportPlus D₃ Z A
local notation "p₃" => plainFirst h𝒳 𝔟 hL ℓ.supportPlus D₃ Zp A.config
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL D₂
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁
local notation "E₂" => outerSeqOn h𝒳 𝔟 hL D₂
local notation "E₁" => ℓ.labelSeqOn 𝔟 D₁
local notation "O" => outerSeq[h𝒳, hL, 𝔟]
local notation "X₃" => Min.min D₃ (ℓ.chainNewSupport 𝒳)
local notation "X₂" => Min.min D₂ (Min.min (ℓ.chainOuterRegion P.toOperationParams 𝒳) ℓ.supportPlus)
local notation "X₁" => Min.min D₁ (ℓ.chainNewSupport 𝒳)
local notation "V₂" => DomainSeq.linkData O
  (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂ c₃
local notation "Vp₂" => DomainSeq.linkData O (C.complexAverages A.config) 0 p₃
local notation "c₂" => secondConfig h𝒳 𝔟 hL ℓ.supportPlus D₂ D₃ Z A
local notation "p₂" => plainSecond h𝒳 𝔟 hL ℓ.supportPlus D₂ D₃ Zp A.config
local notation "V₁" => DomainSeq.linkData ℓ.toDomainSeq
  (Z.pairLabelData P.toOperationParams 𝒳 A D₁) A.form₁ c₂
local notation "Vp₁" => DomainSeq.linkData ℓ.toDomainSeq (C.complexAverages A.config) 0 p₂
local notation "c₁" => thirdConfig h𝒳 𝔟 hL ℓ.supportPlus D₁ D₂ D₃ Z A
local notation "p₁" => plainThird h𝒳 𝔟 hL ℓ.supportPlus D₁ D₂ D₃ Zp A.config

variable {a₃ a₂ a₁ : Comparison G C.toScales} {m : ℝ}
  {Zr : MinimiserCentre G C.toScales} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {K : MinimiserConstants G (𝔟).r C.L}

open ChainFar.Comparison

local notation "w₃" => DomainSeq.moveGauge E₃ a₃.K a₃.base.toConfig
local notation "w₂" => DomainSeq.moveGauge E₂ a₂.K a₂.base.toConfig

/-- **The second supported comparison**, Core `lem:chain-far`. The outer
sequence is contained in both the old and the new sequences. Its cells
lie in the support of the first configuration. -/
theorem supported_second (hy : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hp : a₃.Supported Q h𝒳 hL 𝔟 𝒟 E₃ 𝔖₃ X₃ V₃ Vp₃ c₃ p₃ 0 ν.βd r 1)
    (hprev : PreviousCentre a₃ E₃ X₃ Q r) (hr : 0 ≤ r)
    (hresp : GivesResponse (𝔟).hG C.L ρ M)
    (hchart : CentreChart E₂ (𝔟).hG X₂ Zr Kd Q ρ M β)
    (hh : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, g x = 1)
    (hc : (E₂).IsLinkRepresentative (𝔟).hG X₂ (𝔟).a₀v Zr V₂ g c₂)
    (hcp : (E₂).IsLinkRepresentative (𝔟).hG X₂ (𝔟).a₀v Zr Vp₂ 1 p₂)
    (hdec : (𝔖₂).UnitDecaysFrom 𝒟 (𝔖₂).Y 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₂)
    (hf : OuterField G O E₂ X₂ (𝔖₂).Y 𝒵 r A.form₂) :
    (atCentre E₂ (𝔟).hG X₂ Zr V₂ Vp₂ g A.form₂ (w₃)⁻¹ Z.base.toConfig (𝔖₂).Y).Supported
      Q h𝒳 hL 𝔟 O E₂ 𝔖₂ X₂ V₂ Vp₂ c₂ p₂ (a₃.error E₃) ν.βd r 1 := by
  refine hp.next hprev hr hresp hchart hh hc hcp hdec hf ?_
    (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL (𝔟).M₁_le (𝔟).eMc_add_two_le)
    (localisedSeq_Ω_of_lt n.lt_succ_self) (localisedSeq_Ω_of_lt n.lt_succ_self) ?_
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [DomainSeq.Ω_zero, subset_refl]
    rw [secondSetting_D, chainOldSeq_Ω, chainOuterSeq_Ω _ _ _ _ hj]
    exact inter_subset_left.trans (chainCutΩ_subset_chainOldΩ j)
  intro i hi hin b hb _ hx ho
  have hRM : 2 * C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hΩ := (bondCells_subset_of_notMem_layerBonds hRM (O).hasCollar_univ
    (chainOuterSeq_Ω_succ _ _) hb ho).2
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hx
  have hs : C.bondCells hi b ⊆ X₂ := hchart.collar.containsLayerBlocks
    hRM i hi b hb hx₁ hx₂
  obtain ⟨hsub, hsc⟩ := outerCells_second (h𝒳 := h𝒳) (hL := hL) («𝔟» := 𝔟) hy hin hs
  exact ⟨hsub, hΩ, hsc⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- The patch geometry for link one, also used for the surviving bonds
of the cut sequence (Core `lem:chain-far`). -/
theorem third_outer_cells (hy : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (E₁).layerBonds i hi) (hz : (C.cells i hi).centre b.2 ∉ 𝒵)
    (hx : b ∈ C.bondsWithin i hi X₁) (ho : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    C.bondCells hi b ⊆ X₂ ∧ C.bondCells hi b ⊆ ℓ.toDomainSeq.Ω i ∧
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.toDomSeq.sc x ≤ (E₂).toDomSeq.sc x := by
  have hin := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hU : (C.cells i hi).IsUnion D₁ :=
    (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hx
  obtain ⟨hw, hΩ⟩ := bondCells_subset_of_notMem_layerBonds C.two_mul_L_le_mul_pow_eM
    ℓ.hasCollar_supportPlus (ℓ.Ω_of_lt _ n.lt_succ_self) hb ho
  obtain ⟨hsub, hsc⟩ := outerCells_third (h𝒳 := h𝒳) (hL := hL) («𝔟» := 𝔟) hy hin hz
    (C.bondCells_subset hi hU (mem_inter.1 hx₁).1 (mem_inter.1 hx₂).1) hw
  exact ⟨hsub, hΩ, hsc⟩

/-- **The third supported comparison**, Core `lem:chain-far`, when
both representatives are available on the original domain. -/
theorem supported_third (hy : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hp : a₂.Supported Q h𝒳 hL 𝔟 O E₂ 𝔖₂ X₂ V₂ Vp₂ c₂ p₂ (a₃.error E₃) ν.βd r 1)
    (hprev : PreviousCentre a₂ E₂ X₂ Q r) (hr : 0 ≤ r)
    (hresp : GivesResponse (𝔟).hG C.L ρ M)
    (hchart : CentreChart E₁ (𝔟).hG X₁ Zr Kd Q ρ M β)
    (hc : (E₁).IsLinkRepresentative (𝔟).hG X₁ (𝔟).a₀v Zr V₁ 1 c₁)
    (hcp : (E₁).IsLinkRepresentative (𝔟).hG X₁ (𝔟).a₀v Zr Vp₁ 1 p₁)
    (hdec : (𝔖₁).UnitDecaysFrom 𝒟 (𝔖₁).Y 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₁)
    (hf : OuterField G ℓ.toDomainSeq E₁ X₁ (𝔖₁).Y 𝒵 r A.form₁) :
    (atCentre E₁ (𝔟).hG X₁ Zr V₁ Vp₁ 1 A.form₁ (w₂)⁻¹ Z.base.toConfig (𝔖₁).Y).Supported
      Q h𝒳 hL 𝔟 ℓ.toDomainSeq E₁ 𝔖₁ X₁ V₁ Vp₁ c₁ p₁ (a₂.error E₂) ν.βd r 1 := by
  exact hp.next hprev hr hresp hchart (fun _ _ ↦ rfl) hc hcp hdec hf (fun _ ↦ Subset.rfl)
    (fun j ↦ (h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))
    (localisedSeq_Ω_of_lt n.lt_succ_self) (localisedSeq_Ω_of_lt n.lt_succ_self)
    fun _ _ _ _ hb ↦ third_outer_cells hy hb

local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

variable (H : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
  (Hp : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
    Y₁ Y₂ Y₃ Z Λp₁ Λp₂ Λp₃ t)

include H Hp in
/-- Restore the real rotation only for the actual second link (Core
`prop:second-configuration`, `def:plain-chain`, `lem:chain-far`). -/
theorem IsBasedLinkChain.second_representatives (ha : ν.a₀v = (𝔟).a₀v) (hf : 0 ≤ ϑf)
    (hw : (𝔖₂).Y ⊆ ℓ.supportPlus) (hz : Λp₂.centre = Λ₂.centre)
    (h : (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λ₂ (h𝒳.secondLink 𝔟 hL Z) V₂ g)
    (hp : (𝔖₂).Prescribes n D₂ (𝔟).hr (𝔟).hG ν ϑf ϑ U₂ Λp₂ (h𝒳.plainLink₂ 𝔟 hL Zp) Vp₂ 1) :
    (E₂).IsLinkRepresentative (𝔟).hG X₂ (𝔟).a₀v Λ₂.centre V₂ g c₂ ∧
    (E₂).IsLinkRepresentative (𝔟).hG X₂ (𝔟).a₀v Λ₂.centre Vp₂ 1 p₂ := by
  have he : X₂ = (𝔖₂).Y := inter_chainOuterRegion_inter_eq (ℓ := ℓ) (P := P) hw
  have hu := h.representative hf H.link₂ H.flow₂
  have hv := hp.representative hf Hp.link₂ Hp.flow₂
  rw [hz] at hv
  rw [← ha, secondConfig, plainSecond, he]
  exact ⟨hu, hv⟩

include H Hp in
/-- With no component, both third minimisers already have the same
localised sequence as the links (Core `lem:chain-far`). -/
theorem IsBasedLinkChain.third_representatives (ha : ν.a₀v = (𝔟).a₀v) (hf : 0 ≤ ϑf)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hw : D₁ ⊆ ℓ.chainNewSupport 𝒳) (hz : Λp₁.centre = Λ₁.centre)
    (h : (𝔖₁).Prescribes n D₁ (𝔟).hr (𝔟).hG ν ϑf ϑ U₁ Λ₁
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D₁ Z) V₁ 1)
    (hp : (𝔖₁).Prescribes n D₁ (𝔟).hr (𝔟).hG ν ϑf ϑ U₁ Λp₁ (ℓ.plainLink₁ 𝔟 Zp) Vp₁ 1) :
    (E₁).IsLinkRepresentative (𝔟).hG X₁ (𝔟).a₀v Λ₁.centre V₁ 1 c₁ ∧
    (E₁).IsLinkRepresentative (𝔟).hG X₁ (𝔟).a₀v Λ₁.centre Vp₁ 1 p₁ := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hy : (𝔖₁).Y = D₁ :=
    sdiff_eq_self_of_disjoint (hd.symm.mono_left ((C.pi n ℓ.ord_le).subset_enlargeSites 1 D₁))
  have he := thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd
  have hu := h.representative hf H.link₁ H.flow₁
  have hv := hp.representative hf Hp.link₁ Hp.flow₁
  rw [hz] at hv
  rw [he, hy, ha] at hu hv
  have hs : D₁ ∩ (ℓ.supportPlus ∪ 𝒵) = D₁ := inter_eq_left.2 hw
  have hW : D₁ ∩ ℓ.supportPlus = D₁ := by
    refine inter_eq_left.2 fun x hx ↦ (mem_union.1 (hw hx)).elim id fun hz ↦ ?_
    exact ((mem_sdiff.1 (show x ∈ D₁ \ 𝒵 by rwa [hY.sdiff_treatedRegion h₀])).2 hz).elim
  rw [show X₁ = D₁ from hs, thirdConfig, plainThird, hW]
  exact ⟨hu, hv⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop

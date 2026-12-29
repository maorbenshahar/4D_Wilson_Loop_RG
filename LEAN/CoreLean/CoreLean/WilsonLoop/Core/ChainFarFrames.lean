module

public import CoreLean.WilsonLoop.Core.ChainFarFits
public import CoreLean.WilsonLoop.Core.PlainChainLinks
public import CoreLean.WilsonLoop.Core.ThirdPairBaseCentres
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# Common representatives for a link of the two chains

## Main statements

* `IsChainLink.recentre` moves a link to the reference centre of the collar flow.
* `Comparison.atCentre` uses that same centre for both prescriptions.

## Implementation notes

The small factor of the transformation is conjugated by the real box rotation.
Both applications of `eq:link` use the same flow, so the final rotation is constant
on each determining block. Extend the transformed data only after removing the rotation.

## References

Core `lem:chain-far`, `lem:chain-link`, `lem:frame-base`, `def:chain-pair`, `def:plain-chain`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open DomainSeq SequenceIndex SmallFieldBlocks ChainFar

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R'] {hG : G.LieInput}
  {D' : DomainSeq S e' he' R'} {X : Finset (Site S.size)} {Z Zr : MinimiserCentre G S}
  {V Vp : ComplexData N S} {h₀ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {a₀ : ℝ} {c cp : Config N S.size}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A configuration at a common centre, with the real box gauge restored at
the block centres (Core `lem:chain-far`, “The links as moved minimisers”). -/
structure DomainSeq.IsLinkRepresentative (D : DomainSeq S e' he' R') (hG : G.LieInput)
    (X : Finset (Site S.size)) (a₀ : ℝ) (Zr : MinimiserCentre G S)
    (V : ComplexData N S) (h₀ : Site S.size → GLN) (c : Config N S.size) : Prop where
  defined : D.IsMinimiserAtDefined hG X a₀ Zr (V.transform h₀⁻¹)
  eq_gauge : EqOnBondsIn X c ((D.minimiserAt hG X Zr (V.transform h₀⁻¹)).gauge
    fun x ↦ h₀ (bc D.toDomSeq x))

namespace LocalisedSetting

variable [NeZero R] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {𝔖 : LocalisedSetting he R he' R'} {ν : FlowNumbers} {U : SupportField G 𝔖.X}
  {n : ℕ} {Y : Finset (Site S.size)} {J : LinkArgument N S}
  {ϑcol ϑf ϑ Cl τ s η Cfl cg t : ℝ} {Cβ : ℝ → ℝ} {χ : Site S.size → ℝ}
  {A y : Form1 N S.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
  {υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero R] in
/-- The reference centre is a link centre with zero displacement and trivial
box rotation (Core `lem:frame-base`, `lem:chain-link`). -/
theorem IsReferenceCentre.isLinkCentre (hz : 𝔖.IsReferenceCentre hr hG ν U Zr)
    (hf : 0 ≤ ϑf) : 𝔖.IsLinkCentre hr hG ν ϑf U 1 Zr := by
  refine ⟨hz.toIsRegularCentre, fun _ _ ↦ one_mem _, ⟨Data.averages hr (U.extend 1),
    fun _ _ ↦ GaugeGroup.IsMoveOn.self hG hf, ?_⟩, hz.radius_le, hz.bound_eq⟩
  intro i hi b hb hx
  simp only [ComplexData.transform, dite_eq_left hi, Pi.one_apply, one_mul, inv_one, mul_one]
  exact congrArg Subtype.val (hz.data_eq i hi b hb hx)

/-- **Change the centre in `eq:link`**, Core `lem:chain-far`. The near-identity
part of the data transformation at the reference centre is `h₀⁻¹ w h₀`.
This applies also to the plain chain, where `h₀ = 1`. -/
theorem IsChainLink.recentre
    (hl : 𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U Zr χ τ s J A E υ)
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Zr t τ ⟨J.toFlowBase, A, E⟩ y g)
    (hz : 𝔖.IsReferenceCentre hr hG ν U Zr) (hϑ : 0 ≤ ϑf)
    (hc : 𝔖.IsLinkCentre hr hG ν ϑf U h₀ Z)
    (hw : ∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(w (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ η) (hs : s + η ≤ ϑ)
    (hv : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V i b.1 b.2 = (𝔖.linkData n Y J).transform (fun z ↦ w z * h₀ z) i b.1 b.2) :
    𝔖.D'.IsLinkRepresentative hG 𝔖.Y ν.a₀v Zr V h₀ (𝔖.D'.minimiserAt hG 𝔖.Y Z V) := by
  let u := fun z ↦ (h₀ z)⁻¹ * w z * h₀ z
  have hu (x) (hx : x ∈ 𝔖.Y) : u (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
      ‖(u (bc 𝔖.D'.toDomSeq x) : Mat) - 1‖ ≤ η := by
    have hh := inv_mem (hc.gauge_mem x hx)
    simpa only [u, inv_inv] using And.intro (GaugeGroup.conj_mem_complexified hh (hw x hx).1)
      (norm_conj_sub_one_le_of_mem_carrier hh (hw x hx).2)
  obtain ⟨hd, he⟩ := hl.link 1 u Zr (V.transform h₀⁻¹) η (hz.isLinkCentre hϑ) hu hs
    (by
      intro i hi b hb hx
      rw [ComplexData.transform, dite_eq_left hi, hv i hi b hb hx]
      simp only [ComplexData.transform, dite_eq_left hi, Pi.inv_apply, Pi.one_apply, mul_one, u]
      group)
  refine ⟨hd, ((hl.link _ _ _ _ _ hc hw hs hv).2 _ _ hf.eq_expMul).trans ?_⟩
  have H := (he _ _ hf.eq_expMul).gauge (u := fun x ↦ h₀ (bc 𝔖.D'.toDomSeq x))
    (v := fun x ↦ h₀ (bc 𝔖.D'.toDomSeq x)) fun _ _ ↦ rfl
  rw [Config.gauge_gauge] at H
  simpa only [Pi.one_apply, mul_one, Pi.mul_def, u, mul_assoc, mul_inv_cancel_left] using H.symm

end LocalisedSetting

namespace ChainFar.Comparison

/-- Extend both prescriptions by the regular data of one centre. The first
prescription is read in the box gauge, the second in the plain gauge
(Core `def:chain-pair`(ii), `lem:chain-far`). -/
def atCentre (D : DomainSeq S e' he' R') (hG : G.LieInput) (X : Finset (Site S.size))
    (Zr : MinimiserCentre G S) (V Vp : ComplexData N S) (h₀ : Site S.size → GLN)
    (F : Form1 N S.size) (g : Site S.size → GLN) (U : Config N S.size)
    (T : Finset (Site S.size)) : Comparison G S :=
  ofMoves D hG X Zr.data Zr.field Zr.radius Zr.bound
    (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi X) (V.transform h₀⁻¹) Zr.data.toComplex)
    (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi X) Vp Zr.data.toComplex) F g U T

variable {F : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U : Config N S.size} {T : Finset (Site S.size)}

local notation "a" => atCentre D' hG X Zr V Vp h₀ F g U T

/-- The two representatives in the proof of Core `lem:chain-far`. Agreement
is on the support, and for the actual configuration outside the rotated blocks. -/
theorem moves (hc : D'.IsLinkRepresentative hG X a₀ Zr V h₀ c)
    (hp : D'.IsLinkRepresentative hG X a₀ Zr Vp 1 cp)
    {Y : Finset (Site S.size)} (hy : Y ⊆ X) (hh : ∀ x ∈ Y, h₀ (bc D'.toDomSeq x) = 1) :
    EqOnBondsIn Y c (D'.gaugedMove (a).K (a).base.toConfig) ∧
    EqOnBondsIn X cp (D'.gaugedMove (a).P (a).base.toConfig) := by
  have he : Vp.transform (1 : Site S.size → GLN)⁻¹ = Vp := by
    funext i μ x
    simp [ComplexData.transform]
  have hp' := hp.eq_gauge
  rw [he, show (fun x ↦ (1 : Site S.size → GLN) (bc D'.toDomSeq x)) = 1 from rfl,
    Config.gauge_one] at hp'
  refine ⟨(hc.eq_gauge.mono hy).trans ?_, hp'⟩
  intro b hb
  rw [Config.gauge, hh _ (mem_bondsIn.1 hb).1, hh _ (mem_bondsIn.1 hb).2, one_mul, inv_one,
    mul_one]
  rfl

end ChainFar.Comparison

namespace ChainFar.Comparison

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {Q : Numbers} {β r l : ℝ}

local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "𝒟" => h𝒳.chainNewSeq hL

/-- The inputs for a link of the supported chain (Core `lem:chain-far`).
The centre and rotation are shared between the row tests and the representatives.
Only outer bonds in the support starting outside `𝒵` require a patch. -/
structure Supported (a : Comparison G C.toScales) (Q : Numbers)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
    {d : ℕ} {hd : d ≤ C.mT} (D : DomainSeq C.toScales d hd 27)
    (D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27)
    (𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27) (X : Finset (Site C.size))
    (V Vp : ComplexData N C.toScales) (c cp : Config N C.size)
    (prev : Site C.size → ℝ) (β r l : ℝ) : Prop where
  centre : ∃ (Zr : MinimiserCentre G C.toScales) (h₀ : Site C.size → GLN),
    (∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, h₀ x = 1) ∧
    D'.IsLinkRepresentative 𝔟.hG X 𝔟.a₀v Zr V h₀ c ∧
    D'.IsLinkRepresentative 𝔟.hG X 𝔟.a₀v Zr Vp 1 cp ∧
    a = atCentre D' 𝔟.hG X Zr V Vp h₀ a.F a.gauge a.reference a.sites
  bounds : ∃ m, a.Bounds D' Q m
  kept : 𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL) a.sites (ℓ.treatedRegion 𝒳) β
    (Q.δ₅ / 2) Q.KH a.reference a.F
  outer : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳 →
    b ∈ C.bondsWithin i hi X → b ∉ D.layerBonds i hi →
    a.Patch (h𝒳.chainNewSeq hL) D 𝔖 prev r l hi b

variable {d : ℕ} {hd : d ≤ C.mT} {D : DomainSeq C.toScales d hd 27}
  {D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
  {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27} {X : Finset (Site C.size)}
  {a : Comparison G C.toScales} {I Ip : ComplexData N C.toScales}
  {W Wp c cp : Config N C.size} {H : Form1 N C.size} {prev : Site C.size → ℝ}

/-- The hypotheses for the next outer average on a patch of unrotated
blocks in the preceding support (Core `lem:chain-far`). -/
theorem Supported.moves {V Vp : ComplexData N C.toScales}
    (h : a.Supported Q h𝒳 hL 𝔟 D D' 𝔖 X V Vp c cp prev β r l)
    {Y : Finset (Site C.size)} (hy : Y ⊆ X)
    (hb : ∀ x ∈ Y, bc D'.toDomSeq x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳) :
    EqOnBondsIn Y c (D'.gaugedMove a.K a.base.toConfig) ∧
    EqOnBondsIn Y cp (D'.gaugedMove a.P a.base.toConfig) := by
  obtain ⟨Zr, h₀, hh, hc, hp, he⟩ := h.centre
  rw [he]
  have hm := Comparison.moves (F := a.F) (g := a.gauge) (U := a.reference) (T := a.sites)
    hc hp hy fun x hx ↦ hh _ (hb x hx)
  exact ⟨hm.1, hm.2.mono hy⟩

/-- Run the supported step at the extended rows of the common centre.
A bond meeting a box starts in `𝒵`, so no box gauge remains on the tested
bonds. Off the support the two rows are zero (Core `lem:chain-far`). -/
theorem Supported.isStep
    (h : a.Supported Q h𝒳 hL 𝔟 D D' 𝔖 X (D.linkData I H W) (D.linkData Ip 0 Wp)
      c cp prev β r l)
    (hr : 0 < r) (hc : HasOuterAverageChart G C.L r) (hl : 1 ≤ l)
    (hav : outerDataConst r * l ≤ Q.Cav) (hw : 12 * (C.L : ℝ) ≤ Q.width)
    (hD : ∀ j, D'.Ω j ⊆ (𝒟).Ω j) (hn : D'.Ω (n + 1) = ∅)
    (hsize : C.L ≤ 27 * C.L ^ 𝔟.eMc)
    (hsep : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ))
    (hi : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      (C.cells i hi).centre b.2 ∉ 𝒵 → I i b.1 b.2 = Ip i b.1 b.2) :
    IsStep Q (Source.ofSeq 𝒟 ↑𝒵) D' (a.rows D') prev (a.error D') (a.size 𝔖) := by
  obtain ⟨_, ha⟩ := h.bounds
  obtain ⟨Zr, h₀, hh, _, _, he⟩ := h.centre
  have hm : 2 ≤ C.mT := by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega
  have hM : 3 * C.L ≤ 27 * C.L ^ C.eM := by
    have : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := 𝔟.eMc_add_two_le; omega) _
    omega
  refine ha.isStep_of_supported (X := X) (W := W) (Wp := Wp) (H := H) 𝔟.hG hr hc hl hav hm
    hM hw hD hsize hsep ?_ (by rw [he]; rfl) hi h.kept h.outer
  intro i hi b hb hz
  have hoff : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) :=
    fun hbox ↦ hz (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting
      (le_of_mem_layerBonds hn hb) hbox)
  rw [Scales.mem_bondsMeeting, not_or] at hoff
  rw [he]
  simp only [atCentre, ofMoves]
  by_cases hx : b ∈ C.bondsWithin i hi X
  · rw [ComplexData.piecewise_apply_of_mem hi hx, ComplexData.piecewise_apply_of_mem hi hx,
      ComplexData.transform, dite_eq_left hi, Pi.inv_apply, Pi.inv_apply, hh _ hoff.1, hh _ hoff.2]
    simp
  rw [ComplexData.piecewise_apply_of_notMem hi hx, ComplexData.piecewise_apply_of_notMem hi hx]

end ChainFar.Comparison

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {Y₁ Y₂ Y₃ Wp : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
  [CompactSpace G.carrier] {Zp : PlainCentre G C.toScales}
  {a₃ a₂ a₁ : Comparison G C.toScales} {Q : Numbers} {r l β : ℝ}

local notation "D₃" => newSeqOn h𝒳 𝔟 hL Y₃
local notation "D₂" => outerSeqOn h𝒳 𝔟 hL Y₂
local notation "D₁" => labelSeqOn ℓ 𝔟 Y₁
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL Y₃
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL Y₂
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL Y₁
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝒵" => treatedRegion ℓ 𝒳
local notation "𝓈" => Source.ofSeq 𝒟 ↑𝒵
local notation "c₃" => h𝒳.firstConfig 𝔟 hL Wp Y₃ Z A
local notation "p₃" => h𝒳.plainFirst 𝔟 hL Wp Y₃ Zp A.config
local notation "c₂" => h𝒳.secondConfig 𝔟 hL Wp Y₂ Y₃ Z A
local notation "p₂" => h𝒳.plainSecond 𝔟 hL Wp Y₂ Y₃ Zp A.config

/-- **The recursion for supported links** of Core `lem:chain-far`. Each
comparison uses the actual configurations at the previous link. The last
step here is the case without a cut. -/
theorem isStep_chain_supported (hn : ℓ.componentsIn 𝒳 Y₁ = ∅)
    (hr : 0 < r) (hc : HasOuterAverageChart G C.L r)
    (hl : 1 ≤ l) (hav : outerDataConst r * l ≤ Q.Cav) (hw : 12 * (C.L : ℝ) ≤ Q.width)
    (hsize : C.L ≤ 27 * C.L ^ 𝔟.eMc)
    (hsep : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ))
    (h₃ : a₃.Supported Q h𝒳 hL 𝔟 𝒟 D₃ 𝔖₃ (Y₃ ∩ (Wp ∪ 𝒵))
      ((𝒟).linkData (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config) A.form₃ A.config)
      ((𝒟).linkData (C.complexAverages A.config) 0 A.config) c₃ p₃ 0 β r l)
    (h₂ : a₂.Supported Q h𝒳 hL 𝔟 outerSeq[h𝒳, hL, 𝔟] D₂ 𝔖₂
      (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ Wp))
      (outerSeq[h𝒳, hL, 𝔟].linkData
        (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂ c₃)
      (outerSeq[h𝒳, hL, 𝔟].linkData (C.complexAverages A.config) 0 p₃)
      c₂ p₂ (a₃.error D₃) β r l)
    (h₁ : a₁.Supported Q h𝒳 hL 𝔟 ℓ.toDomainSeq D₁ 𝔖₁ (Y₁ ∩ (Wp ∪ 𝒵))
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y₁) A.form₁ c₂)
      (ℓ.toDomainSeq.linkData (C.complexAverages A.config) 0 p₂)
      (h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A) (h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Zp A.config)
      (a₂.error D₂) β r l) :
    IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) (a₃.size 𝔖₃) ∧
    IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) (a₂.size 𝔖₂) ∧
    IsStep Q 𝓈 D₁ (a₁.rows D₁) (a₂.error D₂) (a₁.error D₁) (a₁.size 𝔖₁) := by
  refine ⟨h₃.isStep hr hc hl hav hw (fun _ ↦ inter_subset_left)
    (localisedSeq_Ω_of_lt n.lt_succ_self) hsize hsep
    (fun _ _ b hz ↦ h𝒳.pairBoxData_eq_averages (b := b) hz),
    h₂.isStep hr hc hl hav hw ?_ (localisedSeq_Ω_of_lt n.lt_succ_self) hsize hsep
      (fun _ _ b hz ↦ h𝒳.pairCutData_eq_averages (b := b) hz),
    h₁.isStep hr hc hl hav hw ?_ (localisedSeq_Ω_of_lt n.lt_succ_self) hsize hsep
      (fun _ hi b _ ↦ pairLabelData_eq_averages (b := b) hi hn)⟩
  · exact fun j ↦ (outerSeqOn_Ω_subset_newSeqOn_Ω (𝔟 := 𝔟) (h𝒳 := h𝒳) (hL := hL)
      (Subset.refl Y₂) j).trans inter_subset_left
  · exact fun j ↦ (labelSeqOn_Ω_subset_newSeqOn (𝔟 := 𝔟) (h𝒳 := h𝒳) (hL := hL)
      (Subset.refl Y₁) j).trans inter_subset_left

end Label.AreSmallOld

end CoreLean.WilsonLoop

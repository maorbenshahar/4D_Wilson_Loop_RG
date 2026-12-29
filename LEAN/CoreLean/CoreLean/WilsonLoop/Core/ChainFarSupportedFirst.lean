module

public import CoreLean.WilsonLoop.Core.ChainFarSupportedBounds
public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainFarFramesPlain
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.LinkAverages

/-!
# The first supported comparison of the chain with its plain chain

## Main statements

* `IsBasedLinkChain.first_representative` undoes the box transformation.
* `IsBasedLinkChain.supported_first` compares the two moves at the reference centre.

## Implementation notes

Both chains start at the given pair. Only components in the domain enter
the real rotation. Set it to one on every other component.

## References

Core `lem:chain-far`, `prop:first-configuration`, `def:plain-chain`, `lem:kept-anchors`.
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

variable (H : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
  Y₁ Y₂ Y₃ Z Λ₁ Λ₂ Λ₃ t)
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s e η : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {B : FlowBase N C.toScales} {𝔄 A' : Form1 N C.size}
  {c₉ B₈ a B₆ C₃ τ ε ϑ₁ : ℝ}

include H in
/-- The first configuration at the reference centre, with a rotation
trivial everywhere off the boxes (Core `lem:chain-far`). -/
theorem IsBasedLinkChain.first_representative
    (hY : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Λ₃.centre Z t)
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Λ₃.centre Z 𝔫.cubeTest.hr c₉ B₈ a B₆ C₃
      t τ ε ϑ₁ B 𝔄 A' A)
    (hb : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y₃ z Z A.config e η h₀)
    (hj : Λ₃.argument = ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)
    (hf : 0 ≤ ϑf) (he : e ≤ ϑf) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : Λ₃.size + 2 * η ≤ ϑ) :
    ∃ g : Site C.size → GLN, (∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳, g x = 1) ∧
      (E₃).IsLinkRepresentative (𝔟).hG D₃ ν.a₀v Λ₃.centre V₃ g c₃ := by
  classical
  let k := fun X ↦ if X ⊆ Y₃ then h₀ X else 1
  have hk X (hX : X ⊆ Y₃) : k X = h₀ X := ite_eq_left hX
  have hoff X (hX : X ∈ 𝒳) y
      (hy : y ∉ (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X)) :
      k X y = 1 := by
    by_cases h : X ⊆ Y₃
    · rw [hk X h, hb.eq_one X hX h y hy]
    rw [show k X = 1 from ite_eq_right h]
    rfl
  let g := ℓ.glueTransform 𝒳 fun X y ↦ (k X y : GLN)
  have hcomp := hY.first.subset_of_nonempty_inter
  choose! F hF using hb.centre
  have hc := h𝒳.isLinkCentre_firstLink hcomp hf hZ.isRegularCentre hZ.radius_le hZ.bound_eq
    (Y₀ := F) (h₀ := k) (fun X hX h ↦ (hF X hX h).1.mono subset_rfl he)
    (fun X hX _ ↦ hoff X hX) fun X hX h ↦ by rw [hk X h]; exact (hF X hX h).2
  refine ⟨g, fun x hx ↦ h𝒳.glueTransform_of_notMem_box (fun X hX _ y hy ↦
    congrArg Subtype.val (hoff X hX y hy)) hx, ?_⟩
  rw [firstConfig, inter_eq_left.2 hY.subset_union_treatedRegion]
  refine H.link₃.recentre H.flow₃ hZ.isReferenceCentre hf hc
    (w := fun x ↦ ℓ.boxTransform P 𝒳 𝔫 R s z A.config x * (g x)⁻¹) ?_ hs ?_
  · intro x hx
    exact h𝒳.boxTransform_mul_inv_mem hcomp hη hη' (h₀ := k)
      (fun X hX h ↦ by rw [hk X h]; exact hb.transform X hX h)
      ((bc_firstSetting_mem_iff (h𝒳 := h𝒳) (hL := hL) («𝔟» := 𝔟) (Y₃ := D₃)
        (isUnion_cells_unionSites ℓ Y₃)).2 hx)
  intro i hi b hby hbx
  simp only [g, inv_mul_cancel_right, hj]
  exact h𝒳.linkData_eq_transform hcomp hA.config_eq hA.boxField_eq (fun X hX h c hc ↦ by
    obtain ⟨E, _, _, hE, heq⟩ := hb.exponent X hX h c hc
    exact ⟨E, hE, heq⟩) hby hbx


/-- Both parts of the first plain prescription are the averages of the
same argument (Core `def:plain-chain`). -/
theorem IsBasedLinkChain.plain_first_representative
    (Hp : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λp₁ Λp₂ Λp₃ t)
    (hY : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hz : (𝔖₃).IsReferenceCentre (𝔟).hr (𝔟).hG ν U₃ Λp₃.centre)
    (hc : (𝔖₃).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₃ 1 (h𝒳.plainLink₃ 𝔟 hL Zp))
    (hp : Λp₃.argument.IsPlain) (hu : A.config = Λp₃.argument.before)
    (hf : 0 ≤ ϑf) (hs : Λp₃.size ≤ ϑ) :
    (E₃).IsLinkRepresentative (𝔟).hG D₃ ν.a₀v Λp₃.centre Vp₃ 1 p₃ := by
  rw [plainFirst, inter_eq_left.2 hY.subset_union_treatedRegion]
  refine Hp.link₃.recentre Hp.flow₃ hz hf hc (w := 1) (η := 0) (by simp) (by simpa) ?_
  intro i hi b _ _
  rw [hp.linkData_eq, ← hu]
  simp only [ComplexData.transform, dite_eq_left hi, Pi.one_apply, one_mul, mul_one, inv_one]
  by_cases h : b ∈ (𝒟).layerBonds i hi
  · exact linkData_of_mem hi h
  rw [linkData_of_notMem hi h, gaugedMove_zero, Scales.complexAverages_of_le _ hi]

omit [NeZero N] [CompactSpace G.carrier] in
/-- The whole patch lies in `Y₃`, including blocks that cross the interface
between two layers (Core `lem:chain-far`, `prop:chain-domains`). -/
theorem outerBlocks_first {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (E₃).layerBonds i hi) (hx : b ∈ C.bondsWithin i hi D₃)
    (ho : b ∉ (𝒟).layerBonds i hi) :
    (𝒟).outerBlocks hi b ⊆ D₃ ∧ C.bondCells hi b ⊆ (𝒟).Ω i := by
  have hin := le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hU : (C.cells i hi).IsUnion D₃ :=
    (isUnion_unionSites Y₃).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hM : 2 * C.L ≤ 27 * C.L ^ C.eM :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by have := (𝔟).eMc_add_two_le; omega) _)
  have h₃ : (𝒟).IsBlockUnion D₃ := isBlockUnion_of_isUnion ℓ.ord_le
    (isUnion_cells_unionSites ℓ Y₃) fun x _ ↦ sc_le_of_notMem (by
      rw [chainNewSeq_Ω_succ]
      exact notMem_empty x)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hx
  exact ⟨outerBlocks_subset h₃ (C.bondCells_subset hi hU h₁ h₂) (fun _ _ ↦ le_rfl),
    (bondCells_subset_of_notMem_layerBonds hM (𝒟).hasCollar_univ chainNewSeq_Ω_succ hb ho).2⟩

include H in
/-- **The supported first comparison**, Core `lem:chain-far`. The box
estimates of `prop:first-configuration` and decay of `lem:kept-anchors`(i)
are used with the same field `A'` over `U` on both sides. -/
theorem IsBasedLinkChain.supported_first
    (Hp : h𝒳.IsBasedLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z Λp₁ Λp₂ Λp₃ t)
    (hY : ℓ.AreConfigDomains 𝒳 ℓ.supportPlus Y₂ Y₃)
    (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y₃ z Λ₃.centre Z t)
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s ν Y₃ z Λ₃.centre Z 𝔫.cubeTest.hr c₉ B₈ a B₆ C₃
      t τ ε ϑ₁ B 𝔄 A' A)
    (hb : ℓ.IsFirstBoxes P 𝒳 𝔫 R s Y₃ z Z A.config e η h₀)
    (hj : Λ₃.argument = ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 A.form₃)
    (hf : 0 ≤ ϑf) (he : e ≤ ϑf) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hs : Λ₃.size + 2 * η ≤ ϑ)
    (heq : Λp₃.centre = Λ₃.centre)
    (hc : (𝔖₃).IsLinkCentre (𝔟).hr (𝔟).hG ν ϑf U₃ 1 (h𝒳.plainLink₃ 𝔟 hL Zp))
    (hp : Λp₃.argument.IsPlain) (hu : A.config = Λp₃.argument.before)
    (hsp : Λp₃.size ≤ ϑ)
    (ha : ν.a₀v = (𝔟).a₀v)
    (hresp : Comparison.GivesResponse (𝔟).hG C.L ρ M)
    (hchart : Comparison.CentreChart E₃ (𝔟).hG D₃ Λ₃.centre Kd Q ρ M β)
    (ht : t ≤ r)
    (hdec : (𝔖₃).UnitDecaysFrom 𝒟 D₃ 𝒵 ν.βd (Q.δ₅ / 2) Q.KH Z.base.toConfig A.form₃)
    (hmove : ∀ b ∈ bondsIn D₃, (𝒟).spacingAt b.2 * ‖A' b.1 b.2‖ ≤ r / 2)
    (hfield : ∀ i hi, ∀ b ∈ (E₃).layerBonds i hi, b ∈ C.bondsWithin i hi D₃ →
      b ∉ (𝒟).layerBonds i hi → ∀ d ∈ bondsIn ((𝒟).outerBlocks hi b),
        (𝒟).spacingAt d.2 * ‖A.form₃ d.1 d.2‖ ≤ r) :
    ∃ p : Comparison G C.toScales,
      p.Supported Q h𝒳 hL 𝔟 𝒟 E₃ 𝔖₃ (D₃ ∩ (ℓ.supportPlus ∪ 𝒵)) V₃ Vp₃ c₃ p₃ 0 ν.βd r 1 ∧
      p.Bounds E₃ Q (Kd.B₆ * Λ₃.centre.radius) ∧ p.base = Λ₃.centre.field := by
  obtain ⟨g, hg, hrep⟩ := H.first_representative hY hZ hA hb hj hf he hη hη' hs
  have hplain := Hp.plain_first_representative hY (heq.symm ▸ hZ.isReferenceCentre) hc hp hu hf hsp
  rw [heq, ha] at hplain
  rw [ha] at hrep
  have hbd := hresp rfl hchart hrep hplain A.form₃ 1 Z.base.toConfig D₃
  rw [inter_eq_left.2 hY.subset_union_treatedRegion]
  refine ⟨_, ⟨⟨_, _, hg, hrep, hplain, rfl⟩, ⟨_, hbd⟩, hdec, ?_⟩, hbd, rfl⟩
  intro i hi b hl hout hx ho
  obtain ⟨hy, hΩ⟩ := outerBlocks_first hl hx ho
  have hpl := HasSmallPlaquettesOn.of_restrict_mem_regularFields (H.const_nonneg.trans ht)
    (regularFields_mono ht hZ.isReferenceField.mem_regularFields)
  have hoff : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) :=
    fun h ↦ hout (h𝒳.centre_mem_treatedRegion_of_mem_bondsMeeting
      (le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hl) h)
  rw [Scales.mem_bondsMeeting, not_or] at hoff
  refine ⟨fun _ _ ↦ le_rfl, fun x h ↦ ⟨hy h, by rw [one_mul]; exact le_rfl, fun E ↦ ?_⟩,
    outerModels_initial (I := ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config)
      (Ip := C.complexAverages A.config) (H := A.form₃) ho (H.const_nonneg.trans ht) ?_ ?_
      (outerPatch_of_plaqDevLE (H.const_nonneg.trans ht) hpl.plaqDevLE
        (hy.trans (𝔖₃).Y_subset_X) hΩ (fun _ _ ↦ le_rfl)) ?_ ?_ (hA.config_eq_move.mono hy) ?_⟩
  · change ‖Ad 1 E‖ ≤ _
    rw [Ad_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  · simp only [Comparison.atCentre, Comparison.ofMoves]
    rw [ComplexData.piecewise_apply_of_mem hi hx, ComplexData.transform, dite_eq_left hi,
      Pi.inv_apply, Pi.inv_apply, hg _ hoff.1, hg _ hoff.2]
    simp
  · simp only [Comparison.atCentre, Comparison.ofMoves]
    rw [ComplexData.piecewise_apply_of_mem hi hx]
  · exact fun d hd ↦ ⟨hA.move_mem d (bondsIn_mono hy hd), hmove d (bondsIn_mono hy hd)⟩
  · intro d hd
    change Ad 1 _ ∈ _ ∧ _ * ‖Ad 1 _‖ ≤ _
    rw [Ad_one]
    exact ⟨hA.form_mem d (bondsIn_mono (hy.trans (𝔖₃).Y_subset_X) hd),
      hfield i hi b hl hx ho d hd⟩
  · intro d _
    exact (Ad_one _).symm

end Label.AreSmallOld

end CoreLean.WilsonLoop

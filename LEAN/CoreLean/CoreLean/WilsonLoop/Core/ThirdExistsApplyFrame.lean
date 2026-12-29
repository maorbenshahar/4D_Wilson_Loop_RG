module

public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesFrames

/-!
# The transformation of the second configuration off the old regions

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:third-exists`: at a pair with
the conclusions of `prop:second-configuration` the transformation `k₂ = h̄₂ῡ₂g₂⁻¹` satisfies
`‖Ad_{k₂(x)}^{±1}‖ ≤ 16` at the sites `x` of `Y₁` within `6M_c a_n` of the complement of `Y₁`.  With
this the bound `eq:third-exists` of `𝐇'_1 = Ad_{k₂}⁻¹𝐇₁` is one of `𝐇₁`.

The bound holds with `4` in place of `16`, and at all sites of `Y₁` off the sets `X^{∼-2}`: there
`k₂` is within `K M ς ≤ 1` of a function with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondOutput.exists_form_secondGauge`: on a union `T` of
  cells off the sets `X^{∼-2}`, far from the complement of `Y₂`, `c₂ = (e^{ia₀F}U)^{k₂}` for a form
  `F` of the size `K M ς`, and `k₂` is within `K M ς` of `h₀g₁⁻¹`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondOutput.adBound_secondGauge`: `‖Ad_{k₂}^{±1}‖ ≤ 4`
  on `T`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondOutput.adBound_secondGauge_boundaryStrip`:
  `‖Ad_{k₂}^{±1}‖ ≤ 16` on the boundary strip of `Y₁`.

## References

* Core, `lem:third-exists`, `prop:second-configuration`, `eq:second-frame-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The adjoint action of an element near one of `G`** (Core, the proof of `lem:third-exists`): if
`kκ⁻¹` and its inverse are within `a ≤ 1` of `1` for a `κ ∈ G`, then `‖Ad_k^{±1}‖ ≤ 1 + 3a`. -/
theorem AnchorBound.adBound_of_mul_inv {k κ : GLN} {a : ℝ} (hκ : κ ∈ G.carrier)
    (h : AnchorBound (k * κ⁻¹) a) (ha : a ≤ 1) : AdBound k (1 + 3 * a) := by
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans h.1
  simpa using (adBound_three_mul h ha).mul (by positivity) zero_le_one (adBound_of_mem hκ le_rfl)

namespace Label.AreSmallOld

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {Cfl Cl e C₂₈ ϑcol ϑf ϑ cg t τ₀ tΛ ϑ₂ e₃ ς : ℝ} {Cβ : ℝ → ℝ} {B : FlowBase N C.toScales}
  {𝔄 A₀ y₃ y : Form1 N C.size} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {v u₀ k₃ h g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {θ χ₂ : Site C.size → ℝ}
  {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
  {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {J : LinkArgument N C.toScales}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The number `ς` of `eq:second-smallness` is at least the sum of the constants of the reference
field and of the base. -/
theorem IsSecondArgument.le_of_nonneg
    (h : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ₂ e₃ ς B g₀ 𝔄 A k₃)
    (hY : Y.Nonempty) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑ₂ + e₃) : t ≤ ς := by
  obtain ⟨m₃, m₂, hm₃, hm₂, -, hle⟩ := h.exists_le
  linarith [hm₃.nonneg hY]

/-- **The second configuration off the old regions** (Core, the proof of `lem:third-exists`, from
`prop:second-configuration`), in the units of the label: `exists_form_and_anchorBound` on a union
`T` of cells of `T^{(n)}` at the distance `(7M_c + 3)a_n` from the complement of `Y₂` which does not
meet the sets `X^{∼-2}`.  Let the pair have the conclusions of the proposition, for the maps `𝒜`,
`E`, `υ` and `g` of the two lemmata, and satisfy its hypotheses at the number `ς`, and let the
transformation `g₂` of the base be on `T` within `ς` of a function `g₁` with values in `G`.  Then
`c₂ = (e^{ia₀F}U)^{k₂}` on `T` for `k₂ = h̄₂ῡ₂g₂⁻¹`, with `F` in `𝔤^c` and `a_i‖F‖ ≤ K M ς`, and
`k₂` is within `K M ς` of the function `h₀g₁⁻¹`, `h₀` at the points of the determining set. -/
theorem IsSecondOutput.exists_form_secondGauge
    (out : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀
      θ u₀ y₃ k₃ χ₂ J h (𝒜 J) (E J) (υ J) y (g ⟨J.toFlowBase, 𝒜 J, E J⟩)
        (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h))
    (hJ : J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃)
    (hA₂ : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ₂ e₃ ς B g₀ 𝔄 A k₃)
    (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (he : 0 ≤ e) (hee : e ≤ e₃)
    (ht : 0 ≤ t) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ₂ : 0 ≤ ϑ₂) {T : Finset (Site C.size)}
    (hT : (C.cells n ℓ.ord_le).IsUnion T)
    (hT₁ : DistGE ((7 * C.L ^ 𝔫.toBoundaryParams.eMc + 3) * C.L ^ n) T
      ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ)
    (hTX : ∀ x ∈ T, ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) {g₁ : Site C.size → GLN}
    (hg : ∀ x ∈ T, g₁ x ∈ G.carrier ∧ AnchorBound (g₀ x * (g₁ x)⁻¹) ς) {K : ℝ}
    (hK : K = 4 + 4 * C₂₈ + (2 * Cfl + 16 * |cg|) * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl))
    (hsmall : K * (C.M * ς) ≤ 1) :
    ∃ F : Form1 N C.size,
      (∀ b ∈ bondsIn T, F b.1 b.2 ∈ G.lieC ∧
        ℓ.toDomainSeq.spacingAt b.2 * ‖F b.1 b.2‖ ≤ K * (C.M * ς)) ∧
      (∀ x ∈ T, h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h x ∈ G.complexified ⊔ G.carrier ∧
        AnchorBound (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h x *
          (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v
            (bc (𝔖₂).D'.toDomSeq x) * (g₁ x)⁻¹)⁻¹) (K * (C.M * ς))) ∧
      EqOnBondsIn T (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂)
          ((C.pi n ℓ.ord_le).unionSites Y) Z A)
        ((expMul (C.spacing 0 : ℂ) F Z.base.toConfig).gauge
          (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h)) := by
  subst hJ
  obtain ⟨m₃, m₂, hm₃, hm₂₀, hm₂, hle⟩ := hA₂.exists_le
  have hm₃₀ := hm₃.nonneg hD.first.isConn.nonempty
  have hTY₂ := subset_of_distGE_compl hT₁
  have hTW : T ⊆ (𝔖₂).Y := fun x hx ↦ mem_sdiff.2 ⟨hTY₂ hx,
    h𝒳.notMem_chainNbhd_of_forall_notMem (hTX x hx) (by norm_num)⟩
  have hsc {x} (hx : x ∈ T) := h𝒳.sc_outerSeqOn_eq_label hL 𝔫.toBoundaryParams hT₁ hx (hTX x hx)
  have hsc' {x} (hx : x ∈ T) := h𝒳.sc_chainOldSeq_eq_label hL (hTX x hx)
  have H := IsSecondOutput.exists_form_and_anchorBound (𝒜 := 𝒜) (E := E) (υ := υ) (g := g) out rfl
    hD.enlargeSites_subset hδ hCfl hCl hC₂₈ he (by linarith) hτ₀ (by linarith)
    (fun x hx ↦ (hm₃ x hx).trans (by linarith)) (fun x hx ↦ (hm₂ x hx).trans (by linarith))
    (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le hT fun x hx ↦ (hsc hx).trans_le (ℓ.sc_le x)) hTW
    (fun x hx ↦ (hsc' hx).trans (hsc hx).symm) hT₁
    hg hK hsmall
  obtain ⟨⟨F, hF, hFe⟩, hk⟩ := H
  refine ⟨F, fun b hb ↦ ⟨(hF b hb).1, ?_⟩, fun x hx ↦
    ⟨sup_comm G.carrier G.complexified ▸ out.secondConfig.gauge_mem x (hTW hx), hk x hx⟩,
    (out.secondConfig.eq_gauge.mono hTW).trans fun b hb ↦ ?_⟩
  · rw [DomainSeq.spacingAt, ← hsc' (mem_bondsIn.1 hb).1]
    exact (hF b hb).2
  · rw [Config.gauge, Config.gauge, hFe b hb]

/-- **`‖Ad_{k₂}^{±1}‖ ≤ 4` off the old regions** (Core, the proof of `lem:third-exists`, where the
bound is `16`), for `k₂ = h̄₂ῡ₂g₂⁻¹` at a pair with the conclusions of `prop:second-configuration`,
in the setting of `exists_form_secondGauge`. -/
theorem IsSecondOutput.adBound_secondGauge
    (out : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀
      θ u₀ y₃ k₃ χ₂ J h (𝒜 J) (E J) (υ J) y (g ⟨J.toFlowBase, 𝒜 J, E J⟩)
        (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h))
    (hJ : J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃)
    (hA₂ : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ₂ e₃ ς B g₀ 𝔄 A k₃)
    (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (he : 0 ≤ e) (hee : e ≤ e₃)
    (ht : 0 ≤ t) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ₂ : 0 ≤ ϑ₂) {T : Finset (Site C.size)}
    (hT : (C.cells n ℓ.ord_le).IsUnion T)
    (hT₁ : DistGE ((7 * C.L ^ 𝔫.toBoundaryParams.eMc + 3) * C.L ^ n) T
      ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ)
    (hTX : ∀ x ∈ T, ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) {g₁ : Site C.size → GLN}
    (hg : ∀ x ∈ T, g₁ x ∈ G.carrier ∧ AnchorBound (g₀ x * (g₁ x)⁻¹) ς)
    (hsmall : (4 + 4 * C₂₈ + (2 * Cfl + 16 * |cg|) * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl)) *
      (C.M * ς) ≤ 1) :
    ∀ x ∈ T, AdBound (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h x) 4 := fun x hx ↦ by
  obtain ⟨_, -, hk, -⟩ := IsSecondOutput.exists_form_secondGauge (𝒜 := 𝒜) (E := E) (υ := υ)
    (g := g) out hJ hA₂ hD hδ hCfl hCl hC₂₈ he hee ht hτ₀ htΛ hϑ₂ hT hT₁ hTX hg rfl hsmall
  exact ((hk x hx).2.adBound_of_mul_inv (G.carrier.mul_mem (out.source.reference_mem _)
    (G.carrier.inv_mem (hg x hx).1)) hsmall).mono (by linarith)

/-- The sites of `Y₁` off the sets `X^{∼-2}` are a union of cells of `T^{(n)}`, if `Y₁` is one. -/
theorem _root_.CoreLean.WilsonLoop.Label.isUnion_filter_notMem_componentInterior
    {Y₁ : Finset (Site C.size)} (hY₁ : (C.cells n ℓ.ord_le).IsUnion Y₁) (k : ℕ) :
    (C.cells n ℓ.ord_le).IsUnion {x ∈ Y₁ | ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X k} :=
  fun x hx w hw ↦ by
    obtain ⟨hxY, hxX⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hY₁ x hxY hw, fun X hX h ↦ hxX X hX ?_⟩
    exact isUnion_cells_componentInterior X k w h
      (CubeGrid.mem_sites.2 (CubeGrid.mem_sites.1 hw).symm)

/-- **`‖Ad_{k₂(x)}^{±1}‖ ≤ 16` within `6M_c a_n` of the complement of `Y₁`** (Core, the proof of
`lem:third-exists`): `adBound_secondGauge` on the boundary strip of the domain `Y₁` of a chain, for
a pair whose base has in the second link a transformation within `ς` of a function with values in
`G` on `Y₁` off the sets `X^{∼-2}`. -/
theorem IsSecondOutput.adBound_secondGauge_boundaryStrip
    (out : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀
      θ u₀ y₃ k₃ χ₂ J h (𝒜 J) (E J) (υ J) y (g ⟨J.toFlowBase, 𝒜 J, E J⟩)
        (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h))
    (hJ : J = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃)
    (hA₂ : h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ₂ e₃ ς B g₀ 𝔄 A k₃)
    (hD : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (he : 0 ≤ e) (hee : e ≤ e₃)
    (ht : 0 ≤ t) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ₂ : 0 ≤ ϑ₂) {Y₁ Y₄ : Finset (Site C.size)}
    (hY : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
      ((C.pi n ℓ.ord_le).unionSites Y) Y₄) {g₁ : Site C.size → GLN}
    (hg : ∀ x ∈ Y₁, (∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) →
      g₁ x ∈ G.carrier ∧ AnchorBound (g₀ x * (g₁ x)⁻¹) ς)
    (hsmall : (4 + 4 * C₂₈ + (2 * Cfl + 16 * |cg|) * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl)) *
      (C.M * ς) ≤ 1) :
    ∀ x ∈ ℓ.boundaryStrip 𝔫.toBoundaryParams Y₁,
      AdBound (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h x) 16 := fun x hx ↦ by
  have hcell : (C.cells n ℓ.ord_le).IsUnion Y₁ :=
    hY.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  refine (IsSecondOutput.adBound_secondGauge (𝒜 := 𝒜) (E := E) (υ := υ) (g := g) out hJ hA₂ hD hδ
    hCfl hCl hC₂₈ he hee ht hτ₀ htΛ hϑ₂
    (isUnion_filter_notMem_componentInterior (𝒳 := 𝒳) hcell 2)
    ((hY.distGE (by omega)).mono le_rfl (filter_subset _ _) subset_rfl)
    (fun x hx ↦ (mem_filter.1 hx).2) (fun x hx ↦ hg x (mem_filter.1 hx).1 (mem_filter.1 hx).2)
    hsmall x (mem_filter.2 ⟨boundaryStrip_subset hx, ?_⟩)).mono (by norm_num)
  exact forall_notMem_componentInterior_of_mem_boundaryStrip hL hY.unionSites_subset hx

end Label.AreSmallOld

end CoreLean.WilsonLoop

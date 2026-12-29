module

public import CoreLean.WilsonLoop.Core.AnchorReaction
public import CoreLean.WilsonLoop.Core.CurrentMoveForms

/-!
# The frame of the plain chain at the anchors of a kept region

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:plain-chain` and `lem:anchor-reaction`.  The
links of the plain chain are formed with data of `lem:chain-link` to which the treated components
contribute nothing: the forms `𝒜°`, `𝐇'` and the function `E°` vanish.  So its sources
`eq:chain-sources` are those of the field `𝔄` of the move alone, and the transformation `k^p_1` of
its frame satisfies the bound `eq:anchor-reaction` without the last term.

## Main definitions

* `LinkArgument.IsPlain`: the data of a link of the plain chain.
* `Label.AreSmallOld.plainGauge`: the transformation `k^p_1` of the frame of the plain chain.

## Main statements

* `Label.AreSmallOld.chainSource_eq_moveSource`: `𝔑(x) = n'_𝔄(x)` for the plain chain.
* `Label.AreSmallOld.plainGauge_eq`: `k^p_1(y) = g₃(y)⁻¹g₂(y)⁻¹g₁(y)⁻¹`, as in
  `lem:kept-anchors`(ii).
* `Label.AreSmallOld.anchorBound_plainGauge`: `lem:kept-anchors`(ii) for the plain chain.
* `Label.AreSmallOld.anchorBound_plainGauge_of_anchorMove`: `lem:anchor-reaction` for it.

## Implementation notes

* **The transformations `h`.**  The base of each link is the configuration `W^p_{i+1}` of the frame
  before it, and the link is formed with the averages of `c^p_{i+1} = (W^p_{i+1})^{k^p_{i+1}}` or of
  `𝐔`.  So the transformation `h` of the link is `k^p_{i+1}` at the points of the determining set,
  and `1` for the first link.
* **The configurations.**  The statements are about the maps of the two lemmata at the data of the
  plain chain.  That `(W^p_i, k^p_i)` is a frame of the configuration `c^p_i` of
  `Core/PlainChain.lean` is a conclusion of `prop:first-configuration` and of its analogues for
  these data, and is not proved here.

## References

* Core `def:plain-chain`, `lem:anchor-reaction`, `lem:kept-anchors`, `eq:chain-sources`, `eq:link`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid SmallFieldBlocks

variable {N : ℕ}

/-- **The data of a link of the plain chain** (Core, `def:plain-chain`): `𝒜° = 0`, `𝐇' = 0` and
`E° = 0`. -/
structure LinkArgument.IsPlain {S : Scales} (J : LinkArgument N S) : Prop where
  inner_eq : J.inner = 0
  outer_eq : J.outer = 0
  exponent_eq : J.exponent = fun _ _ _ ↦ 0

/-- The weighted supremum of the function `0` is zero. -/
theorem DomainSeq.decaySup_zero {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {ι : Type*} [Finite ι] {δ : ℝ} {Q : ι → Prop} {p : ι → Site S.size}
    (x : Site S.size) : D.decaySup δ Q p (fun _ ↦ 0) x = 0 :=
  le_antisymm ((RetainedSmallField.supOn_le_iff le_rfl).2 fun _ _ ↦ (mul_zero _).le)
    (DomainSeq.decaySup_nonneg fun _ ↦ le_rfl)

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the third link. -/
local notation "𝔖₁" =>
  thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)

/-- **The sources of the plain chain are those of the move** (Core, the remark after
`def:plain-chain`): `𝔑(x) = n'_𝔄(x)` for links with `𝒜° = 0`, `𝐇' = 0` and `E° = 0`. -/
theorem chainSource_eq_moveSource {χ₁ χ₂ χ₃ : Site C.size → ℝ} {J₁ J₂ J₃ : LinkArgument N
    C.toScales}
    (h₁ : J₁.IsPlain) (h₂ : J₂.IsPlain) (h₃ : J₃.IsPlain) (x : Site C.size) :
    chainSource h𝒳 hL 𝔫 ν Y₁ Y₂ Y₃ Z χ₁ χ₂ χ₃ J₁ J₂ J₃ x =
      h𝒳.moveSource hL 𝔫 ν Y₃ Z J₃.fluctuation x := by
  rw [chainSource, h₁.inner_eq, h₁.outer_eq, h₁.exponent_eq, h₂.inner_eq, h₂.outer_eq,
    h₂.exponent_eq, h₃.outer_eq, h₃.exponent_eq]
  simp only [map_zero, LocalisedSetting.fieldSource, LocalisedSetting.boundarySource,
    LocalisedSetting.exponentSource, unitNorm_zero, LocalisedSetting.unitHolder_zero, norm_zero,
    ite_self, add_zero, DomainSeq.decaySup_zero]
  rfl

variable [CompactSpace G.carrier]

variable (h𝒳 hL 𝔫 Y₁ Y₂ Y₃) in
/-- **The transformation `k^p_1` of the frame of the plain chain** (Core, `def:plain-chain`), for
the maps `M_i` of the two lemmata in the three settings at the data `J_i`: the transformation
`k = h̄ῡg⁻¹` of `eq:link` with `h = 1` for the first link, and with that of the link before for the
other two. -/
def plainGauge (M₁ M₂ M₃ : LinkMaps N C.toScales G) (J₁ J₂ J₃ : LinkArgument N C.toScales) :
    Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  (𝔖₁).linkGauge M₁.move M₁.exponent M₁.factor M₁.gauge J₁
    ((𝔖₂).linkGauge M₂.move M₂.exponent M₂.factor M₂.gauge J₂
      ((𝔖₃).linkGauge M₃.move M₃.exponent M₃.factor M₃.gauge J₃ 1))

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ϑcol ϑf ϑ Cl Cfl cg τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ} {Cβ : ℝ → ℝ} {M₁ M₂ M₃ : LinkMaps N C.toScales G}
  {J₁ J₂ J₃ : LinkArgument N C.toScales} {y : Site C.size}

/-- **The frame of the plain chain away from the treated components** (Core, `lem:kept-anchors`(ii)
and the remark after `def:plain-chain`): `k^p_1(y) = g₃(y)⁻¹g₂(y)⁻¹g₁(y)⁻¹` at a point of the
determining set of the sequence of the label, outside the union `𝒵` of the components of `𝒳` and at
an `ℓ^∞`-distance of at least `M a_n` from the complement of `Y₁`. -/
theorem plainGauge_eq
    (H : h𝒳.IsLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁)
      (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    h𝒳.plainGauge hL 𝔫 Y₁ Y₂ Y₃ M₁ M₂ M₃ J₁ J₂ J₃ y =
      ((M₃.eval τ₃ s₃ J₃).gauge y)⁻¹ * ((M₂.eval τ₂ s₂ J₂).gauge y)⁻¹ *
        ((M₁.eval τ₁ s₁ J₁).gauge y)⁻¹ := by
  have hyY₂ (z) (hz : z ∉ (C.pi n ℓ.ord_le).unionSites Y₂) := hyY z fun h ↦ hz (H.subset₁₂ h)
  have hyY₃ (z) (hz : z ∉ (C.pi n ℓ.ord_le).unionSites Y₃) := hyY₂ z fun h ↦ hz (H.subset₂₃ h)
  refine (linkGauge_outerSetting_eq_mul_inv (𝒜 := M₁.move) (E := M₁.exponent) (υ := M₁.factor)
    (fun _ ↦ Iff.rfl) H.link₁ hyB hyZ hyY).trans (congrArg (· * _) ?_)
  refine (linkGauge_outerSetting_eq_mul_inv (𝒜 := M₂.move) (E := M₂.exponent) (υ := M₂.factor)
    (fun _ ↦ mem_chainOldΩ_of_notMem_treatedRegion hyZ) H.link₂ hyB hyZ hyY₂).trans
      (congrArg (· * _) ?_)
  exact (linkGauge_firstSetting_eq_mul_inv (𝒜 := M₃.move) (E := M₃.exponent) (υ := M₃.factor)
    H.link₃ hyB hyZ hyY₃).trans (one_mul _)

/-- **`lem:kept-anchors`(ii) for the plain chain** (Core, the remark after `def:plain-chain`):
`‖k^p_1(y)^{±1} - 1‖ ≤ K_a 𝔫₁(y)` with `K_a = 8c_gC`, where the number `𝔫₁(y)` is formed with the
sources `n'_𝔄` alone (`chainSource_eq_moveSource`), if these are at most `ϑ₆` with
`c_gCϑ₆ ≤ 1/16`. -/
theorem anchorBound_plainGauge
    (H : h𝒳.IsLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁)
      (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃))
    (h₁ : J₁.IsPlain) (h₂ : J₂.IsPlain) (h₃ : J₃.IsPlain) {ϑ₆ : ℝ} (hϑ₆ : 0 ≤ ϑ₆)
    (hsmall : cg * (chainSourceConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1 / 16)
    (h𝔄 : ∀ x ∈ (𝔖₁).Y, h𝒳.moveSource hL 𝔫 ν Y₃ Z J₃.fluctuation x ≤ ϑ₆)
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    AnchorBound (h𝒳.plainGauge hL 𝔫 Y₁ Y₂ Y₃ M₁ M₂ M₃ J₁ J₂ J₃ y)
      (8 * cg * chainSourceConst C.L ν.rate Cfl Cl *
        h𝒳.nearChainSource hL 𝔫 ν Y₁ Y₂ Y₃ Z M₁.cutoff M₂.cutoff M₃.cutoff J₁ J₂ J₃ y) := by
  rw [plainGauge_eq H hyB hyZ hyY]
  exact anchorBound_inv_gauge H hϑ₆ hsmall
    (fun x hx ↦ (chainSource_eq_moveSource h₁ h₂ h₃ x).trans_le (h𝔄 x hx)) hyB hyZ hyY

/-- **`lem:anchor-reaction` for the plain chain** (Core): the transformation `k^p_1(y)` of the frame
satisfies the bound `eq:anchor-reaction` without the last term,

  `‖k^p_1(y)^{±1} - 1‖ ≤ (1/32) θ^a_m 2^{-(n-m)}`, `θ^a_m = c_a c ρ_{0,m}`,

under the hypotheses of `anchorBound_of_anchorMove` on the field `𝔄` of the move, with
`K_a = 8c_gC`. -/
theorem anchorBound_plainGauge_of_anchorMove
    (H : h𝒳.IsLinkChain hL 𝔫 hr hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁)
      (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃))
    (h₁ : J₁.IsPlain) (h₂ : J₂.IsPlain) (h₃ : J₃.IsPlain) {ϑ₆ : ℝ} (hϑ₆ : 0 ≤ ϑ₆)
    (hsmall : cg * (chainSourceConst C.L ν.rate Cfl Cl * ϑ₆) ≤ 1 / 16)
    (h𝔄₆ : ∀ x ∈ (𝔖₁).Y, h𝒳.moveSource hL 𝔫 ν Y₃ Z J₃.fluctuation x ≤ ϑ₆)
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z)
    {Ka ca c chat : ℝ} {ρ : ℕ → ℝ} {m : ℕ} (hKa : Ka = 8 * cg * chainSourceConst C.L ν.rate Cfl Cl)
    (hδ : 0 < ν.rate) (hKa₀ : 0 < Ka) (hca : 0 < ca) (hc : 0 ≤ c) (hchat : 0 < chat)
    (hcaK : ca ≤ 2 ^ 10 * C.L ^ 2 * chat * Ka)
    (hlog : 8 * Real.log C.L ≤ 27 * ν.rate * C.L ^ C.eM) (hρ : ∀ i, 0 ≤ ρ i)
    (hmono : ∀ i j, i ≤ j → j ≤ n → ρ i ≤ ρ j)
    (hgrow : ∀ i j, i < j → j ≤ n → ρ j ≤ 3 / 4 * 2 ^ (j - i) * ρ i)
    (hlayer : ∀ z, (dinf y z : ℝ) ≤ anchorDistance C.L ν.rate chat Ka ca * C.L ^ m →
      (h𝒳.chainNewSeq hL).toDomSeq.sc z = m)
    (h𝔄 : h𝒳.IsAnchorMove hL 𝔫 Y₃ Z J₃.fluctuation m y (anchorDistance C.L ν.rate chat Ka ca)
      (anchorMoveConst Ka * (ca * (c * ρ m)) * 4⁻¹ ^ (n - m)) (chat * c) ρ) :
    AnchorBound (h𝒳.plainGauge hL 𝔫 Y₁ Y₂ Y₃ M₁ M₂ M₃ J₁ J₂ J₃ y)
      (1 / 32 * (ca * (c * ρ m)) * 2⁻¹ ^ (n - m)) := by
  have h := anchorBound_of_anchorMove (δ' := 0) (K𝒵 := 0) (t := 0) hδ le_rfl hKa₀ hca hc hchat hcaK
    hlog hρ hmono hgrow hlayer hyZ h𝔄
    (fun x t _ ↦ by rw [chainSource_eq_moveSource h₁ h₂ h₃, zero_mul, add_zero])
    (hKa ▸ anchorBound_plainGauge H h₁ h₂ h₃ hϑ₆ hsmall h𝔄₆ hyB hyZ hyY)
    fun v _ ↦ DomainSeq.siteDist_nonneg _ _ _
  simpa only [mul_zero, zero_mul, add_zero] using h

end Label.AreSmallOld

end CoreLean.WilsonLoop

end

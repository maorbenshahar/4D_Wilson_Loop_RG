module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.SecondConfigReal
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesAverages

/-!
# The second configuration as a transform of a small move of the reference field

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:third-exists`, "The function
`B̂_1`": the second configuration at a pair and the field `c_2^r` of the centre "are transforms of
averages of moves of `U` by fields [of the size `ς`] by transformations within `K(ς + …)` of `id`".
The transformations are near a function with values in `G` which does not depend on the pair.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.centre_notMem_of_mem_boundaryBonds_secondSetting`: no
  boundary bond of the second link is near a set `T` with `T^{∼1} ⊆ Y₂`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSecondOutput.exists_form_and_anchorBound`: at a pair with
  the conclusions of `prop:second-configuration`, `c₂ = (e^{ia₀A}U)^k` on `T`, with `a_n|A|` and
  `|kκ⁻¹ - 1|` at most `K M ς`, for `κ = h₀g₂⁻¹`.

## References

* Core, `lem:third-exists`, `prop:second-configuration`, `lem:chain-link`, `lem:collar-flow`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- `6M_c + 2 ≤ M` for `M_c = L^{e_{Mc}}` with `e_{Mc} + 2 ≤ e_M`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.six_mul_pow_add_two_le_M {C : CubeSystem}
    (hL : 28 ≤ C.L) {e : ℕ} (he : e + 2 ≤ C.eM) : 6 * C.L ^ e + 2 ≤ C.M := by
  have h₁ : C.L ^ (e + 2) ≤ C.M := Nat.pow_le_pow_right C.L_pos he
  have h₂ : 1 ≤ C.L ^ e := Nat.one_le_pow _ _ C.L_pos
  have h₃ : C.L ^ e * 8 ≤ C.L ^ e * C.L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add] at h₁
  omega

/-- **No boundary bond of the second link is near a set `T` with `T^{∼1} ⊆ Y₂`** (Core, the proof of
`prop:second-configuration`): the sites of `S_∂` lie within `6M_c a_n` of the complement of `Y₂`. -/
theorem centre_notMem_of_mem_boundaryBonds_secondSetting [CompactSpace G.carrier]
    {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
    {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {T Y₂ : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 T ⊆ Y₂) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.secondSetting 𝔟 hL Y₂).boundaryBonds n Y₂ i hi) {y : Site (C.cellNum i)}
    (hy : y = b.2 ∨ y = b.2 + unit _ b.1) : (C.cells i hi).centre y ∉ T := fun hyT ↦ by
  obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
  have hempty : (h𝒳.secondSetting 𝔟 hL Y₂).D'.Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (hR := le_rfl) (heMc_le := le_rfl) n.lt_succ_self
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds hempty (mem_sdiff.1 hb₁).1
  have hcy : (C.cells i hi).centre y ∈ C.bondCells hi b := by
    rcases hy with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  have key {w : Site (C.cellNum i)} (hw : w = b.2 ∨ w = b.2 + unit _ b.1) :
      (C.cells i hi).centre w ∉ (h𝒳.secondSetting 𝔟 hL Y₂).boundarySites n Y₂ := fun h ↦ by
    obtain ⟨z, hz, hwz⟩ := mem_siteNbhd.1 (mem_inter.1 h).2
    refine mem_compl.1 hz (hY (CubeGrid.siteNbhd_subset_enlargeSites _ 1 T
      (mem_siteNbhd.2 ⟨_, hyT, ?_⟩)))
    have h₁ := C.dinf_centre_le_of_mem_bondCells hcy hw
    have h₂ := dinf_triangle z ((C.cells i hi).centre w) ((C.cells i hi).centre y)
    rw [dinf_comm z ((C.cells i hi).centre w),
      dinf_comm ((C.cells i hi).centre w) ((C.cells i hi).centre y)] at h₂
    have h₃ : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
    have h₄ := Nat.mul_le_mul_right (C.L ^ n)
      (CubeSystem.six_mul_pow_add_two_le_M hL 𝔟.eMc_add_two_le)
    rw [add_mul] at h₄
    rw [mul_one, C.pi_side]
    omega
  exact (Scales.mem_bondsMeeting.1 hb₂).elim (key (.inl rfl)) (key (.inr rfl))

variable [NeZero N] [CompactSpace G.carrier] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- **The second configuration is the transform of a small move of the reference field** (Core, the
proof of `lem:third-exists`, "The function `B̂_1`", from `prop:second-configuration`).  Let `T` be a
union of cells of `T^{(n)}` in `Y₂ ∖ 𝒲₂` and in the last domain of the second link, with
`T^{∼1} ⊆ Y₂`, and let the pair have the conclusions of the proposition, with sources and a base
constant `τ₀` which are at most `ς`.  Let `g₁` be a function with values in `G` on `T` such that the
transformation `g₂` of the base is there within `ς` of `g₁`; if the base is real this is `g₂`.  For
`S = 2C_fl(2 + C_l) + 2C₂₈ + C_l` and `K = 4 + 4C₂₈ + (2C_fl + 16|c_g|)S` let `K M ς ≤ 1`.  Then

* `e^{ia₀𝔶₂}W₀ = e^{ia₀A}U` on `T` for a form `A` with values in `𝔤^c` and `a_n|A| ≤ K M ς`;
* `k₂(x)κ(x)⁻¹` and its inverse are within `KMς` of `1` for `κ(x) = h₀(y)g₁(x)⁻¹`, `y` the point of
  the determining set with `x` in its block.  The function `κ` has its values in `G`, and
  `h₀` does not depend on the pair.

The function `υ` of `lem:chain-link` is `1` at the blocks in `T`, which are far from the boundary
bonds. -/
theorem IsSecondOutput.exists_form_and_anchorBound
    {Cfl Cl e C₂₈ ϑcol ϑf ϑ cg t τ₀ ς : ℝ} {Cβ : ℝ → ℝ} {B : FlowBase N C.toScales}
    {𝔄 A₀ y₃ y : Form1 N C.size} {A : ℓ.ChainArguments N}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {v u₀ k₃ h : Site C.size → GLN} {θ χ₂ : Site C.size → ℝ} {J : LinkArgument N C.toScales}
    {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
    {E : LinkArgument N C.toScales → LayerValues Mat C.toScales}
    {υ : LinkArgument N C.toScales → Site C.size → GLN}
    {g : FlowArgument N C.toScales → Site C.size → GLN}
    (out : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr₂ Z Wp Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀
      θ u₀ y₃ k₃ χ₂ J h (𝒜 J) (E J) (υ J) y (g ⟨J.toFlowBase, 𝒜 J, E J⟩)
        (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h))
    (hJ : J.fluctuation = y₃) (hY : (C.pi n ℓ.ord_le).enlargeSites 1
      ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ (C.pi n ℓ.ord_le).unionSites Y)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hC₂₈ : 0 ≤ C₂₈) (he : 0 ≤ e) (heς : e ≤ ς)
    (hτ₀ : 0 ≤ τ₀) (hτς : τ₀ ≤ ς) (h₃ : h𝒳.IsSourceBound hL 𝔫 ν Y Z 𝔄 A.form₃ ς)
    (h₂ : ∀ x ∈ (𝔖₂).Y, (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂))
      ν.rate ((U₂).extend 1).toConfig J.outer x ≤ ς)
    {T : Finset (Site C.size)} (hT : (C.cells n ℓ.ord_le).IsUnion T) (hTY : T ⊆ (𝔖₂).Y)
    (hTΩ : T ⊆ (𝔖₂).D'.Ω n)
    (hT₁ : (C.pi n ℓ.ord_le).enlargeSites 1 T ⊆ (C.pi n ℓ.ord_le).unionSites Y₂)
    {g₁ : Site C.size → GLN}
    (hg : ∀ x ∈ T, g₁ x ∈ G.carrier ∧ AnchorBound (J.gauge x * (g₁ x)⁻¹) ς) {K : ℝ}
    (hK : K = 4 + 4 * C₂₈ + (2 * Cfl + 16 * |cg|) * (2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl))
    (hsmall : K * (C.M * ς) ≤ 1) :
    (∃ F : Form1 N C.size,
      (∀ b ∈ bondsIn T, F b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖F b.1 b.2‖ ≤ K * (C.M * ς)) ∧
      EqOnBondsIn T (expMul (C.spacing 0 : ℂ) y J.config)
        (expMul (C.spacing 0 : ℂ) F Z.base.toConfig)) ∧
    ∀ x ∈ T, AnchorBound (h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h x *
      (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v
        (bc (𝔖₂).D'.toDomSeq x) * (g₁ x)⁻¹)⁻¹) (K * (C.M * ς)) := by
  have hς : 0 ≤ ς := he.trans heς
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς C.one_le_cast_M
  have hMς : 0 ≤ C.M * ς := hς.trans hςM
  have hYY := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY
  set S := 2 * Cfl * (2 + Cl) + 2 * C₂₈ + Cl with hS
  have hS₀ : 0 ≤ S := by positivity
  have hKς : K * (C.M * ς) = 4 * (C.M * ς) + 4 * (C₂₈ * (C.M * ς)) +
      2 * (Cfl * (S * (C.M * ς))) + 16 * (|cg| * (S * (C.M * ς))) := by rw [hK]; ring
  have p₁ : 0 ≤ C₂₈ * (C.M * ς) := by positivity
  have p₂ : 0 ≤ Cfl * (S * (C.M * ς)) := by positivity
  have p₃ : 0 ≤ |cg| * (S * (C.M * ς)) := by positivity
  rw [hKς] at hsmall ⊢
  -- the sources of the flow
  have hsrc (x) (hx : x ∈ (𝔖₂).Y) :
      (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig (𝒜 J) x +
        (𝔖₂).dataNorm ν.rate (E J) x ≤ 2 * (S * (C.M * ς)) := by
    have k₁ := out.chainLink.weightedUnitNorm_le x hx
    have k₂ := out.chainLink.dataNorm_le x hx
    have k₃ := out.source.sources_le_mul hYY hδ hCfl hCl hC₂₈ he heς h₃ h₂ hx
    have k₄ := out.firstConfig.weightedUnitNorm_le hY hδ hCfl hCl he x
    rw [hJ] at k₁
    linarith
  -- the unit on `T`
  have hempty : (𝔖₂).D'.Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (hR := le_rfl) (heMc_le := le_rfl) n.lt_succ_self
  have hsc' (x) (hx : x ∈ T) : (𝔖₂).D'.toDomSeq.sc x = n :=
    ((𝔖₂).D'.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨hTΩ hx, by simp [hempty]⟩)).symm
  have hsc (x) (hx : x ∈ T) : (𝔖₂).D.toDomSeq.sc x = n := by
    refine ((𝔖₂).D.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨?_, ?_⟩)).symm
    · exact chainCutΩ_subset_chainOldΩ n (h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL
        𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le n
          (DomainSeq.localisedSeq_Ω_subset (hR := le_rfl) (heMc_le := le_rfl) n (hTΩ hx)))
    · rw [secondSetting_D, chainOldSeq_Ω, chainOldΩ_of_gt n.lt_succ_self]
      exact notMem_empty x
  have hbcT (x) (hx : x ∈ T) : bc (𝔖₂).D'.toDomSeq x ∈ T :=
    (DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le hT (hsc' x hx).le).2 hx
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨F, hF, hFe, hFb, -⟩ := out.collarFlow.exists_form
    have hTX := bondsIn_mono (hTY.trans (𝔖₂).Y_subset_X)
    refine ⟨F, fun b hb ↦ ⟨hF b (hTX hb), ?_⟩, (hFe.mono (hTY.trans
      (𝔖₂).Y_subset_X)).trans fun b hb ↦ ?_⟩
    · have hbT := (mem_bondsIn.1 hb).1
      have h₁ := (hFb _ hsrc b.2 (hTY hbT)).1
      rw [DomainSeq.spacingAt, hsc _ hbT] at h₁
      refine ((mul_norm_le_unitNorm (C.spacing_pos n).le b.1).trans h₁).trans ?_
      have q₁ : Cfl * (2 * (S * (C.M * ς))) * τ₀ ≤ 1 * ς := by
        gcongr
        linarith
      linarith
    · exact congrArg (expU _ * ·) (SupportField.eqOnBondsIn_toConfig_extend_restrict _ _ 1 b
        (hTX hb))
  · have hxY := hTY hx
    obtain ⟨w, -, hw, hhw⟩ := out.source.transform (bc (𝔖₂).D'.toDomSeq x)
      (mem_sdiff.1 (hTY (hbcT x hx))).1
    have hυ := out.chainLink.factor_eq_one x hxY fun i hi b hb ↦
      ⟨fun h ↦ centre_notMem_of_mem_boundaryBonds_secondSetting hT₁ hb (.inl rfl) (h ▸ hbcT x hx),
        fun h ↦ centre_notMem_of_mem_boundaryBonds_secondSetting hT₁ hb (.inr rfl)
          (h ▸ hbcT x hx)⟩
    have hθ := out.collarFlow.norm_gauge_sub_one_le x hxY _ fun z hz _ ↦ hsrc z hz
    rw [DomainSeq.spacingAt, DomainSeq.spacingAt, hsc _ (hbcT x hx), hsc' _ (hbcT x hx),
      div_self (C.spacing_pos _).ne', mul_one] at hθ
    set κ₀ := h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v
      (bc (𝔖₂).D'.toDomSeq x)
    have a₁ : AnchorBound w (2 * (C₂₈ * (C.M * ς))) := by
      have := mul_le_mul_of_nonneg_left hςM hC₂₈
      exact .of_norm_sub_one_le (hw.trans this) (by linarith)
    have a₂ : AnchorBound (g ⟨J.toFlowBase, 𝒜 J, E J⟩ x * (J.gauge x)⁻¹)
        (2 * (2 * (|cg| * (S * (C.M * ς))))) := by
      refine .of_norm_sub_one_le (hθ.trans ?_) (by linarith)
      have := mul_le_mul_of_nonneg_right (le_abs_self cg)
        (show 0 ≤ 2 * (S * (C.M * ς)) by positivity)
      linarith
    have a₂ := a₂.mul (hg x hx).2 (by linarith) (by linarith)
    rw [mul_assoc, inv_mul_cancel_left] at a₂
    have hV : ‖((g₁ x * κ₀⁻¹ : GLN) : Mat)‖ * ‖(((g₁ x * κ₀⁻¹)⁻¹ : GLN) : Mat)‖ ≤ 1 := by
      have hm := G.carrier.mul_mem (hg x hx).1 (G.carrier.inv_mem (out.source.reference_mem
        (bc (𝔖₂).D'.toDomSeq x)))
      rw [CStarRing.norm_of_mem_unitary (G.unitary _ hm),
        CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem hm)), one_mul]
    have a₃ := (a₁.mul (a₂.inv.conj hV) (by linarith) (by linarith)).mono
      (b := 4 * (C.M * ς) + 4 * (C₂₈ * (C.M * ς)) +
        2 * (Cfl * (S * (C.M * ς))) + 16 * (|cg| * (S * (C.M * ς)))) (by linarith)
    convert a₃ using 1
    rw [secondGauge, hυ, hhw]
    group

end Label.AreSmallOld

end CoreLean.WilsonLoop

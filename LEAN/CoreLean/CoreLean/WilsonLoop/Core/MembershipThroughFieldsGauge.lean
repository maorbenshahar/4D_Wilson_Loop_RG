module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.LinkFamilyChainLink
public import CoreLean.WilsonLoop.Core.MembershipThroughSmall
public import CoreLean.WilsonLoop.Core.ThirdConfigGauge

/-!
# The three small factors of the third gauge

## Main statements

* `Label.AreSmallOld.thirdGauge_factors` bounds the factors of the transformation
  in `eq:link` for the third configuration.
* `ChainLevel.IsRegular.thirdGaugeBound_le_source` bounds their common size by
  a multiple of the source in `eq:chain-conditions-sources`.

## Implementation notes

The block of the given sequence at an end of a boundary bond can extend
outside the domain. The outer field is tested within seven block widths
of the complement, and the base field on the enlargement. Away from these
bonds the factor of the link equals one.

## References

Core `prop:third-pair-base`, "The transformation at the centres",
`eq:third-base-centre-bound`, `prop:third-configuration`(iii),
`eq:link-bounds`, `lem:collar-flow`(i), `prop:membership-through`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

variable {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁

/-- The given block at a boundary end is within the stated boundary region.
Moreover it misses the hole and every issuing bond is in the enlargement. -/
private theorem boundary_block {x z : Site C.size} (hY : Cubes.IsUnionOfComponents 𝒳 Y₁)
    (hM : 3 ≤ C.L ^ 𝔟.eMc) (hx : x ∈ (𝔖₁).Y)
    (hb : bc (𝔖₁).D'.toDomSeq x ∈ siteNbhd (D₁)ᶜ ((6 * C.L ^ 𝔟.eMc + 1) * C.L ^ n))
    (hz : bc (𝔖₁).D.toDomSeq z = bc (𝔖₁).D.toDomSeq (bc (𝔖₁).D'.toDomSeq x)) :
    z ∈ siteNbhd D₁ (7 * C.L ^ 𝔟.eMc * C.L ^ n) ∧
      z ∈ siteNbhd (D₁)ᶜ (7 * C.L ^ 𝔟.eMc * C.L ^ n) ∧ z ∉ hole ∧
      ∀ μ, z + unit _ μ ∈ (𝔖₁).X := by
  set y := bc (𝔖₁).D'.toDomSeq x
  have hd (p) : dinf p (bc (𝔖₁).D.toDomSeq p) ≤ C.L ^ n :=
    (dinf_bc_lt (𝔖₁).D.toDomSeq p).le.trans (Nat.pow_le_pow_right C.L_pos
      (ℓ.sc_toDomainSeq_le p))
  have hzy : dinf z y ≤ 2 * C.L ^ n := by
    have h := dinf_triangle z (bc (𝔖₁).D.toDomSeq z) y
    rw [dinf_comm (bc (𝔖₁).D.toDomSeq z) y] at h
    have := hd y
    rw [← hz] at this
    have := hd z
    omega
  have hx' : dinf x y ≤ C.L ^ n := (dinf_bc_lt (𝔖₁).D'.toDomSeq x).le.trans
    (Nat.pow_le_pow_right C.L_pos ((𝔖₁).D'.le_of_mem_of_eq_empty
      ((DomainSeq.mem_toDomSeq_Ω _).1 (Blocks.DomSeq.mem_sc _ x))
      (subset_empty.1 (((𝔖₁).Ω_subset _).trans_eq (ℓ.Ω_of_lt _ n.lt_succ_self)))))
  have hzx : dinf z x ≤ 3 * C.L ^ n :=
    (dinf_triangle z y x).trans (by rw [dinf_comm y x]; omega)
  have h₀ := pow_pos C.L_pos n
  have h₁ := Nat.mul_le_mul_right (C.L ^ n) hM
  have h₂ := 𝔟.sq_mul_le_pi_side hL ℓ.ord_le
  rw [mul_assoc] at h₂
  have he : z ∈ siteNbhd (D₁)ᶜ (7 * C.L ^ 𝔟.eMc * C.L ^ n) :=
    mem_siteNbhd_of_dinf_le hb ((dinf_comm y z).trans_le hzy)
      (by rw [add_mul, one_mul, mul_assoc, mul_assoc]; omega)
  refine ⟨mem_siteNbhd.2 ⟨x, (mem_sdiff.1 hx).1, ?_⟩, he, ?_, fun μ ↦ ?_⟩
  · rw [mul_assoc]
    omega
  · intro h
    obtain ⟨X, hX, hw⟩ := mem_chainNbhd.1 h
    obtain ⟨w, hw', hzw⟩ := mem_siteNbhd.1 he
    rw [mul_assoc] at hzw
    rcases h𝒳.subset_and_distGE_or_distGE hY hX (by norm_num : 2 ≤ 10) subset_rfl with h | h
    · have := h.2 z hw w hw'
      omega
    · have := h z hw x (mem_sdiff.1 hx).1
      omega
  · apply (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 D₁
    refine mem_siteNbhd.2 ⟨x, (mem_sdiff.1 hx).1, (dinf_triangle _ z _).trans ?_⟩
    have := dinf_add_unit z μ
    rw [mul_one]
    omega

variable [NeZero N] [CompactSpace G.carrier] {ν : FlowNumbers} {𝔫 : StageNumbers C G}
  {Z : ℓ.ChainCentre G} {Cl Cfl cg ϑcol ϑf ϑ τ s : ℝ} {Cβ : ℝ → ℝ}
  {J : LinkArgument N C.toScales} {M : LinkMaps N C.toScales G}
  {m₂ Hmax : ℝ}

local notation "𝔗" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₁" => restrict (LocalisedSetting.X 𝔗) (ChainCentre.base Z)
local notation "mc" =>
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

/-- The fluctuation of the third link is the second field. Its bound at the
sites of the enlargement outside the hole follows from the second configuration. -/
theorem IsSecondConfig.third_fluctuation_le {Wp : Finset (Site C.size)} {e : ℝ}
    {𝔄 y₂ : Form1 N C.size} {A : ℓ.ChainArguments N} {J₂ : LinkArgument N C.toScales}
    {k₂ : Site C.size → GLN}
    (h₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J₂ y₂ k₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hm : ∀ z ∈ (𝔖₂).Y,
      h𝒳.secondBound hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 A.form₃ J₂ z ≤ m₂)
    {z : Site C.size} (hz : z ∈ (𝔗).X) (hz' : z ∉ hole) :
    unitNorm Z.base.toConfig y₂ (ℓ.toDomainSeq.spacingAt z) z ≤ m₂ := by
  have hz₂ : z ∈ (𝔖₂).Y := mem_sdiff.2 ⟨h₁₂ hz, hz'⟩
  rw [← unitNorm_congr (eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1)
    ((𝔖₂).Y_subset_X hz₂) ((𝔖₂).add_unit_mem_X hz₂)]
  have ha : ℓ.toDomainSeq.spacingAt z ≤ (𝔖₂).D.spacingAt z := by
    rw [secondSetting_D]
    exact DomainSeq.spacingAt_le_of_Ω_subset h𝒳.Ω_subset_chainOldΩ z
  refine (unitNorm_mono_unit (ℓ.toDomainSeq.spacingAt_pos z).le ha).trans ?_
  refine (h₂.unitNorm_le z hz₂).trans ?_
  exact hm z hz₂

/-- The bounded factors in `IsThirdPairFamily.frameGauge_eq`. The reference
gauge is evaluated at the centre of the refined block. The incoming error
bound is the one of `thirdError_centres`. -/
theorem thirdGauge_factors {h : Site C.size → GLN} {h₀ : Site C.size → G.carrier}
    {η q : ℝ}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hM : 3 ≤ C.L ^ mc)
    (hm : (𝔗).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hJ : (𝔗).IsLinkArgument n D₁ 𝔫.cubeTest.hG ν U₁ M.centre τ s J)
    (ht : τ ≤ ϑ) (hs : s ≤ ϑ) (hs₀ : 0 ≤ s) (hδ : 0 ≤ ν.rate) (hl : 0 ≤ Cl)
    (hτ : τ ≤ 1) (hq : 0 ≤ q)
    (he : ∀ z ∈ (𝔗).Y, ‖((h * (fun y ↦ (h₀ y : GLN))⁻¹)
      (bc (𝔗).D'.toDomSeq z) : Mat) - 1‖ ≤ η)
    (hg : ∀ z ∈ (𝔗).Y, ‖(J.gauge z : Mat) - 1‖ ≤ τ)
    (hB : ∀ z ∈ (𝔗).X, unitNorm Z.base.toConfig J.form (ℓ.toDomainSeq.spacingAt z) z ≤ τ)
    (h₂ : ∀ z ∈ (𝔗).X, z ∉ hole →
      unitNorm Z.base.toConfig J.fluctuation (ℓ.toDomainSeq.spacingAt z) z ≤ m₂)
    (hH : ∀ z ∈ (𝔗).X, z ∈ siteNbhd D₁ (7 * C.L ^ mc * C.L ^ n) →
      z ∈ siteNbhd (D₁)ᶜ (7 * C.L ^ mc * C.L ^ n) →
      unitNorm Z.base.toConfig J.outer (ℓ.toDomainSeq.spacingAt z) z ≤ Hmax)
    (hf : η ≤ q) (hυ : Cl * (Hmax + m₂ + τ) ≤ q)
    (hflow : 2 * (|cg| * ((2 + 2 * Cl) * s)) + τ ≤ q)
    {x : Site C.size} (hx : x ∈ (𝔗).Y) :
    ∃ f υ g : GLN,
      h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J h x =
        f * h₀ (bc (𝔗).D'.toDomSeq x) * υ * g⁻¹ ∧
      ‖(f : Mat) - 1‖ ≤ q ∧ ‖(υ : Mat) - 1‖ ≤ q ∧ ‖(g : Mat) - 1‖ ≤ q := by
  obtain ⟨hlink, hfl⟩ := hm.eval ht hs hJ
  let y := bc (𝔗).D'.toDomSeq x
  refine ⟨(h * (fun z ↦ (h₀ z : GLN))⁻¹) y, (M.eval τ s J).factor y, (M.eval τ s J).gauge x,
    ?_, (he x hx).trans hf, ?_, ?_⟩
  · simp only [y, Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
    rfl
  · by_cases hb : y ∈ siteNbhd (D₁)ᶜ ((6 * C.L ^ mc + 1) * C.L ^ n)
    · refine (hlink.norm_factor_sub_one_le x hx (Hmax + m₂ + τ) ?_).trans hυ
      intro z hz hbc
      obtain ⟨hz₀, hz₁, hz₂, hz₃⟩ := boundary_block hY hM hx hb hbc
      have eq (c : Form1 N C.size) := unitNorm_congr
        (c := c) (a := (𝔗).D.spacingAt z)
        (eqOnBondsIn_toConfig_extend_restrict (𝔗).X Z.base 1) hz hz₃
      simp only [eq]
      exact add_le_add (add_le_add (hH z hz hz₀ hz₁) (h₂ z hz hz₂)) (hB z hz)
    · have hΩ : (𝔗).D'.Ω (n + 1) = ∅ :=
        subset_empty.1 (((𝔗).Ω_subset _).trans_eq (ℓ.Ω_of_lt _ n.lt_succ_self))
      have hfar (w) (hw : w ∉ D₁) : (6 * C.L ^ mc + 1) * C.L ^ n < dinf y w :=
        lt_of_not_ge fun h ↦ hb (mem_siteNbhd.2 ⟨w, mem_compl.2 hw, h⟩)
      have hu := hlink.factor_eq_one x hx fun _ _ _ hb' ↦
        LocalisedSetting.centre_ne_of_mem_boundaryBonds hΩ hfar hb'
      change ‖((M.eval τ s J).factor (bc (𝔗).D'.toDomSeq x) : Mat) - 1‖ ≤ q
      simpa only [hu, Units.val_one, sub_self, norm_zero] using hq
  · exact (hfl.norm_gauge_sub_one_le_add (by positivity) hτ
      (fun _ hz ↦ hlink.source_le_of_isLinkArgument hJ hδ hl hz) hg hx).trans hflow

end Label.AreSmallOld

/-- The maximum of the errors of the three factors in
`eq:third-base-centre-bound`, with `C₃₁ = 68 K` as in `thirdError_centres`. -/
def ChainLevel.thirdGaugeBound (D : ChainLevel) (K Cl cg ς m₂ r H s : ℝ) : ℝ :=
  max (68 * K * (ς + m₂ + r) + D.q)
    (max (Cl * (H + m₂ + D.τ)) (2 * (|cg| * ((2 + 2 * Cl) * s)) + D.τ))

/-- The constant multiplying the operation source. Here `B` bounds
`M ς + sup 𝔪₂ + r_h` in units of the source, and `b` bounds the outer field
in units of the radius `ρ₀`. -/
def thirdGaugeConst (K Cl cg B b : ℝ) : ℝ :=
  max (68 * K * B + 1)
    (max (Cl * (b + B + 1)) (2 * (|cg| * ((2 + 2 * Cl) * ((1 + 3 * (68 * K)) *
      (B + b + 1)))) + 1))

theorem one_le_thirdGaugeConst {K B : ℝ} (hk : 0 ≤ K) (hB : 0 ≤ B) (Cl cg b : ℝ) :
    1 ≤ thirdGaugeConst K Cl cg B b :=
  le_max_of_le_left (le_add_of_nonneg_left (by positivity))

/-- **The gauge bound required by `exists_eventually_thirdBaseSmall`.**
Use the actual argument size `s`, bounded using the left side of
`eq:third-smallness` before replacing it by a fixed threshold. -/
theorem ChainLevel.IsRegular.thirdGaugeBound_le_source {D : ChainLevel}
    {L M K Cl cg ς m₂ r H s B b : ℝ} (h : D.IsRegular L) (hM : 1 ≤ M)
    (hk : 0 ≤ K) (hl : 0 ≤ Cl) (hb : 0 ≤ b) (hς : 0 ≤ ς) (hr : 0 ≤ r)
    (hB : M * ς + m₂ + r ≤ B * D.source M) (hH : H ≤ b * D.ρ₀)
    (hs : s ≤ (1 + 3 * (68 * K)) * (M * ς + m₂ + H + r + D.q)) :
    D.thirdGaugeBound K Cl cg ς m₂ r H s ≤ thirdGaugeConst K Cl cg B b * D.source M := by
  have hτ : D.τ ≤ D.source M := by
    have := h.t_nonneg
    have := h.τ_nonneg
    have := h.ρ₀_pos
    have := h.ρ₁_nonneg
    have := h.ω_nonneg
    have := h.δ_nonneg
    have := h.q_nonneg
    have ht := le_mul_of_one_le_left h.τ_nonneg (one_le_pow₀ (n := 2) hM)
    unfold source
    linarith [show 0 ≤ M ^ 2 * D.t by positivity,
      show 0 ≤ M ^ 8 * (D.ρ₀ + D.ρ₁) by positivity]
  have hq : D.q ≤ D.source M := by linarith [h.errors_le_source hM, h.δ_nonneg, h.ω_nonneg]
  have h₁ : ς + m₂ + r ≤ B * D.source M := by linarith [le_mul_of_one_le_left hς hM]
  have h₂ := hH.trans (mul_le_mul_of_nonneg_left (h.ρ₀_le_source hM) hb)
  have h₃ : H + m₂ + D.τ ≤ (b + B + 1) * D.source M := by linarith
  have h₄ : s ≤ (1 + 3 * (68 * K)) * ((B + b + 1) * D.source M) :=
    hs.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h₅ := h.source_nonneg hM
  rw [thirdGaugeBound, thirdGaugeConst, max_mul_of_nonneg _ _ h₅, max_mul_of_nonneg _ _ h₅]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 68 * K by positivity), hq]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ hl
  · have := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2 * (|cg| * (2 + 2 * Cl)) by positivity)
    linarith only [this, hτ]

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {ν : FlowNumbers}
  {Cl Cfl cg ϑcol ϑf ϑ : ℝ} {Cβ : ℝ → ℝ} {M : LinkMaps N C.toScales G}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "𝔗" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "U₁" => restrict (LocalisedSetting.X 𝔗) (ChainCentre.base Z)
local notation "mc" =>
  CubeTestParams.eMc (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))

/-- **The gauge clause of `IsThirdPairFamily` and its constant.** Take
`D = T.level K Q a S ĝ f j` in `exists_eventually_thirdBaseSmall`.
The two numerical estimates on the operation and the boundary field are
kept separate from the error of the transformation at the centres. -/
theorem exists_thirdGaugeBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A Aℝ : Set E} {J : E → LinkArgument N C.toScales}
    {h : E → Site C.size → GLN} {h₀ : Site C.size → G.carrier}
    {D : ChainLevel} {K ς m₂ r s B b β : ℝ} {ρ₀ : ℕ → ℝ}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₁) (hM : 3 ≤ C.L ^ mc)
    (hm : (𝔗).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hJ : (𝔗).IsChainLinkFamily n D₁ 𝔫.cubeTest.hG ν U₁ M.centre D.τ D.τ s A Aℝ J)
    (ht : D.τ ≤ ϑ) (hs : s ≤ ϑ) (hs₀ : 0 ≤ s) (hδ : 0 ≤ ν.rate)
    (hτ : D.τ ≤ 1) (hD : D.IsRegular C.L) (hk : 0 ≤ K) (hl : 0 ≤ Cl) (hb : 0 ≤ b)
    (hς : 0 ≤ ς) (hr : 0 ≤ r)
    (hB : C.M * ς + m₂ + r ≤ B * D.source C.M)
    (hρ : ∀ i ≤ n, (1 / 2) ^ (n - i) * ρ₀ i ≤ D.ρ₀)
    (hsize : s ≤ (1 + 3 * (68 * K)) * (C.M * ς + m₂ + b * D.ρ₀ + r + D.q))
    (he : ∀ p ∈ A, ∀ z ∈ (𝔗).Y, ‖((h p * (fun y ↦ (h₀ y : GLN))⁻¹)
      (bc (𝔗).D'.toDomSeq z) : Mat) - 1‖ ≤ 68 * K * (ς + m₂ + r) + D.q)
    (hbase : ∀ p ∈ A, ∀ z ∈ (𝔗).X,
      unitNorm Z.base.toConfig (J p).form (ℓ.toDomainSeq.spacingAt z) z ≤ D.τ)
    (h₂ : ∀ p ∈ A, ∀ z ∈ (𝔗).X, z ∉ hole →
      unitNorm Z.base.toConfig (J p).fluctuation (ℓ.toDomainSeq.spacingAt z) z ≤ m₂)
    (houter : ∀ p ∈ A, (𝔗).IsBoundarySmall β Z.base.toConfig (J p).outer D₁
      (7 * C.L ^ mc * C.L ^ n) n b ρ₀) :
    ∃ q ≥ 0, q ≤ thirdGaugeConst K Cl cg B b * D.source C.M ∧
      ∀ p ∈ A, ∀ x ∈ D₁, x ∉ siteNbhd hole (5 * C.L ^ mc * C.L ^ P.oldOrder n) →
        ∃ f υ g : GLN, h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge (J p) (h p) x =
            f * h₀ (bc (𝔗).D'.toDomSeq x) * υ * g⁻¹ ∧
          ‖(f : Mat) - 1‖ ≤ q ∧ ‖(υ : Mat) - 1‖ ≤ q ∧ ‖(g : Mat) - 1‖ ≤ q := by
  have hM₁ : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hq : 0 ≤ D.thirdGaugeBound K Cl cg ς m₂ r (b * D.ρ₀) s := by
    have := hD.τ_nonneg
    exact le_max_of_le_right (le_max_of_le_right (by positivity))
  refine ⟨_, hq, hD.thirdGaugeBound_le_source hM₁ hk hl hb hς hr hB le_rfl hsize,
    fun p hp x hx hx' ↦ ?_⟩
  have hx₁ : x ∈ (𝔗).Y :=
    mem_sdiff.2 ⟨hx, fun h ↦ hx' (mem_siteNbhd.2 ⟨x, h, by simp [dinf_self]⟩)⟩
  have hH (z) (_ : z ∈ (𝔗).X) (hz : z ∈ siteNbhd D₁ (7 * C.L ^ mc * C.L ^ n))
      (hz' : z ∈ siteNbhd (D₁)ᶜ (7 * C.L ^ mc * C.L ^ n)) :
      unitNorm Z.base.toConfig (J p).outer (ℓ.toDomainSeq.spacingAt z) z ≤ b * D.ρ₀ := by
    refine le_trans (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg)
      ((houter p hp z hz hz').trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hρ _ (ℓ.sc_toDomainSeq_le z)) hb
  exact thirdGauge_factors hY hM hm (hJ.isLinkArgument p hp) ht hs hs₀ hδ hl hτ hq
    (he p hp) (hJ.norm_gauge_sub_one_le p hp) (hbase p hp) (h₂ p hp) hH
    (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)) hx₁

end Label.AreSmallOld

end CoreLean.WilsonLoop

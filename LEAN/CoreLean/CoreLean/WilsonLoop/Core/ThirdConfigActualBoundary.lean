module

public import CoreLean.WilsonLoop.Core.ThirdConfigActualCentre
public import CoreLean.WilsonLoop.Core.ThirdPairBaseCentres
public import CoreLean.WilsonLoop.Core.AxialTransformUnique

/-!
# The charts of the third boundary move

## Main statements

* `DomainSeq.MoveChartAt.congr` transfers the chart from a continuation
  of the preceding field to the actual field on one determining block.
* `third_boundary_chart` applies this at every site of either cell of
  a boundary bond of the third refinement.
* `IsSecondOutput.third_boundary_inputs` proves both adjoint bounds,
  the chart and membership of the logarithm in the surface term.

## References

Core `prop:third-configuration`, `lem:gauged-covariance`, `eq:third-smallness`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  MultiscaleAverages RelativeAverage PairConcrete LatticePaths BlockPaths AverageHolo
  AxialReference

variable {N : ℕ}

private theorem chart_congr {S : SeqDom} {p : BPt S}
    {U U' W W' : Config N (SequenceAverages.N0 S)}
    (hU : AgreesOnDeterminingBlock S p 0 U U') (hW : AgreesOnDeterminingBlock S p 0 W W')
    (H : AdmissibleTransformationAnalyticChart S .mean U W p) :
    AdmissibleTransformationAnalyticChart S .mean U' W' p := by
  have hs (j) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro j hj
  have hu := averaged_congr_on_determining_block S p hs hU j hj.le
  have hw := averaged_congr_on_determining_block S p hs hW j hj.le
  have hf := (admissibleFactorData_congr_on_determining_block S .mean p hs hU hW j hj.le).1
  have avg {V V' : Config N (nn (hS S) S.mT S.k j)} (he : AgreesOnDeterminingBlock S p j V V')
      (h : BlockAveragingChart S p j V) : BlockAveragingChart S p j V' := by
    intro μ y hy hy'
    have key (x) (hx : Bm (up (hS S) S.mT S.k j y) (hS S) x ∨
        Bp (up (hS S) S.mT S.k j y) (hS S) μ x) : levelPoint S j x ∈ S.Δy p.val := by
      rcases hx with hx | hx
      · exact bm_mem_determining_block S p hj y hy x hx
      exact bm_mem_determining_block S p hj _ hy' x
        (bp_is_next_bm S (hj.trans_le p.property.1) (hs j hj) y μ x hx)
    exact (loopsGood_local (hs j hj) fun ν x hx hx' ↦ he ν x (key x hx) (key _ hx')).1
      (h μ y hy hy')
  have tr {V V' : Config N (nn (hS S) S.mT S.k j)} (he : AgreesOnDeterminingBlock S p j V V')
      (h : BlockTransportChart S .mean p j V) : BlockTransportChart S .mean p j V' := by
    intro y hy
    exact (goodAt_local (hs j hj) fun ν x hx hx' ↦ he ν x
      (bm_mem_determining_block S p hj y hy x hx)
      (bm_mem_determining_block S p hj y hy _ hx')).1 (h y hy)
  obtain ⟨a, b, c, d, e, f, h⟩ := H j hj
  refine ⟨avg hu a, avg hw b, avg hf c, tr hu d, tr hw e, tr hf f, ?_⟩
  intro y hy x
  have he := blockTransport_congr_on_block .mean (hs j hj)
    (fun μ z hz hz' ↦ hf μ z (bm_mem_determining_block S p hj y hy z hz)
      (bm_mem_determining_block S p hj y hy _ hz')) x
  rw [← he, ← averaged_transport_congr_on_determining_block S .mean p hs hU hj y hy x]
  exact h y hy x

/-- The chart for a gauged move reads the field only on the bonds
of the determining block containing the site. -/
theorem MoveChartAt.congr [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {W W' : Config N S.size} {H : Form1 N S.size} {x : Site S.size}
    (h : D.MoveChartAt H W x) (hw : EqOnBondsIn (D.blockSites (D.blockPoint x)) W W') :
    D.MoveChartAt H W' x := by
  apply chart_congr (agreesOnDeterminingBlock_cast hw) _ h
  apply agreesOnDeterminingBlock_cast
  intro b hb
  rw [moveC, moveC, hw b hb]

end CoreLean.WilsonLoop.DomainSeq

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {Wp : Finset (Site C.size)}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "lab" => Label.toDomainSeq ℓ
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)
local notation "disc" => DomainSeq.exists_moveChartAt G (Scales.L (CubeSystem.toScales C))

omit [NeZero N] [CompactSpace G.carrier] in
/-- Boundary bonds of the third refinement see whole determining blocks
in the boundary layer, disjoint from the hole. -/
theorem third_boundary_block (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    (lab).blockSites ((lab).blockPoint x) ⊆ (𝔖₁).boundarySites n D₁ ∩ (𝔖₁).Y := by
  obtain ⟨hl, hnot⟩ := mem_sdiff.1 (mem_inter.1 hb).1
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (outerSetting_Ω_succ _) hl
  have H := isHoleRefinement_thirdSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
    h1 hn hY.isConn hY.subset_of_nonempty_inter
  have hc' : 1 ≤ mc := 𝔫.one_le_eMc
  have hm : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (by omega) _)
  have hfar := (third_boundary_cells hY hc hb hy (C.centre_mem_bondCells_left hi b)).1
  obtain ⟨y, hyb, -, hyY⟩ := (H.exists_end_or_mem_bondsWithin (by omega)
    𝔫.toBoundaryParams.M₁_le ℓ.ord_le hl hnot).resolve_right fun ⟨_, hn⟩ ↦
      hfar (siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (by omega))
        (Scales.mem_bondsWithin.1 hn).1)
  let p := (lab).blockPoint x
  have hxp : x ∈ (lab).blockSites p := DomainSeq.mem_blockSites_blockPoint x
  have hpn : p.val.1 ≤ n := (DomainSeq.sc_eq_of_mem_blockSites hxp).symm.trans_le
    (DomainSeq.sc_le_of_notMem (fun h ↦ notMem_empty x ((ℓ.Ω_of_lt _ n.lt_succ_self).subset h)))
  intro z hz
  have hxD : x ∈ D₁ := (mem_sdiff.1 (third_cells hc hl hy hx)).1
  have hgrid : (C.cells p.val.1 p.2.1).IsUnion D₁ :=
    (isUnion_unionSites Y₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hzx := (CubeGrid.mem_sites.1 hz).trans (CubeGrid.mem_sites.1 hxp).symm
  have hzD : z ∈ D₁ := hgrid x hxD (CubeGrid.mem_sites.2 hzx)
  have hd : dinf z x ≤ C.L ^ n :=
    ((C.cells _ p.2.1).dinf_le_side_sub_one hzx).trans
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right C.L_pos hpn))
  have hS : z ∈ (𝔖₁).boundarySites n D₁ := by
    refine mem_inter.2 ⟨mem_inter.2 ⟨(C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hzD,
      subset_siteNbhd _ 1 hzD⟩, ?_⟩
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hyY
    have h₁ := C.dinf_centre_le_of_mem_bondCells hx hyb
    have h₂ := Nat.pow_le_pow_right C.L_pos hin
    have h₃ := Nat.mul_le_mul_right (C.L ^ n) hm
    refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle z x w).trans
      ((add_le_add hd (dinf_triangle x ((C.cells i hi).centre y) w)).trans ?_)⟩
    rw [mul_assoc] at hyw ⊢
    omega
  refine mem_inter.2 ⟨hS, mem_sdiff.2 ⟨hzD, fun hw ↦ ?_⟩⟩
  have hr : z ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳 := by
    by_contra h
    have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion z hw z (mem_compl.2 h)
    rw [dinf_self] at h₁
    have := Nat.mul_pos (pow_pos C.L_pos C.eM) (pow_pos C.L_pos n)
    change 3 * (C.L ^ C.eM * C.L ^ n) ≤ 0 at h₁
    omega
  exact h𝒳.notMem_boundarySites_of_dinf_le (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
    hY.subset_of_nonempty_inter (h𝒳.chainReducedRegion_subset_treatedBoxRegion hr)
    hzD (by rw [dinf_self]; omega) hS
variable {ν : FlowNumbers} {Z₂ : MinimiserCentre G C.toScales}
  {t τ s Cfl cg δ M : ℝ} {Cβ : ℝ → ℝ}
  {J : FlowArgument N C.toScales} {y₂ H : Form1 N C.size}
  {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "pre" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config (FlowArgument.toFlowBase J))
local notation "cost" => (1 + Cfl * s) * τ + Cfl * s

/-- The two boundary cells admit the gauged move on the actual second
field. Only the boundary norm of the transformed form is used. -/
theorem third_boundary_chart (hY : ℓ.IsConfigDomain 𝒳 Y₁)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hsub : Y₁ ⊆ Y₂)
    (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (hf : (𝔖₂).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ U₂ Z₂ t τ J y₂ g₂)
    (hs : ∀ x ∈ (𝔖₂).Y, (𝔖₂).weightedUnitNorm ν.rate V₂ J.move x +
      (𝔖₂).dataNorm ν.rate J.exponent x ≤ s)
    (hH : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) δ V₁ H x ≤ M)
    (ht : t ≤ (disc).choose) (ha : cost ≤ (disc).choose) (hm : M ≤ (disc).choose)
    (hb : b ∈ (𝔖₁).boundaryBonds n D₁ i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    (lab).MoveChartAt H pre x := by
  obtain ⟨A, he, hA⟩ := third_prelink_move hsub hf hs
  let p := (lab).blockPoint x
  have hxp : x ∈ (lab).blockSites p := DomainSeq.mem_blockSites_blockPoint x
  have hall := third_boundary_block hY h1 hn hc hb hy hx
  have hY' : (lab).blockSites p ⊆ (𝔖₁).Y := hall.trans inter_subset_right
  have hX := hY'.trans (𝔖₁).Y_subset_X
  have hsc := DomainSeq.sc_eq_of_mem_blockSites hxp
  have hh := (disc).choose_spec.2 (S := C.toScales) rfl lab ((U₁).extend 1) A H
    _ p.2.1 _ x hxp hsc ?_ ?_ ?_
  · apply hh.congr
    rw [show moveC V₁ ((C.spacing 0 : ℂ) • A) = expMul (C.spacing 0 : ℂ) A V₁ by
      funext μ z
      simp only [moveC, expMul, Pi.smul_apply, smul_smul]]
    have hbase := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1
    exact ((hbase.expMul (C.spacing 0 : ℂ) A).mono hX).trans (he.mono hY').symm
  · intro q hq
    refine (hU.mem_regularFields.1 _ p.2.1 q (plaquettesIn_mono (fun z hz ↦ ?_) hq)).trans
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
    exact mem_inter.2 ⟨hX hz, (lab).mem_toDomSeq_Ω.1
      ((DomainSeq.sc_eq_of_mem_blockSites hz) ▸ (lab).toDomSeq.mem_sc z)⟩
  · intro c hc
    obtain ⟨hc', hnorm⟩ := hA c (bondsIn_mono hY' hc)
    rw [DomainSeq.spacingAt, DomainSeq.sc_eq_of_mem_blockSites (mem_bondsIn.1 hc).1] at hnorm
    exact ⟨hc', hnorm.trans ha⟩
  intro c hc
  obtain ⟨hz, hz'⟩ := mem_inter.1 (hall (mem_bondsIn.1 hc).1)
  have h := (LocalisedSetting.unitNormOn_le_iff (disc).choose_spec.1.le).1
    ((hH c.2 hz').trans hm) c.2 hz
  rw [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h
  have hn := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le c.1).trans h
  change (lab).spacingAt c.2 * _ ≤ _ at hn
  rwa [DomainSeq.spacingAt, DomainSeq.sc_eq_of_mem_blockSites (mem_bondsIn.1 hc).1] at hn
variable (h𝒳 hL 𝔫 Y₁) in
omit [NeZero N] [CompactSpace G.carrier] in
/-- The boundary and hole cut-offs on the third setting. -/
theorem third_cutoffs :
    (∃ χ₁, (𝔖₁).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₁ χ₁) ∧
      ∃ θ, IsHoleCutoff C.toScales mc hₛ hole θ :=
  ⟨(𝔖₁).exists_isBoundaryCutoff (by omega) 𝔫.toBoundaryParams.M₁_le 𝔫.one_le_eMc ℓ.ord_le D₁,
    exists_isHoleCutoff _ _ _ 𝔫.one_le_eMc⟩

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [CompactSpace G.carrier] in
private theorem adjoint_bound {w u g g₀ : GLN} (hu : u ∈ G.carrier)
    (hw : ‖(w : Mat) - 1‖ ≤ 1 / 128) (hg₀ : ‖(g₀ : Mat) - 1‖ ≤ 1 / 128)
    (hg : ‖((g * g₀⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 128) (X : Mat) :
    ‖Ad (w * u * g⁻¹) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (w * u * g⁻¹)⁻¹ X‖ ≤ 2 * ‖X‖ := by
  have h₁ : ‖((1 : GLN) : Mat) - 1‖ ≤ 0 := by simp
  have hc : ‖(g : Mat) - 1‖ ≤ 1 / 32 := by
    have h := norm_mul_mul_sub_one_le hg hg₀ h₁
    rw [← Units.val_mul, inv_mul_cancel_right, Units.val_one, mul_one] at h
    exact h.trans (by norm_num)
  have h := norm_frame_mul_inv_sub_one_le hu hw h₁ hc (by norm_num)
  rw [mul_one] at h
  have H := norm_Ad_mul_le_two (h.trans (by norm_num : (2 : ℝ) * _ ≤ 1 / 4)) hu X
  rwa [inv_mul_cancel_right] at H

variable {Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Cl e C₂₈ ϑcol ϑf ϑ ς m₂ Hmax r' qE ϑ₅ : ℝ}
  {Zr : MinimiserCentre G C.toScales} {B : FlowBase N C.toScales}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 : Form1 N C.size}
  {u₀ v k₃ h υ g₀ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂

/-- Both adjoints at every site of the punctured third domain.
The centre of a block of the second refinement containing such a site
is still in the first domain, so the boundary factor there is one. -/
theorem IsSecondOutput.third_norm_Ad (out : output₂)
    (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hg : 0 ≤ cg) (hm₂ : 0 ≤ m₂)
    (hm : ∀ z ∈ (𝔖₁).Y, 𝔪₂ z ≤ m₂)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - (1 : Mat)‖ ≤ ς)
    (hs : ς ≤ 1 / 128) (hs' : C₂₈ * ς ≤ 1 / 128) (hs'' : cg * m₂ ≤ 1 / 128)
    (x : Site C.size) (hx : x ∈ (𝔖₁).Y) (T : Mat) :
    ‖Ad (k₂ x) T‖ ≤ 2 * ‖T‖ ∧ ‖Ad (k₂ x)⁻¹ T‖ ≤ 2 * ‖T‖ := by
  have hΩ : (𝔖₂).D'.Ω (n + 1) = ∅ := outerSetting_Ω_succ _
  have hn (y) : (𝔖₂).D'.toDomSeq.sc y ≤ n :=
    DomainSeq.sc_le_of_notMem fun hh ↦ notMem_empty y (hΩ.subset hh)
  have hmem (y) := DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le (isUnion_cells_unionSites ℓ Y₁) (hn y)
  have hbc := (hmem x).2 (mem_sdiff.1 hx).1
  have hd : D₁ ⊆ D₂ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₁₂
  have hy : x ∈ (𝔖₂).Y := sdiff_subset_sdiff hd Subset.rfl hx
  have hf (z) (hz : z ∉ D₂) : (6 * C.L ^ mc + 1) * C.L ^ n <
      dinf (bc (𝔖₂).D'.toDomSeq x) z := by
    apply 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL (hn := ℓ.ord_le)
    by_contra! hlt
    exact hz (h₁₂ ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨_, hbc, by rw [mul_one, dinf_comm]; exact hlt.le⟩)))
  have hυ := out.chainLink.factor_eq_one _ hy fun _ _ _ hb ↦
    LocalisedSetting.centre_ne_of_mem_boundaryBonds hΩ hf hb
  have hflow := out.collarFlow.norm_gauge_sub_one_le x hy m₂ fun z hz hzx ↦
    (out.sources_le_secondBound h₂₃ hδ hC hCl he hz).trans
      (hm z (mem_sdiff.2 ⟨(hmem z).1 (hzx.symm ▸ hbc), (mem_sdiff.1 hz).2⟩))
  obtain ⟨w, -, hw, hwe⟩ := out.source.transform _ (hd hbc)
  rw [hk, hυ, mul_one, hwe]
  exact adjoint_bound (out.source.reference_mem _) (hw.trans hs') ((hg₀ x hx).trans hs)
    (hflow.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hg
      ((div_le_one ((𝔖₂).D.spacingAt_pos _)).2 ((𝔖₂).spacingAt_le _))) hm₂).trans hs'')) T
variable {β ε σ : ℝ} {D : ThirdPairData N C.toScales} {cr : Config N C.size}
  {H₁ H₂ : Form1 N C.size} {d : Fin 4 × Site C.size}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "S₂" x:arg => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E x

omit [NeZero N] [CompactSpace G.carrier] in
private theorem surface_product {A B : Form1 N C.size} (hG : G.LieInput)
    (ha : A d.1 d.2 ∈ G.lieC) (hb : B d.1 d.2 ∈ G.lieC)
    (hA : C.spacing 0 * ‖A d.1 d.2‖ ≤ 1 / 256)
    (hB : C.spacing 0 * ‖B d.1 d.2‖ ≤ 1 / 256) :
    movedForm (C.spacing 0) A B d.1 d.2 ∈ G.lieC ∧
    C.spacing 0 * ‖movedForm (C.spacing 0) A B d.1 d.2‖ ≤ 1 / 64 := by
  have smul (c : ℂ) {Z : Mat} (h : Z ∈ G.lieC) : c • Z ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c h
  have hn (Z : Mat) : ‖(C.spacing 0 : ℂ) • Z‖ = C.spacing 0 * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]
  refine ⟨?_, (mul_norm_movedForm_le (S := C.toScales) le_rfl hA hB le_rfl le_rfl).trans
    (by norm_num)⟩
  rw [movedForm_apply]
  exact smul _ (psi_mem_lieC hG (smul _ ha) (smul _ hb)
    (by rw [hn]; linarith) (by rw [hn]; linarith))

/-- The second excess is small in the lattice unit. On bonds outside
the punctured domain the two factors cancel, without a size condition. -/
theorem IsSecondOutput.third_excess (out : output₂)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hs : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ)
    (hσ : σ ≤ 1 / 1024) (hσ' : Cfl * σ ≤ 1 / 1024)
    (hd : d ∈ bondsIn (𝔖₂).X) :
    (d₂) d.1 d.2 ∈ G.lieC ∧ C.spacing 0 * ‖(d₂) d.1 d.2‖ ≤ 1 / 256 := by
  have hG := 𝔫.cubeTest.hG
  by_cases hy : d ∈ bondsIn (𝔖₂).Y
  swap
  · have he : y₂ d.1 d.2 = 𝒜 d.1 d.2 :=
      out.collarFlow.form_eq d hd (fun h ↦ (hy h).elim)
    simp only [movedForm_apply, he, Pi.neg_apply, smul_neg, psi_neg_self, smul_zero,
      norm_zero, mul_zero]
    exact ⟨(G.lieCSubmodule hG).zero_mem, by norm_num⟩
  have hx := (mem_bondsIn.1 hy).1
  have ha := (LocalisedSetting.unitNorm_add_unitHolder_le_linkSource hx).trans (hs d.2 hx)
  have hb := (out.collarFlow.unitNorm_le_linkSource (β := β) hδ hC hx).trans
    (mul_le_mul_of_nonneg_left (hs d.2 hx) hC)
  have key {A : Form1 N C.size}
      (h : unitNorm V₂ A ((𝔖₂).D.spacingAt d.2) d.2 ≤ 1 / 1024) :
      C.spacing 0 * ‖A d.1 d.2‖ ≤ 1 / 1024 :=
    (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm ((𝔖₂).D.spacingAt_pos _).le d.1).trans h)
  have h₁ := key (A := y₂) (hb.trans hσ')
  have h₂ : C.spacing 0 * ‖(-𝒜) d.1 d.2‖ ≤ 1 / 1024 := by
    rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact key ((le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (ha.trans hσ))
  have hm : (-𝒜) d.1 d.2 ∈ G.lieC :=
    (G.lieCSubmodule hG).neg_mem (out.chainLink.isFlowArgument.isFlowSource.move_mem d hd)
  exact ⟨(surface_product hG (out.collarFlow.form_mem d hd) hm
    (h₁.trans (by norm_num)) (h₂.trans (by norm_num))).1,
    (mul_norm_movedForm_le (S := C.toScales) le_rfl h₁ h₂ (by norm_num)
      (by norm_num)).trans (by norm_num)⟩
/-- Membership of the logarithm in the cut-off field, including on
bonds touching the hole. This is the surface input to the third link. -/
theorem IsSecondOutput.third_surface_mem (out : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hsub : Y₁ ⊆ Y₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hβ : β ≤ 1) (he : ε ≤ 1 / 131072)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hs : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ)
    (hσ : σ ≤ 1 / 1024) (hσ' : Cfl * σ ≤ 1 / 1024)
    (hς : C₂₈ * ς ≤ 1 / 256) (hd : d ∈ bondsIn K₂) :
    movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) d.1 d.2 ∈ G.lieC := by
  have hG := 𝔫.cubeTest.hG
  have hx := (mem_bondsIn.1 hd).1
  have hh := hY.subset_of_nonempty_inter
  obtain ⟨X, hX, hXY, hbox⟩ := h𝒳.exists_forall_mem_treatedBox hh hx
  have hMc : 28 ≤ C.L ^ mc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨hu, hm, hwidth⟩ := thirdPair_numbers (C := C) n P (by omega)
    ((show 14 ≤ 28 by norm_num).trans hMc) 𝔫.toBoundaryParams.eMc_add_two_le
  have hdX : d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X) :=
    mem_bondsIn.2 ⟨hbox _ (by simp), hbox _ ((dinf_self_add_unit _ _).trans (by omega))⟩
  have hbox' := out.frame.isFirstConfigInBox X hX (hXY.trans hsub)
  have hv := hbox'.gauge_mem _ (mem_bondsIn.1 hdX).1
  obtain ⟨ha, hnorm⟩ := hbox'.form_le d hdX
  have hd₂ : d ∈ bondsIn (𝔖₂).X := bondsIn_mono (inter_subset_left.trans
    ((unionSites_mono hsub).trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))) hd
  obtain ⟨hD, hDn⟩ := out.third_excess hδ hC hs hσ hσ' hd₂
  have had : AdF1 v d₂ d.1 d.2 ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
      (GaugeGroup.carrier_le_lieCStabilizer hv) hD
  have had' : C.spacing 0 * ‖AdF1 v d₂ d.1 d.2‖ ≤ 1 / 256 := by
    rwa [AdF1, G.opNorm_Ad hv]
  have hscale : scaleForm (fun z ↦ (1 - θ z : ℂ)) a₂ d.1 d.2 ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ ha
  have hn : C.spacing 0 * ‖scaleForm (fun z ↦ (1 - θ z : ℂ)) a₂ d.1 d.2‖ ≤ 1 / 256 := by
    obtain ⟨h₀, h₁⟩ := out.frame.isHoleCutoff.mem_Icc d.2
    rw [scaleForm_apply, norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 h₁)]
    exact (mul_le_mul (C.spacing_monotone (Nat.zero_le n))
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) (by positivity)
      (C.spacing_pos n).le).trans (hnorm.trans hς)
  obtain ⟨hm, hm'⟩ := surface_product hG had hscale had' hn
  have hT := (hI.isUnitBoundAt_field h𝒳 hh a₂ θ v (by omega) hβ he hx).unitNorm_le
    d.2 (by simp [d1_self])
  have ht : C.spacing 0 * ‖(F₁).field d.1 d.2‖ ≤ 1 / 256 :=
    (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le hₛ)) (norm_nonneg _)).trans
      (((mul_norm_le_unitNorm (C.spacing_pos _).le d.1).trans hT).trans (by linarith))
  have ht' := (hI.field_mem_and_third_eq h𝒳 hh a₂ θ v hG (by linarith) hd).1
  have hneg : (-(F₁).secondField d₂) d.1 d.2 ∈ G.lieC := (G.lieCSubmodule hG).neg_mem hm
  rw [movedForm_apply]
  apply (G.lieCSubmodule hG).smul_mem
  apply psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ ht')
    ((G.lieCSubmodule hG).smul_mem _ hneg)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]
    exact ht.trans_lt (by norm_num)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le, Pi.neg_apply,
    Pi.neg_apply, norm_neg]
  exact hm'.trans_lt (by norm_num)
variable {ϑ₂ K : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The part of `eq:third-smallness` needed for the adjoints and the
surface. The threshold is chosen independently of the domain. -/
theorem third_boundary_sizes (hK : 1 ≤ K) (hg : cg ≤ K) (hc : C₂₈ ≤ K)
    (hς : 0 ≤ ς) (hm : 0 ≤ m₂) (hh : 0 ≤ Hmax) (hr : 0 ≤ r') (hq : 0 ≤ qE)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅) (hs : K * ϑ₅ ≤ 1 / 256) :
    ς ≤ 1 / 128 ∧ C₂₈ * ς ≤ 1 / 256 ∧ cg * m₂ ≤ 1 / 128 ∧ Hmax ≤ ϑ₅ := by
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hsum : ς + m₂ + Hmax + r' + qE ≤ ϑ₅ := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hM hς]
  have h₅ : 0 ≤ ϑ₅ := (by positivity : 0 ≤ ς + m₂ + Hmax + r' + qE).trans hsum
  have h₀ : 0 ≤ K := zero_le_one.trans hK
  have hk := (le_mul_of_one_le_left h₅ hK).trans hs
  exact ⟨by linarith, (mul_le_mul hc (by linarith : ς ≤ ϑ₅) hς h₀).trans hs,
    (mul_le_mul hg (by linarith : m₂ ≤ ϑ₅) hm h₀).trans (by linarith), by linarith⟩

/-- A simultaneous choice of the two smallness thresholds for the
boundary calculation, before the sequence, fields and pair are given. -/
theorem exists_third_boundary_sizes (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ)
    (Cfl K : ℝ) (hc : 0 ≤ Cfl) (hk : 1 ≤ K) :
    ∃ ϑ₂ > (0 : ℝ), ∃ ϑ₅ > (0 : ℝ),
      ϑ₂ ≤ 1 ∧ (1 + 2 * Cfl) * ϑ₂ ≤ min (DomainSeq.exists_moveChartAt G L).choose (1 / 1024) ∧
      K * ϑ₅ ≤ 1 / 256 ∧ ϑ₅ ≤ (DomainSeq.exists_moveChartAt G L).choose := by
  have hr := (DomainSeq.exists_moveChartAt G L).choose_spec.1
  have hK := zero_lt_one.trans_le hk
  exact ⟨min 1 (min (DomainSeq.exists_moveChartAt G L).choose (1 / 1024) / (1 + 2 * Cfl)),
    by positivity, min (1 / 256 / K) (DomainSeq.exists_moveChartAt G L).choose, by positivity,
    min_le_left _ _, (le_div_iff₀' (by positivity)).1 (min_le_right _ _),
    (le_div_iff₀' hK).1 (min_le_left _ _), min_le_right _ _⟩

/-- Boundary and surface inputs of `third_configuration_of_layer_data`
at the second output. The two source bounds are the ones in
`prop:third-configuration` (c) and `eq:third-smallness`, respectively. -/
theorem IsSecondOutput.third_boundary_inputs (out : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h1 : 1 ≤ hₛ) (hn : hₛ < n)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D)
    (hβ : β ≤ 1) (hε : ε ≤ 1 / 131072)
    (hδ : 0 ≤ ν.rate) (hC : 1 ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hg : 0 ≤ cg) (hK : 1 ≤ K) (hg' : cg ≤ K) (hc' : C₂₈ ≤ K)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hs : ∀ x ∈ (𝔖₂).Y, S₂ x ≤ σ) (hsource : t + τ + σ ≤ ϑ₂)
    (h₂ : ϑ₂ ≤ 1) (h₂' : (1 + 2 * Cfl) * ϑ₂ ≤ min (disc).choose (1 / 1024))
    (hς : 0 ≤ ς) (hm : 0 ≤ m₂) (hh : 0 ≤ Hmax) (hr : 0 ≤ r') (hq : 0 ≤ qE)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅) (h₅ : K * ϑ₅ ≤ 1 / 256)
    (h₅' : ϑ₅ ≤ (disc).choose)
    (hb : ∀ z ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z ≤ Hmax)
    (hm₂ : ∀ z ∈ (𝔖₁).plusSites, 𝔪₂ z ≤ m₂)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς) :
    (∀ z ∈ (𝔖₁).Y, ∀ T, ‖Ad (k₂ z) T‖ ≤ 2 * ‖T‖ ∧ ‖Ad (k₂ z)⁻¹ T‖ ≤ 2 * ‖T‖) ∧
    (∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      ∀ x ∈ C.bondCells hi b, (lab).MoveChartAt H (expMul (C.spacing 0 : ℂ) y₂ B.config) x) ∧
    ∀ d ∈ bondsIn K₂,
      movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) d.1 d.2 ∈ G.lieC := by
  obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := third_boundary_sizes hK hg' hc' hς hm hh hr hq hsmall h₅
  have hcf := zero_le_one.trans hC
  have hσ₂ : σ ≤ ϑ₂ := by linarith only [hsource, ht, hτ]
  have hb₁ := mul_le_mul_of_nonneg_left hσ₂ hcf
  have hb₂ := mul_nonneg hcf hσ
  have hb₃ := mul_le_of_le_one_right hb₂ (show τ ≤ 1 by linarith only [hsource, ht, hσ, h₂])
  have hcost : (1 + Cfl * σ) * τ + Cfl * σ ≤ (1 + 2 * Cfl) * ϑ₂ := by
    linarith only [hb₁, hb₃, hsource, ht, hσ]
  obtain ⟨hdisc, hnum⟩ := le_min_iff.1 h₂'
  have hlim : ϑ₂ ≤ (1 + 2 * Cfl) * ϑ₂ :=
    le_mul_of_one_le_left (hσ.trans hσ₂) (by linarith)
  refine ⟨out.third_norm_Ad h₁₂ h₂₃ hδ hC hCl he hg hm (fun z hz ↦ hm₂ z ?_) hk hg₀
    hs₁ (hs₂.trans (by norm_num)) hs₃, ?_, fun _ hd ↦ out.third_surface_mem hY hsub hI hβ hε
      hδ hcf hs (hσ₂.trans (hlim.trans hnum)) (by linarith only [hb₁, hnum, hσ, hσ₂, hb₂]) hs₂ hd⟩
  · exact mem_inter.2 ⟨(𝔖₁).Y_subset_X hz, subset_siteNbhd _ _ hz⟩
  intro i hi b hb' hy x hx
  exact third_boundary_chart hY h1 hn hc hsub hU out.collarFlow
    (fun z hz ↦ (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource hδ).trans (hs z hz))
    hb ((show t ≤ ϑ₂ by linarith only [hsource, hτ, hσ]).trans (hlim.trans hdisc))
    (hcost.trans hdisc) (hs₄.trans h₅') hb' hy hx
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

omit [NeZero N] [CompactSpace G.carrier] in
/-- The functions in `eq:third-smallness` are given only for the components
in the domain. Extend them by zero, preserving the difference bound and
both geometric conditions used by the comparison on a layer. -/
theorem third_stage_cutoffs {κ : ℝ} (hκ : 0 ≤ κ)
    (φ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ)
    (hr : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, φ X y ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, φ X y ≠ 0 →
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (ho : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → φ X y = 1)
    (hd : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y μ, ℓ.toDomainSeq.spacingAt y *
      |(C.spacing 0)⁻¹ * (φ X (y + unit _ μ) - φ X y)| ≤ κ) :
    ∃ χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ,
      (∀ X ⊆ Y₁, χ X = φ X) ∧
      (∀ X ∈ 𝒳, ∀ y, χ X y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
        ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z) ∧
      (∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
        dinf y z ≤ C.L ^ sc z) → χ X y = 1) ∧
      ∀ X ∈ 𝒳, ∀ y μ, ℓ.toDomainSeq.spacingAt y *
        |(C.spacing 0)⁻¹ * (χ X (y + unit _ μ) - χ X y)| ≤ κ := by
  refine ⟨fun X ↦ if X ⊆ Y₁ then φ X else 0, fun _ h ↦ ite_eq_left h, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro X hX y
    split
    · exact hr X hX ‹_› y
    simp
  · intro X hX y
    split
    · exact fun hy ↦ ⟨‹_›, hs X hX ‹_› y hy⟩
    simp
  · intro X hX h
    rw [ite_eq_left h]
    exact ho X hX h
  intro X hX y μ
  split
  · exact hd X hX ‹_› y μ
  simpa using hκ

end CoreLean.WilsonLoop.Label.AreSmallOld

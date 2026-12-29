module

public import CoreLean.WilsonLoop.Core.SecondPairSourceFrame
public import CoreLean.WilsonLoop.Core.StageFrameRegularForms
public import CoreLean.WilsonLoop.Core.ThirdConfigSurface

/-!
# The first two representatives at the hole in the stage induction

## Main statements

* `stageHoleFrame_second` starts the induction with the actual field of the second link.
* `exists_ready_last_holeFrame` continues the output gauge of stage `N`.
* `exists_ready_last_budget` gives both initial estimates with the affine charge.

## Implementation notes

The two representatives have the same real box gauge. On a touching bond the
second configuration in that gauge is trivial. For the last stage the three
moves give the field of the surface. In both cases the reference field still
has to be divided out. The extra neighbour of a deleted initial site matters
even for bonds entirely in the hole.

## References

Core `lem:stage-frame`, step `N` (c), `prop:second-configuration` (iv),
`prop:third-inside`, `prop:third-configuration` (iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks CubeGrid IsSmallOld LocalisedSetting SmallFieldBlocks StageFrameData Transports

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {m : ℕ} {x : Site C.size} {μ : Fin 4}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "box" => Label.treatedBox ℓ (ROperationParams.toOperationParams P) X
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The entire star tested in `StageHoleFrame` lies in the surface strip of
`prop:third-inside` for the component itself. -/
private theorem surface_star (hm : m ≤ P.depth + 1) (hx : x ∈ (Rₘ m).plusSites)
    (hw : x ∈ siteNbhd hole 1) {y : Site C.size} (hy : dinf x y ≤ 1) :
    y ∈ ℓ.thirdSurface P 𝒳 X ∧ y ∈ box ∧
      y ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) := by
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hw
  obtain ⟨z, hz, hd'⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hsub := siteNbhd_stageFrameDomain_subset (ℓ := ℓ) (X := X)
    (P := P.toOperationParams) hL hm
  have hmem (p) (hp : dinf x p ≤ 1) : p ∈ (C.pi n ℓ.ord_le).unionSites X :=
    hsub (mem_siteNbhd.2 ⟨z, (mem_sdiff.1 hz).1, (dinf_triangle p x z).trans
      (by rw [dinf_comm p]; omega)⟩)
  have hwy : dinf y w ≤ 2 := (dinf_triangle y x w).trans (by rw [dinf_comm y]; omega)
  have hσ := hL.trans (L_le_chainWidth C n P.toOperationParams)
  have hK : y ∈ ℓ.thirdSurface P 𝒳 X := mem_inter.2 ⟨hmem _ hy, mem_inter.2
    ⟨mem_siteNbhd.2 ⟨w, hw, by omega⟩, mem_siteNbhd.2 ⟨z, mem_compl.2 (mem_sdiff.1 hz).2,
      (dinf_triangle y x z).trans (by rw [dinf_comm y]; omega)⟩⟩⟩
  have hwX := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide : 2 ≤ 10)
    (hmem _ hd)).1 hw
  have hnear := (h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl
    (h𝒳 X hX).oldOrder_lt (by decide) hwX
  have hy₃ := (h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ 4) (mem_inter.1 hK).2)
  obtain ⟨Z, hZ, hyZ⟩ := mem_treatedBoxRegion.1
    (h𝒳.chainReducedRegion_subset_treatedBoxRegion
      (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainCollar.1 hy₃).1))
  have hZX : Z = X := by
    by_contra h
    exact disjoint_left.1 ((h𝒳 Z hZ).disjoint_unionSites (h𝒳 X hX) h)
      ((h𝒳 Z hZ).treatedBox_subset_unionSites hyZ) (hmem _ hy)
  exact ⟨hK, hZX ▸ hyZ, mem_siteNbhd.2 ⟨w, hnear, by have := pow_pos C.L_pos n; omega⟩⟩

private theorem touching_ends (hw : x ∈ hole ∨ x + unit _ μ ∈ hole) :
    x ∈ siteNbhd hole 1 ∧ x + unit _ μ ∈ siteNbhd hole 1 := by
  rcases hw with h | h
  · exact ⟨subset_siteNbhd _ _ h, mem_siteNbhd.2 ⟨_, h, dinf_add_unit x μ⟩⟩
  exact ⟨mem_siteNbhd.2 ⟨_, h, dinf_self_add_unit x μ⟩, subset_siteNbhd _ _ h⟩

variable {U : GField G C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N C.size} {β' tΛ : ℝ}

/-- Undo the real box gauge after dividing out its logarithm
(`prop:second-configuration` (b)). -/
private theorem box_inverse (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hb : (μ, x) ∈ bondsIn box) :
    (1 : Config N C.size).gauge v⁻¹ μ x =
      expMul (C.spacing 0 : ℂ) (AdF1 v⁻¹ (-A)) U.toConfig μ x := by
  have he : expMul (C.spacing 0 : ℂ) A 1 μ x = U.toConfig.gauge v μ x := by
    rw [expMul, Pi.one_apply, Pi.one_apply, mul_one]
    exact (hF.gauge_eq _ hb).symm
  have hi := congrFun (congrFun (expMul_neg_expMul (C.spacing 0 : ℂ) A 1) μ) x
  rw [expMul, he] at hi
  conv_rhs => rw [← Config.gauge_gauge_inv U.toConfig v, DirectAction.expMul_gauge']
  simp only [Config.gauge, expMul] at hi ⊢
  rw [hi]

variable (h𝒳 hX hL 𝔫) in
private theorem unit_le_surface (hK : x ∈ ℓ.thirdSurface P 𝒳 X)
    (m : ℕ) : (Rₘ m).D.spacingAt x ≤ C.spacing ord := by
  have hh := mem_chainCollar.1 (h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ 4)
    (mem_inter.1 hK).2)
  rw [← h𝒳.sc_chainOldSeq_eq hL hh.1 hh.2]
  exact DomainSeq.spacingAt_le_of_Ω_subset (D := h𝒳.chainOldSeq hL)
    (h𝒳.stageΩ_subset_chainOldΩ hX m) x

private theorem box_norm (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hb : (μ, x) ∈ bondsIn box) :
    C.spacing ord * ‖AdF1 v⁻¹ (-A) μ x‖ ≤ C.spacing ord / C.spacing n * tΛ := by
  have hv := hF.gauge_mem _ (mem_bondsIn.1 hb).1
  simp only [AdF1, Pi.inv_apply, Pi.neg_apply, G.opNorm_Ad (inv_mem hv), norm_neg]
  rw [div_mul_eq_mul_div, le_div_iff₀ (C.spacing_pos n), mul_assoc, mul_comm ‖A μ x‖]
  exact mul_le_mul_of_nonneg_left (hF.norm_le (μ, x) hb) (C.spacing_pos ord).le

variable [NeZero N] [CompactSpace G.carrier] {ν : FlowNumbers}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}

section Second

variable {Z : ℓ.ChainCentre G} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {e C₂₈ ϑcol ϑf ϑ t τ ς s : ℝ} {B : FlowBase N C.toScales}
  {𝔄 y₃ y₂ : Form1 N C.size} {D : ℓ.ChainArguments N}
  {θ χ : Site C.size → ℝ} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {J : LinkArgument N C.toScales}
  {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
  {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "S₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "h₂" => Label.secondPairTransform ℓ P 𝒳 𝔫 R s z v D k₃
local notation "k₂" => secondGauge h𝒳 hL 𝔫 Y₂ 𝒜 E υ g J h₂
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ J.config

private theorem second_trivial {y : Site C.size} (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hχ : (S₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ)
    (hJ : J.inner = innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A))
    (hf : J.fluctuation = y₃) (hc : J.config = B.config)
    (hl : (S₂).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      ν ϑcol ϑf ϑ Cl (SupportField.restrict _ Z.base) Zr χ τ ϑ J (𝒜 J) (E J) (υ J))
    (hfl : (S₂).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ (SupportField.restrict _ Z.base)
      Zr t τ ⟨J.toFlowBase, 𝒜 J, E J⟩ y₂ (g ⟨J.toFlowBase, 𝒜 J, E J⟩))
    {Y₃ : Finset (Site C.size)} {c₃ : Config N C.size}
    {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {δ : ℝ}
    (hfr : h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ Y₃
      (expMul (C.spacing 0 : ℂ) y₃ B.config) c₃ D.config D.boxField D.cutReference θ u k₃ v
      (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A) ς δ)
    (hb : (μ, y) ∈ bondsIn box) (hw : y ∈ hole ∨ y + unit _ μ ∈ hole) :
    (W₂).gauge v μ y = 1 := by
  have hw' := (touching_ends hw).1
  have hyX := (mem_bondsIn.1 hb).1
  have hsub := (h𝒳 X hX).treatedBox_subset_unionSites.trans (unionSites_mono hXY)
  have hsub' : box ⊆ (S₂).X := hsub.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
  have hb' := bondsIn_mono hsub' hb
  have hmove := hl.expU_move _ hb'
  have hχ₀ : χ y = 0 := hχ.eq_zero _ (hsub' hyX) fun h ↦
    h𝒳.notMem_boundarySites_of_dinf_le (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hY
      (mem_treatedBoxRegion.2 ⟨X, hX, hyX⟩) (hsub hyX) (z := y) (by simp)
        (mem_inter.2 ⟨mem_inter.2 ⟨hsub' hyX, mem_siteNbhd.2 ⟨_, hsub hyX, by simp⟩⟩, h⟩)
  have hform : y₂ μ y = 𝒜 J μ y := hfl.form_eq _ hb' fun h ↦
    (hw.elim (mem_sdiff.1 (mem_bondsIn.1 h).1).2 (mem_sdiff.1 (mem_bondsIn.1 h).2).2).elim
  have hv := hfr.gauge_expMul_innerForm_eq hX hXY _ hb
  have hθ : θ y = 1 := hfr.isHoleCutoff.eq_one y
    (siteNbhd_mono Subset.rfl (Nat.one_le_iff_ne_zero.2 (by have := C.L_pos; positivity)) hw')
  simp only [hχ₀, Complex.ofReal_zero, zero_smul, smul_zero, expU_zero, one_mul, hJ, hf] at hmove
  simp only [moveC_one_smul_apply, hθ, sub_self, Complex.ofReal_zero, zero_smul, smul_zero,
    expU_zero] at hv
  rw [Config.gauge, expMul, hform, hmove, hc, mul_assoc _ _ (B.config μ y)]
  exact hv

/-- Before step `N` of `lem:stage-frame`, extend the output transformation of
`prop:second-configuration` by the real box gauge. The flow already has the
right continuation on touching bonds. Both the representative `W₂` and the
gauged configuration on the second support are preserved. -/
theorem stageHoleFrame_second (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂)
    (hYc : Cubes.IsConn Y₂) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (hM : 1 ≤ 𝔫.toBoundaryParams.M₁)
    (hχ : (S₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) χ)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ β' tΛ Z.base.toConfig h₀ v A)
    (hJ : J.inner = innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A))
    (hf : J.fluctuation = y₃) (hc : J.config = B.config)
    (H : h𝒳.IsSecondOutput hL 𝔫 ν Y Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf ϑ cg Cβ t τ ς B
      𝔄 D h₀ v A θ (ℓ.referenceTransform P 𝒳 𝔫 R s z D.config) y₃ k₃ χ J h₂
      (𝒜 J) (E J) (υ J) y₂ (g ⟨J.toFlowBase, 𝒜 J, E J⟩) k₂) :
    ∃ k : Site C.size → GLN, (∀ y ∈ (S₂).Y, k y = k₂ y) ∧
      EqOnBondsIn (S₂).Y (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp
        ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z D) ((W₂).gauge k) ∧
      h𝒳.StageHoleFrame hL 𝔫 hX (P.depth + 1) Z.base ((W₂).gauge k) k 0
        (C.spacing ord / C.spacing n * tΛ) := by
  let k := fun y ↦ if y ∈ hole then v y else k₂ y
  have hk (y) (hy : y ∈ (S₂).Y) : k y = k₂ y := ite_eq_right (mem_sdiff.1 hy).2
  refine ⟨k, hk, H.secondConfig.eq_gauge.trans ((EqOnBondsIn.refl _ _).gauge
    (fun y hy ↦ (hk y hy).symm)), ?_⟩
  constructor
  · intro y hy hw
    have hyX := (surface_star le_rfl hy hw (y := y) (by simp)).2.1
    refine ⟨1, v y, ?_, by simp, hF.gauge_mem y⟩
    rw [one_mul]
    by_cases hy' : y ∈ hole
    · exact ite_eq_left hy'
    have hy₂ : y ∈ (S₂).Y := mem_sdiff.2 ⟨unionSites_mono hXY
      ((h𝒳 X hX).treatedBox_subset_unionSites hyX), hy'⟩
    rw [hk y hy₂]
    exact (secondGauge_eq_secondFrameGauge (R := R) (s' := s) (z := z) (A := D) (k₃ := k₃)
      (v := v) (h𝒳 X hX).isActive.one_le_oldOrder (h𝒳 X hX).oldOrder_lt hYc hY
      H.chainLink H.collarFlow hy₂ (siteNbhd_mono Subset.rfl hM hw)).trans
        (secondFrameGauge_of_mem hX hXY hyX)
  intro y hy μ hw
  have hw' := (touching_ends hw).1
  obtain ⟨hK, hyX, -⟩ := surface_star le_rfl hy hw' (y := y) (by simp)
  have hb : (μ, y) ∈ bondsIn box :=
    mem_bondsIn.2 ⟨hyX, (surface_star le_rfl hy hw' (dinf_self_add_unit y μ)).2.1⟩
  have he := second_trivial hX hXY hY hχ hJ hf hc H.chainLink H.collarFlow H.frame hb hw
  have hbox := hF.isBoxFrame X hX hXY
  refine ⟨AdF1 v⁻¹ (-A), ?_, ?_⟩
  · rw [Config.gauge_gauge_inv, ← box_inverse hbox hb]
    have hh := congrFun₂ (Config.gauge_gauge_inv (W₂) v).symm μ y
    rw [Config.gauge, he] at hh
    exact hh
  exact (mul_le_mul_of_nonneg_right (unit_le_surface h𝒳 hX hL 𝔫 hK (P.depth + 1))
    (norm_nonneg _)).trans (box_norm hbox hb)

end Second

variable {D : ThirdPairData N C.toScales} {cr : Config N C.size}
  {H₁ H₂ : Form1 N C.size} {β e : ℝ}

local notation "q" => C.spacing ord / C.spacing n * tΛ

omit [CompactSpace G.carrier] in
private theorem last_bond (hI : ℓ.IsThirdPairInside P 𝒳 X G β e cr H₁ H₂ D)
    (hY : Cubes.IsUnionOfComponents 𝒳 X)
    (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072) (ht : q ≤ 1 / 256)
    (hx : x ∈ (Rₘ P.depth).plusSites) (hw : x ∈ hole ∨ x + unit _ μ ∈ hole) :
    ∃ B : Form1 N C.size, (D.third.gauge (D.nearGauge * v)⁻¹) μ x =
      expMul (C.spacing 0 : ℂ) B U.toConfig μ x ∧
      (Rₘ P.depth).D.spacingAt x * ‖B μ x‖ ≤ 2 * (512 * e + q) := by
  have hw' := (touching_ends hw).1
  obtain ⟨hK, hX₀, -⟩ := surface_star (Nat.le_succ _) hx hw' (y := x) (by simp)
  obtain ⟨hK', hX₁, -⟩ := surface_star (Nat.le_succ _) hx hw' (dinf_self_add_unit x μ)
  have hb : (μ, x) ∈ bondsIn box := mem_bondsIn.2 ⟨hX₀, hX₁⟩
  let F := D.surfaceFields H₁ H₂ A 0 v
  have hT := (hI.isUnitBoundAt_field h𝒳 hY A 0 v (by omega) hβ he hK).unitNorm_le
    x (by simp [d1_self])
  have hT' : C.spacing ord * ‖AdF1 v⁻¹ F.field μ x‖ ≤ 512 * e := by
    rw [AdF1, Pi.inv_apply, G.opNorm_Ad (inv_mem (hF.gauge_mem _ hX₀))]
    exact (mul_norm_le_unitNorm (C.spacing_pos ord).le μ).trans hT
  have hA := box_norm hF hb
  have ha := C.spacing_monotone (Nat.zero_le ord)
  have hs : 512 * e ≤ 1 / 256 := by linarith only [he]
  have hprod := mul_norm_movedForm_le ha hT' hA hs ht
  refine ⟨_, ?_, (mul_le_mul_of_nonneg_right (unit_le_surface h𝒳 hX hL 𝔫 hK P.depth)
    (norm_nonneg _)).trans hprod⟩
  have hcfg : D.third μ x = ((expMul (C.spacing 0 : ℂ) F.field 1).gauge D.nearGauge) μ x :=
    (hI.field_mem_and_third_eq h𝒳 hY A 0 v 𝔫.cubeTest.hG (by linarith only [he])
      (b := (μ, x)) (mem_bondsIn.2 ⟨hK, hK'⟩)).2
  have hu := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hT'.trans hs)
  have hb' := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hA.trans ht)
  calc
    _ = (((expMul (C.spacing 0 : ℂ) F.field 1).gauge D.nearGauge).gauge
        (D.nearGauge * v)⁻¹) μ x := by rw [Config.gauge, hcfg]; rfl
    _ = _ := by
      rw [Config.gauge_gauge, mul_inv_rev, inv_mul_cancel_right, ← DirectAction.expMul_gauge',
        expMul, box_inverse hF hb, expMul, expMul,
        expU_movedForm (hu.trans_lt (by norm_num)) (hb'.trans_lt (by norm_num)), mul_assoc]

variable {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- A single component of the old family is a union of components, as
needed in the application of `prop:third-inside` in `lem:stage-frame`. -/
theorem isUnionOfComponents_of_mem {P : OperationParams} (h : ℓ.AreSmallOld P 𝒳)
    (hx : X ∈ 𝒳) : Cubes.IsUnionOfComponents 𝒳 X := by
  intro Y hy hY
  by_cases h' : Y = X
  · exact h'.subset
  exact (hY.ne_empty (disjoint_iff_inter_eq_empty.1 (Cubes.disjoint_of_mem_touchComponents
    (h Y hy).mem_largeComponents (h X hx).mem_largeComponents h'))).elim

omit [CompactSpace G.carrier] in
private theorem last_surface (hI : ℓ.IsThirdPairInside P 𝒳 X G β e cr H₁ H₂ D)
    (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072) (ht : q ≤ 1 / 256)
    (hk : ∀ y ∈ siteNbhd hole 1, y ∈ ℓ.thirdSurface P 𝒳 X → y ∈ box →
      k y = D.nearGauge y * v y) :
    h𝒳.StageHoleFrame hL 𝔫 hX P.depth U D.third k e (2 * (512 * e + q)) ∧
      ∀ y ∈ hole, y ∈ ℓ.thirdSurface P 𝒳 X → y ∈ box →
        ∃ w g : GLN, k y = w * g ∧ ‖(w : Mat) - 1‖ ≤ e ∧ g ∈ G.carrier := by
  have hY := h𝒳.isUnionOfComponents_of_mem hX
  have hg (y) (hw : y ∈ siteNbhd hole 1) (hK : y ∈ ℓ.thirdSurface P 𝒳 X) (hyX : y ∈ box) :
      ∃ w g : GLN, k y = w * g ∧ ‖(w : Mat) - 1‖ ≤ e ∧ g ∈ G.carrier := by
    refine ⟨D.innerGauge y, D.realGauge y * D.surfaceGauge y * v y, ?_, ?_,
      mul_mem (mul_mem (hI.realGauge_mem y) (hI.surfaceGauge_mem y)) (hF.gauge_mem y hyX)⟩
    · simp only [hk y hw hK hyX, ThirdPairData.nearGauge, mul_assoc]
    have hh := hI.innerGauge_le y (thirdSurface_subset_thirdBoxInner h𝒳 hY hK)
    rwa [h𝒳.sc_label_eq_oldOrder hY hK, oldLayerDecay_eq_one (by omega), one_mul] at hh
  refine ⟨⟨?_, ?_⟩, fun y hy ↦ hg y (subset_siteNbhd _ _ hy)⟩
  · intro y hy hw
    obtain ⟨hK, hyX, -⟩ := surface_star (Nat.le_succ _) hy hw (y := y) (by simp)
    exact hg _ hw hK hyX
  intro y hy μ hw
  obtain ⟨B, hB, hb⟩ := last_bond hI hY hF hβ he ht hy hw
  obtain ⟨hw₁, hw₂⟩ := touching_ends hw
  obtain ⟨hK, hyX, -⟩ := surface_star (Nat.le_succ _) hy hw₁ (y := y) (by simp)
  obtain ⟨hK', hyX', -⟩ := surface_star (Nat.le_succ _) hy hw₁ (dinf_self_add_unit y μ)
  refine ⟨B, ?_, hb⟩
  simpa only [Config.gauge, Pi.inv_apply, Pi.mul_apply, hk y hw₁ hK hyX, hk _ hw₂ hK' hyX']
    using hB

omit [CompactSpace G.carrier] in
/-- The surface representation in step `N` (c) of `lem:stage-frame`. The real
factors of `κ₁` cost nothing in the gauge test. In the field test we retain
the ratio of the old unit to the box unit. -/
theorem stageHoleFrame_last (hI : ℓ.IsThirdPairInside P 𝒳 X G β e cr H₁ H₂ D)
    (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072) (ht : q ≤ 1 / 256)
    (hk : ∀ y ∈ siteNbhd hole 1, k y = D.nearGauge y * v y) :
    h𝒳.StageHoleFrame hL 𝔫 hX P.depth U D.third k e (2 * (512 * e + q)) :=
  (last_surface (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (hX := hX) (k := k)
    hI hF hβ he ht (fun y hy _ _ ↦ hk y hy)).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {T : StageFrameData G C.toScales E} {c : E → Config N C.size} {p : E}

/-- Both normalisations of `eq:link` at the surviving neighbours in step
`N` of `lem:stage-frame`. No ordinary relative move is available here. -/
private theorem last_gauge (hR : P.depth + 2 ≤ C.R n)
    (h : T.Ready (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
      Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hx : x ∈ (Rₘ P.depth).Y) (hw : x ∈ siteNbhd hole 1) :
    T.gauge (Rₘ P.depth) p x = T.transform p x := by
  have hx' : x ∈ (Rₘ P.depth).plusSites :=
    mem_inter.2 ⟨(Rₘ P.depth).Y_subset_X hx, subset_siteNbhd _ _ hx⟩
  have hobs := (surface_star (Nat.le_succ _) hx' hw (y := x) (by simp)).2.2
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hw
  have hΩ : x ∉ (Rₘ P.depth).D'.Ω 1 := fun ho ↦ (mem_sdiff.1 (h.collar w x ho (by
    rw [dinf_comm]; omega))).2 hw
  have hbc := (mem_detB_iff_bc_eq (Rₘ P.depth).D'.toDomSeq x).1
    (mem_detB_of_sc_eq_zero _ (Nat.le_zero.1 (DomainSeq.sc_le_of_notMem hΩ)))
  obtain ⟨_, _, _, hM, hτ, hs, -⟩ := h.link
  obtain ⟨hl, hf⟩ := hM.eval hτ hs ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)
  have hυ := hl.factor_eq_one x hx fun _ _ _ hb ↦ centre_ne_of_mem_boundaryBonds
    (stageFrameSetting_Ω_succ P.depth) (stageObservation_outer hR hobs P.depth).2 hb
  change T.maps.factor (T.argument p) _ = 1 at hυ
  rw [hbc] at hυ
  simp only [StageFrameData.gauge, linkGauge, hbc, hυ, mul_one]
  exact (congrArg (T.transform p x * ·)
    (congrArg Inv.inv (hf.gauge_eq_one x hx hΩ))).trans (by simp)

/-- At step `N` of `lem:stage-frame`, paste the box transformation only
on the surface inside the box. On the remaining deleted sites choose
the identity. This preserves the surface tests and gives gauge control
on the full enlargement at any budget covering the two initial costs. -/
theorem exists_ready_last_frames {r₁ r₂ : ℝ} (hR : P.depth + 2 ≤ C.R n)
    {F : E → ThirdPairData N C.toScales}
    (h : T.Ready (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
      Q Qℝ Cl Cfl cg Cβ (fun p ↦ (F p).third))
    (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072) (ht : q ≤ 1 / 256)
    (hr₁ : e ≤ r₁) (hr₂ : 2 * (512 * e + q) ≤ r₂)
    (hI : ∀ p ∈ Q, ∃ c H B, ℓ.IsThirdPairInside P 𝒳 X G β e c H B (F p))
    (hpaste : ∀ p ∈ Q, ∀ x ∈ (Rₘ P.depth).Y, x ∈ siteNbhd hole 1 →
      T.transform p x = (F p).nearGauge x * v x) :
    ∃ u : E → Site C.size → GLN,
      (∀ p, ∀ x ∈ (Rₘ P.depth).Y, u p x = T.transform p x) ∧
      ({T with transform := u} : StageFrameData G C.toScales E).Ready (Rₘ P.depth)
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth) Q Qℝ Cl Cfl cg Cβ
        (fun p ↦ (F p).third) ∧
      ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U (F p).third
        (({T with transform := u} : StageFrameData G C.toScales E).gauge (Rₘ P.depth) p)
        r₁ r₂ ∧
        (0 ≤ r₁ → BondBounds (Rₘ P.depth) n (Yₘ P.depth) T p →
          h𝒳.StageBondBounds hX hL 𝔫 P.depth {T with transform := u} p r₁) := by
  obtain ⟨u, hu, hr, hk⟩ := h.exists_gauge_extension fun p x ↦
    if x ∈ ℓ.thirdSurface P 𝒳 X ∧ x ∈ box then (F p).nearGauge x * v x else 1
  refine ⟨u, hu, hr, fun p hp ↦ ?_⟩
  obtain ⟨c, H, B, hi⟩ := hI p hp
  obtain ⟨hh, hg⟩ := last_surface (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (hX := hX)
    (k := ({T with transform := u} : StageFrameData G C.toScales E).gauge (Rₘ P.depth) p)
    hi hF hβ he ht (by
      intro y hy hK hyX
      rw [hk, ite_eq_left (show y ∈ ℓ.thirdSurface P 𝒳 X ∧ y ∈ box from ⟨hK, hyX⟩)]
      split
      · exact (last_gauge hR h hp (by assumption) hy).trans (hpaste p hp y (by assumption) hy)
      rfl)
  refine ⟨⟨?_, ?_⟩, fun hr₀ hb ↦ ⟨⟨hb.base, hb.inner, hb.outer⟩, ?_⟩⟩
  · intro y hy hw
    obtain ⟨w, g, heq, hw', hg'⟩ := hh.near y hy hw
    exact ⟨w, g, heq, hw'.trans hr₁, hg'⟩
  · intro y hy μ hw
    obtain ⟨A, heq, ha⟩ := hh.bond y hy μ hw
    exact ⟨A, heq, ha.trans hr₂⟩
  intro y _ hw
  by_cases hy : y ∈ ℓ.thirdSurface P 𝒳 X ∧ y ∈ box
  · obtain ⟨w, g, heq, hw', hg'⟩ := hg y hw hy.1 hy.2
    exact ⟨w, g, heq, hw'.trans hr₁, hg'⟩
  refine ⟨1, 1, ?_, by simpa using hr₀, G.carrier.one_mem⟩
  rw [hk, ite_eq_right (show y ∉ (Rₘ P.depth).Y from fun h ↦ (mem_sdiff.1 h).2 hw),
    ite_eq_right hy, one_mul]

/-- Initialise the continuation used by `ready_run_of_shared_data`. In
`lem:stage-frame` step `N` (c), choose the transformation as in
`thirdTransform` near the hole. The maps, configuration and all the
transformation values on the support stay fixed, for the whole family. -/
theorem exists_ready_last_holeFrame (hR : P.depth + 2 ≤ C.R n)
    {F : E → ThirdPairData N C.toScales}
    (h : T.Ready (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
      Q Qℝ Cl Cfl cg Cβ (fun p ↦ (F p).third))
    (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072) (ht : q ≤ 1 / 256)
    (hI : ∀ p ∈ Q, ∃ c H B, ℓ.IsThirdPairInside P 𝒳 X G β e c H B (F p))
    (hpaste : ∀ p ∈ Q, ∀ x ∈ (Rₘ P.depth).Y, x ∈ siteNbhd hole 1 →
      T.transform p x = (F p).nearGauge x * v x) :
    ∃ u : E → Site C.size → GLN,
      (∀ p, ∀ x ∈ (Rₘ P.depth).Y, u p x = T.transform p x) ∧
      ({T with transform := u} : StageFrameData G C.toScales E).Ready (Rₘ P.depth)
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth) Q Qℝ Cl Cfl cg Cβ
        (fun p ↦ (F p).third) ∧
      ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U (F p).third
        (({T with transform := u} : StageFrameData G C.toScales E).gauge (Rₘ P.depth) p)
        e (2 * (512 * e + q)) := by
  obtain ⟨u, hu, hr, hk⟩ := exists_ready_last_frames hR h hF hβ he ht le_rfl le_rfl hI hpaste
  exact ⟨u, hu, hr, fun p hp ↦ (hk p hp).1⟩

variable {cost : ℕ → ℝ}

local notation "initialBudget" => stageBudget P.depth cost (StageFrameData.τ T) P.depth

/-- Initial allowances for the two inductions in `lem:stage-frame`.
The charge of `lem:collar-flow` absorbs the field of `prop:third-inside`
and the box form in the old unit. The centre restriction persists since
the new representative agrees on the support. -/
theorem exists_ready_last_budget (hR : P.depth + 2 ≤ C.R n)
    {F : E → ThirdPairData N C.toScales}
    (h : T.Ready (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
      Q Qℝ Cl Cfl cg Cβ (fun p ↦ (F p).third))
    (hF : IsBoxFrame C.toScales G n β' tΛ box U.toConfig v A)
    (hβ : β ≤ 1) (he : e ≤ 1 / 131072) (ht : q ≤ 1 / 256) (ht₀ : 0 ≤ q)
    (hI : ∀ p ∈ Q, ∃ c H B, ℓ.IsThirdPairInside P 𝒳 X G β e c H B (F p))
    (hpaste : ∀ p ∈ Q, ∀ x ∈ (Rₘ P.depth).Y, x ∈ siteNbhd hole 1 →
      T.transform p x = (F p).nearGauge x * v x)
    (hbound : ∀ p ∈ Q, BondBounds (Rₘ P.depth) n (Yₘ P.depth) T p)
    (hres : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        (T.a + T.b) U (T.argument p) (F p).third (T.transform p))
    (hbox : 512 * e + q ≤ 48 * (T.a + T.b))
    (hpay : 192 * (Real.exp (ν.rate * (4 * C.L)) * stageFlowSize Cl (T.a + T.b)) ≤
      cost P.depth) :
    ∃ L : StageFrameData G C.toScales E, L = {T with transform := L.transform} ∧
      L.Ready (Rₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ P.depth)
        Q Qℝ Cl Cfl cg Cβ (fun p ↦ (F p).third) ∧
      ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U (F p).third
          (L.gauge (Rₘ P.depth) p) initialBudget (6 * initialBudget) ∧
        h𝒳.StageBondBounds hX hL 𝔫 P.depth L p initialBudget ∧
        ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            (L.a + L.b) U (L.argument p) (F p).third (L.transform p) := by
  have hs := le_stageCharge h.size_nonneg h.link_nonneg h.rate C.L hpay
  have hs₀ : 0 ≤ cost P.depth := (mul_nonneg (by norm_num) h.size_nonneg).trans hs
  have hc : cost P.depth ≤ initialBudget := by
    rw [stageBudget_step le_rfl, stageBudget_start]
    exact le_add_of_nonneg_left (mul_nonneg (add_nonneg zero_le_one hs₀) h.base_nonneg)
  have he' : e ≤ initialBudget := by linarith only [hbox, ht₀, hs, hs₀, hc]
  have ht' : 2 * (512 * e + q) ≤ 6 * initialBudget := by linarith only [hbox, hs, hc]
  obtain ⟨u, hu, hr, hk⟩ := exists_ready_last_frames hR h hF hβ he ht he' ht' hI hpaste
  refine ⟨{T with transform := u}, rfl, hr, fun p hp ↦ ?_⟩
  obtain ⟨a, d, hd, hrep⟩ := hres p hp
  exact ⟨(hk p hp).1, (hk p hp).2 (hs₀.trans hc) (hbound p hp), a, d, hd,
    hrep.congr_transform h.collar (hu p)⟩

end CoreLean.WilsonLoop.Label.AreSmallOld

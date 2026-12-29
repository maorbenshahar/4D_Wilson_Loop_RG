module

public import CoreLean.WilsonLoop.Core.StageFrameLinksFields
public import CoreLean.WilsonLoop.Core.StageFrameLinksRun
public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.StageBoundaryRegion

/-!
# The outgoing stars in a stage comparison

## Main statements

* `stageStar_unit_le` compares with the local sequence on the whole test region.
* `stageStar_hole_unit_le` bounds the unit even on the deleted side of the hole.
* `stageStar_outer_clearance` separates the two strips.
* `stageForms_of_parent` reduces the comparison for both forms to the
  outgoing bonds meeting the deleted set.
* `Ready.exists_gauge_extension` shows which values are free at the hole.

## References

Core `lem:stage-frame` (a),(c), `eq:boundary-norm`, `eq:flow`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace Label.AreSmallOld

open IsSmallOld Blocks LocalisedSetting SupportField LatticePaths StageFrameData SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {m : ℕ} {x : Site C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ P X
local notation "hole" => Label.chainNbhd ℓ P 𝒳 2
local notation "ord" => OperationParams.oldOrder P n
local notation "Mc" => C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫 m

include hL 𝔫 in
private theorem stageStar_side (i : ℕ) : (28 * Mc + 4) * C.L ^ i ≤ C.M * C.L ^ i := by
  have hs := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL (Nat.zero_le C.k)
  rw [CubeSystem.pi_side, pow_zero, mul_one, mul_one] at hs
  have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
  refine Nat.mul_le_mul_right _ ?_
  omega

include hL in
private theorem stageCollar_parent (hm : ord + m < n) (hx : x ∈ siteNbhd (Yₘ m) (6 * Mc * C.L ^ n))
    {z : Site C.size} (hz : dinf z x ≤ (12 * Mc + 2) * C.L ^ n) : z ∈ Yₘ (m + 1) := by
  obtain ⟨w, hw, h₁⟩ := mem_siteNbhd.1 hx
  have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
  refine enlargeSites_stageFrameDomain_subset hm'
    ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩))
  rw [CubeSystem.pi_side, mul_one]
  have hs := stageStar_side (hL := hL) (𝔫 := 𝔫) n
  rw [add_mul, mul_assoc] at hs hz
  rw [mul_assoc] at h₁
  have := pow_pos C.L_pos n
  have := dinf_triangle z x w
  omega

include hL in
private theorem stageStar_parent (hm : ord + m < n) (hx : x ∈ siteNbhd (Yₘ m) 1)
    {z : Site C.size} (hz : dinf z x ≤ (12 * Mc + 2) * C.L ^ n) : z ∈ Yₘ (m + 1) := by
  refine stageCollar_parent (hL := hL) hm (siteNbhd_mono Subset.rfl ?_ hx) hz
  have := C.L_pos
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- The local unit of the comparison field on the one-site thickening of the
unpunctured stage domain, including the whole hole strip. -/
theorem stageStar_unit_le (hm : ord + m < n) (hx : x ∈ siteNbhd (Yₘ m) 1) :
    (Rₘ m).D.spacingAt x ≤ (D).spacingAt x := by
  have hsc : (Rₘ m).D.toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun h ↦ notMem_empty _
      ((chainOldΩ_of_gt n.lt_succ_self) ▸ h𝒳.stageΩ_subset_chainOldΩ hX m _ h)
  apply C.spacing_monotone
  refine ((D).toDomSeq.mem_iff x _).1 ((D).mem_toDomSeq_Ω.2
    (((h𝒳 X hX).mem_stageLocalSeq_Ω hL 𝔫 hsc).2
      ⟨(Rₘ m).D.mem_toDomSeq_Ω.1 ((Rₘ m).D.toDomSeq.mem_sc x), ?_⟩))
  refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega : 11 ≤ C.L)
    𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (y := x) (fun z hz ↦ ?_) (by simp) hsc
  exact lt_of_not_ge fun h ↦ hz (stageFrameDomain_subset
    (stageStar_parent (hL := hL) (𝔫 := 𝔫) hm hx (h.trans (by gcongr <;> first | rfl | norm_num))))

/-- The cutoff derivative costs at most one unit on the whole inner strip.
There is no restriction to the punctured support in this comparison. -/
theorem stageStar_hole_unit_le (hx : x ∈ siteNbhd hole (9 * Mc * C.L ^ ord)) :
    (Rₘ m).D.spacingAt x ≤ C.spacing ord := by
  obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
  apply C.spacing_monotone
  refine DomainSeq.sc_le_of_notMem fun h ↦ ?_
  have H := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le (le_refl ord) x
    (h𝒳.stageΩ_subset_chainOldΩ hX m _ h) z hz
  rw [Nat.sub_self, pow_zero, mul_one, mul_assoc] at H
  change dinf x z ≤ 9 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ ord at hxz
  rw [mul_assoc] at hxz
  omega

/-- Every site of the outer strip and every neighbour miss the entire
support of the hole cutoff. This also covers a bond entering the strip. -/
theorem stageStar_outer_clearance (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hx : x ∈ (Rₘ m).boundarySites n (Yₘ m)) {y : Site C.size} (hy : dinf y x ≤ 1) :
    y ∉ siteNbhd hole (8 * Mc * C.L ^ ord) := by
  intro hw
  have hx' := (mem_inter.1 (mem_inter.1 hx).1).2
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hw
  rw [dinf_comm y, mul_assoc] at hd
  have hle := Nat.mul_le_mul_left Mc (Nat.pow_le_pow_right C.L_pos (show ord ≤ n by omega))
  have hp := pow_pos C.L_pos n
  have hwX := stageFrameDomain_subset
    (stageStar_parent (hL := hL) (𝔫 := 𝔫) hm hx' (z := w) (by
      have := dinf_triangle w y x
      rw [add_mul, mul_assoc]
      omega))
  have hw' := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide) hwX).1 hw
  obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hdist := distGE_stageFrameDomain (P := P) ((Nat.sub_le ..).trans hR) w
    ((h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl
      (h𝒳 X hX).oldOrder_lt (by decide) hw') z hz
  have hs : (28 * Mc + 4) * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    (stageStar_side (hL := hL) (𝔫 := 𝔫) n).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have := dinf_triangle w y z
  have := dinf_triangle y x z
  rw [mul_assoc] at hxz
  rw [add_mul, mul_assoc] at hs
  omega

/-- The support of the inner move misses every boundary bond, including
those whose terminal endpoint is the boundary site. -/
theorem stageInnerForm_eq_zero_of_boundary (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    {θ : Site C.size → ℝ} {f : Form1 N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (ht : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ) {μ : Fin 4}
    (hx : x ∈ (Rₘ m).boundarySites n (Yₘ m) ∨ x + unit _ μ ∈ (Rₘ m).boundarySites n (Yₘ m)) :
    stageInnerForm θ k f μ x = 0 := by
  apply (stageInnerForm_support ht μ).2
  rcases hx with hx | hx
  · exact stageStar_outer_clearance hm hR hx (by simp)
  exact stageStar_outer_clearance hm hR hx ((dinf_comm ..).trans_le (dinf_add_unit x μ))

variable [NeZero N] [CompactSpace G.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {U : GField G C.size} {Q Qℝ : Set E} {Cl Cfl cg ϑf ϑ : ℝ} {Cβ : ℝ → ℝ}
  {T : StageFrameData G C.toScales E} {c : E → Config N C.size} {p : E}

local notation "parent" => Rₘ (m + 1)
local notation "K" => StageFrameData.gauge T (parent) p
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- On the full child collar the outer factor of the parent is exactly one
at the determining point. Thus only the small factors of the transformation
and the flow enter the comparison with a real gauge. -/
theorem stageCollar_gauge (hm : ord + m < n)
    (h : T.Ready (parent) hr hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hrp : (parent).HasStageRestriction n (Yₘ (m + 1)) hr hG ν ϑf ϑ (T.a + T.b)
      U (T.argument p) (c p) (T.transform p))
    (ht : ϑ ≤ 1 / 16) (hd : 2 * (|cg| * stageFlowSize Cl (T.a + T.b)) + T.γ ≤ 1 / 16)
    (hx : x ∈ siteNbhd (Yₘ m) (6 * Mc * C.L ^ n)) (hx' : x ∈ (parent).Y) :
    ∃ v g : GLN, K x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier := by
  have hΩ : (parent).D'.Ω (n + 1) = ∅ :=
    subset_empty.1 (((parent).Ω_subset _).trans
      ((h𝒳.stageΩ_subset_chainOldΩ hX (m + 1) _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
  have hfar : ∀ z ∉ Yₘ (m + 1), (6 * Mc + 1) * C.L ^ n < dinf (bc (parent).D'.toDomSeq x) z := by
    intro z hz
    have hsc : (parent).D'.toDomSeq.sc x ≤ n :=
      DomainSeq.sc_le_of_notMem fun a ↦ notMem_empty _ (hΩ ▸ a)
    have hb := (dinf_bc_lt (parent).D'.toDomSeq x).trans_le (Nat.pow_le_pow_right C.L_pos hsc)
    have := dinf_triangle x (bc (parent).D'.toDomSeq x) z
    refine lt_of_not_ge fun hle ↦ hz (stageCollar_parent (hL := hL) (𝔫 := 𝔫) hm hx ?_)
    rw [dinf_comm, add_mul, mul_assoc]
    rw [add_mul, mul_assoc, one_mul] at hle
    omega
  obtain ⟨_, _, _, hM, hτ, hs, -⟩ := h.link
  have hl := (hM.eval hτ hs ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)).1
  have hυ : T.maps.factor (T.argument p) (bc (parent).D'.toDomSeq x) = 1 :=
    hl.factor_eq_one x hx' (fun i hi b hb ↦ centre_ne_of_mem_boundaryBonds hΩ hfar hb)
  obtain ⟨_, g, z, _, η, he, hcen, hz, _, hη, -⟩ := hrp.exists_centre
  obtain ⟨_, hF⟩ := h.state.family
  have hg := hcen.gauge_mem x hx'
  have h₁ := (hz x hx').2.trans (show η ≤ 1 / 16 by linarith only [ht, hη, h.size_nonneg])
  have hf := Units.norm_inv_sub_one_le_two_mul _ ((hF.norm_gauge_sub_one_le p hp x hx').trans hd)
    (by norm_num)
  have h₂ := (LatticePaths.norm_conj_sub_one' (G.unitary _ hg)).trans_le hf
  let y := bc (parent).D'.toDomSeq x
  refine ⟨z y * (g y * ((T.maps.eval T.τ (T.a + T.b) (T.argument p)).gauge x)⁻¹ * (g y)⁻¹),
    _, ?_, ?_, hg⟩
  · simp only [StageFrameData.gauge, linkGauge, he, hυ, LinkMaps.eval, y]
    group
  · rw [Units.val_mul]
    have hmul := norm_mul_mul_sub_one_le h₁ (show ‖(1 : Mat) - 1‖ ≤ 0 by simp) h₂
    rw [mul_one] at hmul
    exact hmul.trans (by norm_num)

/-- In the child test region the outer factor of the parent is exactly one
at the determining point. Thus only the small factors of the transformation
and the flow enter the comparison with a real gauge. -/
theorem stageStar_gauge (hm : ord + m < n)
    (h : T.Ready (parent) hr hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hrp : (parent).HasStageRestriction n (Yₘ (m + 1)) hr hG ν ϑf ϑ (T.a + T.b)
      U (T.argument p) (c p) (T.transform p))
    (ht : ϑ ≤ 1 / 16) (hd : 2 * (|cg| * stageFlowSize Cl (T.a + T.b)) + T.γ ≤ 1 / 16)
    (hx : x ∈ siteNbhd (Yₘ m) 1) (hx' : x ∈ (parent).Y) :
    ∃ v g : GLN, K x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier := by
  refine stageCollar_gauge hm h hp hrp ht hd (siteNbhd_mono Subset.rfl ?_ hx) hx'
  have := C.L_pos
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

open LatticeKappa PairConcrete Transports

/-- The actual two representations of the parent on every outgoing star
disjoint from the common hole, including the boundary of the child.
The first norm is taken in the child's unit. -/
theorem stageStar_parent_frame (hm : ord + m < n)
    (h : T.Ready (parent) hr hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q) :
    ∃ A : Form1 N C.size, EqOnBondsIn (parent).Y (T.config p)
      (expMul (C.spacing 0 : ℂ) A U.toConfig) ∧
      EqOnBondsIn (parent).Y (c p) ((T.config p).gauge K) ∧
      ∀ x ∈ siteNbhd (Yₘ m) 1, x ∉ hole →
        x ∈ (parent).Y ∧ unitNorm U.toConfig A ((Rₘ m).D.spacingAt x) x ≤ T.nextForm Cl Cfl ∧
        ∀ μ, x + unit _ μ ∉ hole → x + unit _ μ ∈ (parent).Y := by
  obtain ⟨A, hA⟩ := h.state.exists_baseRep
  obtain ⟨he, hb⟩ := hA p hp
  refine ⟨A p, he.eq.mono (parent).Y_subset_X, h.state.config p hp, ?_⟩
  intro x hx ho
  have hx' : x ∈ (parent).Y :=
    mem_sdiff.2 ⟨stageStar_parent (hL := hL) (𝔫 := 𝔫) hm hx (by simp), ho⟩
  refine ⟨hx', (unitNorm_mono_unit ((Rₘ m).D.spacingAt_pos x).le
    (stageFrame_unit_le x)).trans (hb x hx'), ?_⟩
  intro μ hμ
  refine mem_sdiff.2 ⟨stageStar_parent (hL := hL) (𝔫 := 𝔫) hm hx
    ((dinf_add_unit x μ).trans ?_), hμ⟩
  have := pow_pos C.L_pos n
  rw [add_mul]
  omega

variable {θ : Site C.size → ℝ} {f : Form1 N C.size} {b δ : ℝ}
  {W : ComplexData N C.toScales} {A : StageForms N C n P}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}

local notation "nextCfg" => pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A (m + 1)
local notation "inner" => stageInnerForm θ K f
local notation "outer" => stageOuterForm K f
local notation "aₓ" => DomainSeq.spacingAt (LocalisedSetting.D (Rₘ m))

omit [CompactSpace G.carrier] in
/-- Compare the norms on a single star. Only the values of a representative on
the four outgoing bonds are needed, with no test on its first differences. -/
private theorem stageStar_norm_le {k : Site C.size → GLN} {V : Config N C.size} {a a' : ℝ}
    (ha : C.spacing 0 ≤ a) (ha' : a ≤ a') (hf : unitNorm V f a' x ≤ b)
    (hg : ∃ v g : GLN, k x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier)
    (he : ∀ μ, ∃ B : Form1 N C.size, (V.gauge k⁻¹) μ x =
      expMul (C.spacing 0 : ℂ) B U.toConfig μ x ∧ a * ‖B μ x‖ ≤ 1 / 32) :
    unitNorm U.toConfig (stageOuterForm k f) a x ≤ 3 * b := by
  choose B he hB using he
  let L : Form1 N C.size := fun μ ↦ B μ μ
  have he' (μ) : expMul (C.spacing 0 : ℂ) L U.toConfig μ x = (V.gauge k⁻¹) μ x :=
    (he μ).symm
  have hn : unitNorm (expMul (C.spacing 0 : ℂ) L U.toConfig) (stageOuterForm k f) a x =
      unitNorm (V.gauge k⁻¹) (stageOuterForm k f) a x := by
    simp only [unitNorm, gradU, Dfw, he']
  obtain ⟨v, g, hv, hv', hg⟩ := hg
  have hV : EqOnBondsIn univ V ((V.gauge k⁻¹).gauge k) := by
    rw [Config.gauge_gauge, mul_inv_cancel, Config.gauge_one]
  have hu := (C.spacing_pos 0).le.trans ha
  have h₁ := unitNorm_stageFrame_relative_le (f := f) hV (mem_univ x)
    (fun _ ↦ mem_univ _) hv hv' hg hu
  have h₂ := (unitNorm_mono_unit (U := V) (c := f) (x := x) hu ha').trans hf
  refine (unitNorm_le_expMul (A := L) (c := stageOuterForm k f) (x := x)
    U.isGField_toConfig ha le_rfl hB).trans ?_
  rw [hn]
  unfold stageOuterForm
  linarith only [h₁, h₂]

/-- The strips for the actual successor configuration. The remaining tests
are confined to deleted sites of the one-site collar and to individual
outgoing bonds touching the hole. On those bonds one can use a different
representative of the continued configuration. No continuation of the
parent frame identity across the hole is required. -/
theorem stageForms_of_parent (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (h : T.Ready (parent) hr hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c) (hp : p ∈ Q)
    (hc : c p = nextCfg)
    (hrp : (parent).HasStageRestriction n (Yₘ (m + 1)) hr hG ν ϑf ϑ (T.a + T.b)
      U (T.argument p) (c p) (T.transform p))
    (ht : ϑ ≤ 1 / 16) (hd : 2 * (|cg| * stageFlowSize Cl (T.a + T.b)) + T.γ ≤ 1 / 16)
    (ha : T.nextForm Cl Cfl ≤ 1 / 32) (hb : 0 ≤ b)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    {w : Site C.size → GLN}
    (hf : ∀ x ∈ siteNbhd (Yₘ m) 1, ∀ d, StageStrip ℓ P X m x d →
      unitNorm nextCfg f ((D).spacingAt x) x + ChainFar.gaugeError (w x) ≤
        b * Real.exp (-(δ / 4) * d))
    (hg : ∀ y ∈ (Rₘ m).plusSites, y ∈ hole →
      ∃ v g : GLN, K y = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier)
    (he : ∀ y ∈ (Rₘ m).plusSites, ∀ μ, y ∈ hole ∨ y + unit _ μ ∈ hole →
      ∃ B : Form1 N C.size, ((nextCfg).gauge K⁻¹) μ y =
        expMul (C.spacing 0 : ℂ) B U.toConfig μ y ∧ aₓ y * ‖B μ y‖ ≤ 1 / 32) :
    (∀ y ∈ (Rₘ m).boundarySites n (Yₘ m), unitNorm U.toConfig outer (aₓ y) y ≤
      3 * (b * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ)))) ∧
    ∀ y ∈ (Rₘ m).plusSites, unitNorm U.toConfig inner (aₓ y) y ≤
      6 * (b * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))) := by
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := stageStar_parent_frame hm h hp
  have hu (y) (hy : y ∈ siteNbhd (Yₘ m) 1)
      (htest : y ∈ (Rₘ m).plusSites ∨ y ∈ (Rₘ m).boundarySites n (Yₘ m))
      (d) (hs : StageStrip ℓ P X m y d) :
      unitNorm U.toConfig outer (aₓ y) y ≤ 3 * (b * Real.exp (-(δ / 4) * d)) := by
    have hplus (z) (hz : dinf z y ≤ 1) (hw : z ∈ hole) : y ∈ (Rₘ m).plusSites := by
      refine htest.resolve_right fun hy' ↦ stageStar_outer_clearance hm hR hy' hz ?_
      exact mem_siteNbhd.2 ⟨z, hw, by simp⟩
    have hw : 0 ≤ ChainFar.gaugeError (w y) := (norm_nonneg _).trans (le_max_left _ _)
    refine stageStar_norm_le (C.spacing_monotone (Nat.zero_le _)) (stageStar_unit_le hm hy)
      ((le_add_of_nonneg_right hw).trans (hf y hy d hs)) ?_ ?_
    · by_cases ho : y ∈ hole
      · exact hg y (hplus y (by simp) ho) ho
      exact stageStar_gauge hm h hp hrp ht hd hy (hL₃ y hy ho).1
    intro μ
    by_cases ho : y ∈ hole
    · exact he y (hplus y (by simp) ho) μ (.inl ho)
    by_cases hn : y + unit _ μ ∈ hole
    · exact he y (hplus _ (dinf_add_unit y μ) hn) μ (.inr hn)
    obtain ⟨hy', hnorm, hn'⟩ := hL₃ y hy ho
    have hμ : (μ, y) ∈ bondsIn (parent).Y := mem_bondsIn.2 ⟨hy', hn' μ hn⟩
    refine ⟨L, ?_, (mul_norm_le_unitNorm ((Rₘ m).D.spacingAt_pos y).le μ).trans
      (hnorm.trans ha)⟩
    have hk := hL₂.gauge (u := K⁻¹) (v := K⁻¹) (fun _ _ ↦ rfl)
    rw [Config.gauge_gauge, inv_mul_cancel, Config.gauge_one, hc] at hk
    exact (hk _ hμ).trans (hL₁ _ hμ)
  constructor
  · intro y hy
    exact hu y (mem_inter.1 (mem_inter.1 hy).1).2 (.inr hy) _ (stageStrip_outer hL h𝒳 hX
      𝔫.toBoundaryParams hm hR hy)
  intro y hy
  have hy' : y ∈ siteNbhd (Yₘ m) 1 := siteNbhd_mono sdiff_subset le_rfl (mem_inter.1 hy).2
  by_cases hw : y ∈ siteNbhd hole (9 * Mc * C.L ^ ord)
  · have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
    have hyX := siteNbhd_stageFrameDomain_subset hL hm'
      (siteNbhd_mono Subset.rfl (by norm_num : 1 ≤ 2) hy')
    have hbound := hu y hy' (.inl hy) _ (stageStrip_hole (h𝒳 := h𝒳) (hX := hX)
      (𝔟 := 𝔫.toBoundaryParams) hL hyX hw)
    refine (unitNorm_scaleForm_le_mul (c := outer) (φ := θ) (κ := 1)
      ((Rₘ m).D.spacingAt_pos y).le (fun z ↦ abs_le.2
        ⟨by linarith [(hθ.mem_Icc z).1], (hθ.mem_Icc z).2⟩)
      (hθ.isUnitCutoff.mul_abs_inv_mul_sub_le (stageStar_hole_unit_le hw) y)).trans ?_
    linarith only [hbound]
  have hz (μ z) (hzy : dinf y z ≤ 1) : inner μ z = 0 := by
    apply (stageInnerForm_support hθ μ).2
    intro h
    apply hw
    have hpos : 0 < Mc * C.L ^ ord := by have := C.L_pos; positivity
    refine siteNbhd_mono Subset.rfl ?_ (siteNbhd_siteNbhd_subset _ _ 1
      (mem_siteNbhd.2 ⟨z, h, hzy⟩))
    change 8 * Mc * C.L ^ ord + 1 ≤ 9 * Mc * C.L ^ ord
    simp only [mul_assoc]
    omega
  rw [unitNorm_congr_form (c' := 0) hz, unitNorm_zero]
  positivity

end Label.AreSmallOld

namespace StageFrameData

open Blocks SmallFieldBlocks LocalisedSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {ν : FlowNumbers}
  {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Q Qℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}
  {T : StageFrameData G S E}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The restriction of `lem:stage-frame` (d) reads the transformation at
determining points of the support only. -/
theorem _root_.CoreLean.WilsonLoop.LocalisedSetting.HasStageRestriction.congr_transform
    {J : LinkArgument N S} {V : Config N S.size} {k k' : Site S.size → GLN} {ϑf ϑ s : ℝ}
    (h : 𝔖.HasStageRestriction n Y hr hG ν ϑf ϑ s U J V k)
    (hc : 𝔖.D'.HasCollar 𝔖.Y) (heq : ∀ x ∈ 𝔖.Y, k' x = k x) :
    𝔖.HasStageRestriction n Y hr hG ν ϑf ϑ s U J V k' := by
  obtain ⟨Z, g, w, B, η, hk, hZ, hw, hη, hs, hB, hV⟩ := h.exists_centre
  refine ⟨Z, g, fun x ↦ k' x * (g x)⁻¹, B, η, ?_, hZ, ?_, hη, hs, ?_, hV⟩
  · funext x
    simp
  · intro x hx
    dsimp only
    rw [heq _ (𝔖.D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx), hk]
    simpa only [mul_inv_cancel_right] using hw x hx
  · intro i hi b hb hy
    obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
    rw [heq _ hx, heq _ hy']
    exact hB _ _ _ hb hy

/-- In `lem:stage-frame` (c), prescribe the gauge on the deleted side
without changing the maps, input fields, exponents or configuration.
Every site outside the support is its own determining point. -/
theorem Ready.exists_gauge_extension (h : T.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c)
    (k : E → Site S.size → GLN) :
    ∃ u : E → Site S.size → GLN,
      (∀ p, ∀ x ∈ 𝔖.Y, u p x = T.transform p x) ∧
      ({T with transform := u} : StageFrameData G S E).Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c ∧
      ∀ p x, ({T with transform := u} : StageFrameData G S E).gauge 𝔖 p x =
        if x ∈ 𝔖.Y then T.gauge 𝔖 p x else k p x := by
  let u := fun p x ↦ if x ∈ 𝔖.Y then T.transform p x else
    k p x * (T.maps.eval T.τ (T.a + T.b) (T.argument p)).gauge x *
      (T.maps.factor (T.argument p) x)⁻¹
  have heq (p) (x) (hx : x ∈ 𝔖.Y) : u p x = T.transform p x := ite_eq_left hx
  refine ⟨u, heq, {h with link := ?_}, ?_⟩
  · obtain ⟨a, b, d, hM, hτ, hs, hres⟩ := h.link
    exact ⟨a, b, d, hM, hτ, hs, fun p hp ↦
      (hres p hp).congr_transform h.collar (heq p)⟩
  intro p x
  by_cases hx : x ∈ 𝔖.Y
  · rw [ite_eq_left hx]
    simp only [gauge, linkGauge, heq p _ (𝔖.D'.bc_mem_of_Ω_one_subset h.collar.Ω_one_subset hx)]
    rfl
  have hsc : 𝔖.D'.toDomSeq.sc x = 0 := Nat.eq_zero_of_le_zero
    (DomainSeq.sc_le_of_notMem fun h' ↦ hx (h.collar.Ω_one_subset h'))
  have hbc : bc 𝔖.D'.toDomSeq x = x := by
    have hd := dinf_bc_lt 𝔖.D'.toDomSeq x
    rw [hsc, pow_zero] at hd
    exact (dinf_eq_zero.1 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd))).symm
  simp only [gauge, linkGauge, hbc, u, ite_eq_right hx, LinkMaps.eval, argument]
  group

end StageFrameData

namespace Label.AreSmallOld

open Blocks IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳}
  {m : ℕ} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : GField G C.size} {Q Qℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {T : StageFrameData G C.toScales E} {c : E → Config N C.size}

local notation "𝔖" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "Yₘ" => Label.stageFrameDomain ℓ P X
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A quantifier in the star test of `stageForms_on_strips` matters. Even
for fixed successor configurations and a fixed parameter the `Ready` tests
of `lem:stage-frame` (d) allow an extension failing this test at a deleted
site. This does not exclude a suitably chosen extension. -/
theorem exists_ready_not_stageStar_gauge (hR : P.depth + 2 ≤ C.R n)
    (h : T.Ready (𝔖) hr hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c) (p : E) :
    ∃ T' : StageFrameData G C.toScales E,
      T'.Ready (𝔖) hr hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c ∧
      T'.config = T.config ∧ (∀ y ∈ (𝔖).Y, T'.gauge (𝔖) p y = T.gauge (𝔖) p y) ∧
      ∃ x ∈ siteNbhd (Yₘ m) 1, x ∈ ℓ.chainNbhd P 𝒳 2 ∧
        StageStrip ℓ P X m x (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ∧
        ¬ ∃ v g : GLN, T'.gauge (𝔖) p x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧
          g ∈ G.carrier := by
  obtain ⟨x, hx, hi⟩ := h𝒳.exists_mem_chainNbhd_componentInterior hX
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hR' : 0 < C.R n := pow_pos C.L_pos _
  have hd := (distGE_stageFrameDomain (ℓ := ℓ) (X := X) (P := P) (m := m)
    ((Nat.sub_le ..).trans hR)).symm
  have hx' : x ∈ Yₘ m := hd.mem_of_dinf_le (by positivity) hi (by simp)
  have ho : x ∉ (𝔖).Y := fun h' ↦ (mem_sdiff.1 h').2 hx
  let k : GLN := Units.map (algebraMap ℂ Mat : ℂ →* Mat) (Units.mk0 2 (by norm_num))
  have hk : ‖(k : Mat)‖ = 2 := by
    change ‖algebraMap ℂ Mat 2‖ = 2
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one]
    norm_num
  obtain ⟨u, -, hu, he⟩ := h.exists_gauge_extension (fun _ _ ↦ k)
  refine ⟨{T with transform := u}, hu, rfl,
    fun y hy ↦ (he p y).trans (ite_eq_left hy), x, subset_siteNbhd _ _ hx', hx,
    stageStrip_hole (h𝒳 := h𝒳) (hX := hX) (𝔟 := 𝔫.toBoundaryParams) hL
      (stageFrameDomain_subset hx') (subset_siteNbhd _ _ hx), ?_⟩
  rintro ⟨v, g, he', hv, hg⟩
  have hv' := norm_sub_norm_le (v : Mat) 1
  rw [norm_one] at hv'
  have heq : k = v * g := ((he p x).trans (ite_eq_right ho)).symm.trans he'
  rw [heq, Units.val_mul] at hk
  have hmul := norm_mul_le (v : Mat) (g : Mat)
  rw [CStarRing.norm_of_mem_unitary (G.unitary _ hg), mul_one] at hmul
  linarith only [hv, hv', hk, hmul]

end Label.AreSmallOld

end CoreLean.WilsonLoop

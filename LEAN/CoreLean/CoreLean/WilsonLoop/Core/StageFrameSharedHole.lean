module

public import CoreLean.WilsonLoop.Core.StageFrameShared
public import CoreLean.WilsonLoop.Core.StageFrameCellsSum
public import CoreLean.WilsonLoop.Core.BoundaryBonds

/-!
# Continuing the stage gauge across the hole

## Main statements

* `isAddedStageEnd_of_near_hole` finds an internal row of order zero
  through a surviving neighbour of a deleted site.
* `gauge_eq_of_near_hole` identifies the actual output gauge there.
* `StageHoleFrame.tests` supplies the two hole tests for `stageForms_of_parent`.
* `exists_ready_holeFrame` continues the frame across one step of the run.

## Implementation notes

The gauge on deleted sites can be chosen freely. At surviving neighbours
the same choice is forced by the added row and the two normalisations of
the link. This allows the representative of a bond crossing the hole to
be updated by the relative move. At the first stage one still needs a
continuation on touching bonds. The row identity in `ThirdStageHole`
only tests bonds with both ends in the support.

## References

Core `lem:stage-frame` (c),(d), `lem:chain-link`, `lem:collar-flow`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting StageFrameData SupportField SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {hX : X ∈ 𝒳} {m : ℕ} {x : Site C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "Mc" => C.L ^ 𝔫.toBoundaryParams.eMc
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- On the surviving side of the hole there is an added bond with both
ends in the support, even at a corner (`lem:stage-frame` (c)). -/
theorem isAddedStageEnd_of_near_hole (hc : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hx : x ∈ (Rₘ m).Y) (hw : x ∈ siteNbhd hole 1) :
    h𝒳.IsAddedStageEnd hX hL 𝔫 m x := by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hw
  have hno (y) (hy : dinf y x ≤ 1) : y ∉ (Rₘ m).D'.Ω 1 := fun h ↦
    (mem_sdiff.1 (hc w y h (by
      rw [dinf_comm]
      have := dinf_triangle y x w
      omega))).2 hw
  have h₁ : 1 ≤ n := (h𝒳 X hX).isActive.one_le_oldOrder.trans (P.oldOrder_le n)
  let G₁ := C.cells 1 (h₁.trans ℓ.ord_le)
  have hY : G₁.IsUnion (Rₘ m).Y :=
    ((CubeGrid.isUnion_unionSites _).of_dvd
      ((C.cells_side_dvd_cells _ ℓ.ord_le h₁).trans (C.cells_side_dvd_pi ℓ.ord_le))).sdiff
        (h𝒳.isUnion_chainNbhd (show 1 ≤ C.eM by have := C.eM₂_add_two_le; omega) 2)
  let c := x.cast C.cellNum_zero.symm
  let g := C.cells 0 (Nat.zero_le C.k)
  have he : g.centre c = x := C.centre_cells_zero_cast x
  obtain ⟨y, hy, he'⟩ : ∃ y, (0, y) ∈ C.bondsWithin 0 (Nat.zero_le _) (Rₘ m).Y ∧
      (g.centre y = x ∨ g.centre (y + unit _ 0) = x) := by
    have key (d) (hd : G₁.cubeOf (g.centre d) = G₁.cubeOf (g.centre c)) :
        g.centre d ∈ (Rₘ m).Y :=
      hY x hx (CubeGrid.mem_sites.2 (by rwa [he] at hd))
    have hside : 3 * g.side ≤ G₁.side := by
      change 3 * C.L ^ 0 ≤ C.L ^ 1
      simpa using C.three_le_L
    rcases CubeGrid.cubeOf_centre_add_unit_or hside c 0 with h | h
    · exact ⟨c, Scales.mem_bondsWithin.2 ⟨he.symm ▸ hx, key _ h⟩, .inl he⟩
    have e : g.centre (c - unit (C.cellNum 0) 0 + unit (C.cellNum 0) 0) = x :=
      (congrArg g.centre (sub_add_cancel c (unit (C.cellNum 0) 0))).trans he
    refine ⟨c - unit (C.cellNum 0) 0, Scales.mem_bondsWithin.2 ⟨key _ h, ?_⟩, .inr e⟩
    exact e.symm ▸ hx
  refine ⟨0, Nat.zero_le _, (0, y), ?_, hy, stageFrame_not_layer_zero hy, ?_⟩
  · have hd := g.dinf_centre_add_unit_le y 0
    change _ ≤ C.L ^ 0 at hd
    rw [pow_zero] at hd
    refine ((Rₘ m).D'.mem_layerBonds_zero).2 ⟨?_, ?_⟩
    · apply hno
      rcases he' with e | e
      · rw [e, dinf_self]; omega
      rwa [← e]
    apply hno
    rcases he' with e | e
    · rw [← e, dinf_comm]
      exact hd
    rw [e, dinf_self]; omega
  exact mem_insert.2 (he'.imp Eq.symm (fun e ↦ mem_singleton.2 e.symm))

variable [NeZero N] [CompactSpace G.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {T : StageFrameData G C.toScales E} {ν : FlowNumbers} {U : GField G C.size}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {Q Qℝ : Set E} {p : E} {c : E → Config N C.size}
  {V W : Config N C.size} {B : FlowBase N C.toScales} {f : Form1 N C.size}
  {k z u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- At a surviving neighbour of the hole, the flow gauge and boundary
factor in `eq:link` are both one. Hence the actual gauge of the stage
is the relative gauge times the parent gauge. -/
theorem gauge_eq_of_near_hole (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (h : T.Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ c)
    (hp : p ∈ Q) (ht : ∀ y ∈ (Rₘ m).Y, T.transform p y =
      h𝒳.stageCutoffGauge hX hL 𝔫 m B f z k y)
    (hx : x ∈ (Rₘ m).Y) (hw : x ∈ siteNbhd hole 1) :
    T.gauge (Rₘ m) p x = z x * k x := by
  have ha := isAddedStageEnd_of_near_hole h.collar hx hw
  obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hw
  have h₀ : x ∉ (Rₘ m).D'.Ω 1 := fun ho ↦ (mem_sdiff.1 (h.collar w x ho (by
    rw [dinf_comm]; omega))).2 hw
  have hb : bc (Rₘ m).D'.toDomSeq x = x := by
    have hsc := Nat.eq_zero_of_le_zero (DomainSeq.sc_le_of_notMem h₀)
    have hd' := dinf_bc_lt (Rₘ m).D'.toDomSeq x
    rw [hsc, pow_zero] at hd'
    exact (dinf_eq_zero.1 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd'))).symm
  have hΩ : (Rₘ m).D'.Ω (n + 1) = ∅ := subset_empty.1 (((Rₘ m).Ω_subset _).trans
    ((h𝒳.stageΩ_subset_chainOldΩ hX m _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
  have hn : x ∉ (Rₘ m).D.Ω n := by
    intro ho
    have hsep := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le
      (le_refl ord) x ((h𝒳.chainOldSeq hL).Ω_anti (by omega : ord + 1 ≤ n)
        (h𝒳.stageΩ_subset_chainOldΩ hX m n ho)) w hw
    rw [Nat.sub_self, pow_zero, mul_one] at hsep
    have := Nat.mul_pos (pow_pos C.L_pos 𝔫.cubeTest.eMc) (pow_pos C.L_pos ord)
    rw [mul_assoc] at hsep
    omega
  have hfar : ∀ y ∉ Yₘ m, (6 * Mc + 1) * C.L ^ n < dinf x y := by
    intro y hy
    have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
    have hwX : w ∈ (C.pi n ℓ.ord_le).unionSites X :=
      siteNbhd_stageFrameDomain_subset (ℓ := ℓ) (X := X) (P := P.toOperationParams)
      hL hm' (mem_siteNbhd.2 ⟨x, (mem_sdiff.1 hx).1, (dinf_comm w x).trans_le (by omega)⟩)
    have hw' := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide : 2 ≤ 10) hwX).1 hw
    have hdist := distGE_stageFrameDomain (P := P.toOperationParams) ((Nat.sub_le ..).trans hR) w
      ((h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl
        (h𝒳 X hX).oldOrder_lt (by decide) hw') y (mem_compl.2 hy)
    have hs := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side] at hs
    have hside := hs.trans (Nat.mul_le_mul_right (C.L ^ n)
      (Nat.le_mul_of_pos_right C.M (show 0 < C.R n from pow_pos C.L_pos _)))
    rw [mul_assoc] at hside
    rw [add_mul, mul_assoc, one_mul]
    have := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔫.toBoundaryParams.eMc)
    have := pow_pos C.L_pos n
    have htri := dinf_triangle w x y
    rw [dinf_comm w x] at htri
    omega
  obtain ⟨_, _, _, hM, hτ, hs, -⟩ := h.link
  obtain ⟨hl, hf⟩ := hM.eval hτ hs ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)
  have hυ := hl.factor_eq_one x hx (fun _ _ _ h ↦ centre_ne_of_mem_boundaryBonds hΩ
    (by rw [hb]; exact hfar) h)
  have hg := hf.gauge_eq_one x hx h₀
  classical
  rw [hb] at hυ
  simp only [StageFrameData.gauge, linkGauge, hb, ht x hx, stageCutoffGauge, ite_eq_left ha,
    stageAddedGauge, ite_eq_right hn]
  change T.maps.factor (T.argument p) x = 1 at hυ
  rw [hυ, mul_one]
  exact (congrArg (z x * k x * ·) (congrArg Inv.inv hg)).trans (by simp)

variable {r s t δ b : ℝ}

variable (h𝒳 hX hL 𝔫 m U V k r s) in
/-- The continuation needed in (c). Only sites within one lattice
step of the deleted set are tested. On a bond touching that set the
logarithm is measured in the unit at the initial site. -/
structure StageHoleFrame : Prop where
  near : ∀ y ∈ (Rₘ m).plusSites, y ∈ siteNbhd hole 1 →
    ∃ v g : GLN, k y = v * g ∧ ‖(v : Mat) - 1‖ ≤ r ∧ g ∈ G.carrier
  bond : ∀ y ∈ (Rₘ m).plusSites, ∀ μ, y ∈ hole ∨ y + unit _ μ ∈ hole →
    ∃ A : Form1 N C.size, (V.gauge k⁻¹) μ y =
      expMul (C.spacing 0 : ℂ) A U.toConfig μ y ∧ (Rₘ m).D.spacingAt y * ‖A μ y‖ ≤ s

omit [NeZero N] [CompactSpace G.carrier] in
/-- On one bond, the bilinear error in `lem:product` costs at most twice
the incoming move when the previous logarithm is at most `1 / 32`. -/
private theorem hole_product {a : ℝ} {A H : Form1 N C.size} {μ : Fin 4}
    (ha : C.spacing 0 ≤ a) (hH : a * ‖H μ x‖ ≤ 2 * t) (ht : 2 * t ≤ 1 / 8)
    (hA : a * ‖A μ x‖ ≤ s) (hs : s ≤ 1 / 32) :
    expMul (C.spacing 0 : ℂ) H (expMul (C.spacing 0 : ℂ) A U.toConfig) μ x =
      expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) H A) U.toConfig μ x ∧
    a * ‖movedForm (C.spacing 0) H A μ x‖ ≤ s + 6 * t := by
  have h₀ := C.spacing_pos 0
  have h₁ := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hH.trans ht)
  have h₂ := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hA.trans hs)
  constructor
  · simp only [expMul, expU_movedForm (h₁.trans_lt (by norm_num))
      (h₂.trans_lt (by norm_num)), mul_assoc]
  have hd := norm_movedForm_sub_sub_le h₀ H A h₁ (h₂.trans (by norm_num))
  have he : ‖movedForm (C.spacing 0) H A μ x - A μ x - H μ x‖ ≤ 2 * ‖H μ x‖ :=
    hd.trans (mul_le_mul_of_nonneg_right (by linarith only [h₂]) (norm_nonneg _))
  have hh := norm_add₃_le (a := movedForm (C.spacing 0) H A μ x - A μ x - H μ x)
    (b := H μ x) (c := A μ x)
  rw [sub_add_cancel, sub_add_cancel] at hh
  have hb := mul_le_mul_of_nonneg_left (hh.trans (add_le_add_left
    (add_le_add_left he _) _)) (h₀.le.trans ha)
  linarith only [hb, hH, hA]

omit [NeZero N] [CompactSpace G.carrier] in
private theorem hole_subset (hm : ord + m < n) :
    (Rₘ m).plusSites ⊆ (Rₘ (m + 1)).plusSites := by
  have hm' : m < P.depth := by
    unfold OperationParams.oldOrder at hm
    omega
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm'.le
    (fun he ↦ (hm'.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm'] at hn
  exact hn.plusSites_subset

omit [NeZero N] [CompactSpace G.carrier] in
/-- The two missing star tests of `stageForms_of_parent`. The budget for
the logarithm only decreases under restriction to the next unit. -/
theorem StageHoleFrame.tests (h : h𝒳.StageHoleFrame hL 𝔫 hX (m + 1) U V k r s)
    (hm : ord + m < n) (hr : r ≤ 1 / 4) (hs : s ≤ 1 / 32) :
    (∀ y ∈ (Rₘ m).plusSites, y ∈ hole →
      ∃ v g : GLN, k y = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier) ∧
    ∀ y ∈ (Rₘ m).plusSites, ∀ μ, y ∈ hole ∨ y + unit _ μ ∈ hole →
      ∃ A : Form1 N C.size, (V.gauge k⁻¹) μ y =
        expMul (C.spacing 0 : ℂ) A U.toConfig μ y ∧ (Rₘ m).D.spacingAt y * ‖A μ y‖ ≤ 1 / 32 := by
  constructor
  · intro y hy hw
    obtain ⟨v, g, he, hv, hg⟩ := h.near y (hole_subset hm hy) (subset_siteNbhd _ _ hw)
    exact ⟨v, g, he, hv.trans hr, hg⟩
  intro y hy μ hw
  obtain ⟨A, he, hA⟩ := h.bond y (hole_subset hm hy) μ hw
  exact ⟨A, he, (mul_le_mul_of_nonneg_right (stageFrame_unit_le (h𝒳 := h𝒳)
    (hL := hL) (hX := hX) (𝔟 := 𝔫.toBoundaryParams) (m := m) y)
    (norm_nonneg _)).trans (hA.trans hs)⟩

omit [CompactSpace G.carrier] in
/-- Propagate the continuation through the relative move of (c). The two
budgets pay for a product of transformations and for a product of
exponentials respectively. -/
theorem StageHoleFrame.step (h : h𝒳.StageHoleFrame hL 𝔫 hX (m + 1) U V k r s)
    (hm : ord + m < n) (hr : r ≤ 1 / 4) (hs : s ≤ 1 / 32) (ht : 2 * t ≤ 1 / 8)
    (hrel : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) W
      ((expMul (C.spacing 0 : ℂ) f V).gauge z))
    (hf : ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l, StageStrip ℓ P.toOperationParams X m y l →
      unitNorm V f (((h𝒳 X hX).stageLocalSeq hL 𝔫 m).spacingAt y) y +
        ChainFar.gaugeError (z y) ≤ b * Real.exp (-(δ / 4) * l))
    (hb : b * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)) ≤ t)
    (hu : ∀ y ∈ siteNbhd hole 1, u y = z y * k y) :
    h𝒳.StageHoleFrame hL 𝔫 hX m U W u ((1 + t) * r + t) (s + 6 * t) := by
  have hy' (y) (hy : y ∈ (Rₘ m).plusSites) : y ∈ siteNbhd (Yₘ m) 1 :=
    siteNbhd_mono sdiff_subset le_rfl (mem_inter.1 hy).2
  have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
  have hsub := siteNbhd_stageFrameDomain_subset (ℓ := ℓ) (X := X) (P := P.toOperationParams)
    hL hm'
  have H (y) (hy : y ∈ (Rₘ m).plusSites) (hw : y ∈ siteNbhd hole 1) :
      unitNorm V f (((h𝒳 X hX).stageLocalSeq hL 𝔫 m).spacingAt y) y +
        ChainFar.gaugeError (z y) ≤ t := by
    have hw' : y ∈ siteNbhd hole (9 * Mc * C.L ^ ord) := by
      have := C.L_pos
      exact siteNbhd_mono Subset.rfl (Nat.one_le_iff_ne_zero.2 (by positivity)) hw
    exact (hf y (hy' y hy) _ (stageStrip_hole (h𝒳 := h𝒳) (hX := hX)
      (𝔟 := 𝔫.toBoundaryParams) hL (hsub (siteNbhd_mono Subset.rfl (by decide) (hy' y hy)))
      hw')).trans hb
  constructor
  · intro y hy hw
    obtain ⟨v, g, he, hv, hg⟩ := h.near y (hole_subset hm hy) hw
    refine ⟨z y * v, g, by rw [hu y hw, he, mul_assoc], ?_, hg⟩
    have hz := (le_max_left _ _).trans ((le_add_of_nonneg_left
      (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)).trans (H y hy hw))
    have hmul := norm_mul_mul_sub_one_le hz hv (show ‖(1 : Mat) - 1‖ ≤ 0 by simp)
    rw [mul_one, add_zero, mul_one] at hmul
    exact hmul.trans_eq (by ring)
  intro y hy μ hw
  obtain ⟨hw₁, hw₂⟩ : y ∈ siteNbhd hole 1 ∧ y + unit _ μ ∈ siteNbhd hole 1 := by
    rcases hw with h | h
    · exact ⟨subset_siteNbhd _ _ h, mem_siteNbhd.2 ⟨_, h, dinf_add_unit y μ⟩⟩
    exact ⟨mem_siteNbhd.2 ⟨_, h, dinf_self_add_unit y μ⟩, subset_siteNbhd _ _ h⟩
  obtain ⟨v, g, he, hv, hg⟩ := h.near y (hole_subset hm hy) hw₁
  obtain ⟨A, hA, hnorm⟩ := h.bond y (hole_subset hm hy) μ hw
  have hB := (mul_le_mul_of_nonneg_right (stageFrame_unit_le (h𝒳 := h𝒳)
    (hL := hL) (hX := hX) (𝔟 := 𝔫.toBoundaryParams) (m := m) y) (norm_nonneg _)).trans hnorm
  have hout : (Rₘ m).D.spacingAt y * ‖stageOuterForm k f μ y‖ ≤ 2 * t := by
    have hsize := (le_add_of_nonneg_right ((norm_nonneg _).trans
      (le_max_left _ _))).trans (H y hy hw₁)
    have hh := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ _).le μ).trans hsize
    simp only [stageOuterForm, AdF1, Pi.inv_apply, he]
    refine (mul_le_mul (stageStar_unit_le hm (hy' y hy))
      (norm_Ad_mul_le_two (hv.trans hr) hg _).2 (norm_nonneg _)
        (DomainSeq.spacingAt_pos _ _).le).trans ?_
    linarith only [hh]
  have hprod := hole_product (U := U) (C.spacing_monotone (Nat.zero_le _)) hout ht hB hs
  refine ⟨_, ?_, hprod.2⟩
  have heq : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) V ((V.gauge k⁻¹).gauge k) := by
    rw [Config.gauge_gauge, mul_inv_cancel, Config.gauge_one]
  have hh := (stageFrame_relative_gauge hrel heq).gauge
    (u := (z * k)⁻¹) (v := (z * k)⁻¹) (fun _ _ ↦ rfl)
  rw [Config.gauge_gauge, inv_mul_cancel, Config.gauge_one] at hh
  have hxy : (μ, y) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X) := mem_bondsIn.2
    ⟨hsub (siteNbhd_mono Subset.rfl (by decide) (hy' y hy)), hsub
      (siteNbhd_siteNbhd_subset _ 1 1 (mem_siteNbhd.2 ⟨y, hy' y hy, dinf_add_unit y μ⟩))⟩
  have he' := hh (μ, y) hxy
  refine Eq.trans ?_ (he'.trans (Eq.trans ?_ hprod.1))
  · simp only [Config.gauge, Pi.inv_apply, Pi.mul_apply, hu y hw₁, hu _ hw₂]
  simp only [expMul, stageOuterForm] at hA ⊢
  rw [hA]

omit [NeZero N] [CompactSpace G.carrier] in
/-- In the reference frame the continuation has zero cost. -/
theorem stageHoleFrame_one (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hX : X ∈ 𝒳) (m : ℕ) (U : GField G C.size) :
    h𝒳.StageHoleFrame hL 𝔫 hX m U U.toConfig 1 0 0 := by
  constructor
  · exact fun _ _ _ ↦ ⟨1, 1, by simp, by simp, G.carrier.one_mem⟩
  exact fun _ _ _ _ ↦ ⟨0, by simp [expMul_zero_left], by simp⟩

/-- Simultaneously choose the actual output gauges in (d). Their values on the
punctured supports, and hence the link data, are unchanged. The same continuation
then works at every point of the parameter domain. -/
theorem exists_ready_holeFrame (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (h : T.Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ c)
    {V : E → Config N C.size} {k z : E → Site C.size → GLN} {f : E → Form1 N C.size}
    (hh : ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX (m + 1) U (V p) (k p) r s)
    (hr : r ≤ 1 / 4) (hs : s ≤ 1 / 32) (ht : 2 * t ≤ 1 / 8)
    (hrel : ∀ p ∈ Q, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (c p)
      ((expMul (C.spacing 0 : ℂ) (f p) (V p)).gauge (z p)))
    (hf : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l, StageStrip ℓ P.toOperationParams X m y l →
      unitNorm (V p) (f p) (((h𝒳 X hX).stageLocalSeq hL 𝔫 m).spacingAt y) y +
        ChainFar.gaugeError (z p y) ≤ b * Real.exp (-(δ / 4) * l))
    (hb : b * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)) ≤ t)
    (hg : ∀ p ∈ Q, ∀ y ∈ (Rₘ m).Y, T.transform p y =
      h𝒳.stageCutoffGauge hX hL 𝔫 m (T.base p) (f p) (z p) (k p) y) :
    ∃ u : E → Site C.size → GLN,
      (∀ p, ∀ x ∈ (Rₘ m).Y, u p x = T.transform p x) ∧
      ({T with transform := u} : StageFrameData G C.toScales E).Ready (Rₘ m)
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m) Q Qℝ Cl Cfl cg Cβ c ∧
      ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX m U (c p)
        (({T with transform := u} : StageFrameData G C.toScales E).gauge (Rₘ m) p)
        ((1 + t) * r + t) (s + 6 * t) := by
  obtain ⟨u, hu, hu', he⟩ := h.exists_gauge_extension (fun p ↦ z p * k p)
  refine ⟨u, hu, hu', fun p hp ↦ (hh p hp).step hm hr hs ht (hrel p hp) (hf p hp) hb ?_⟩
  intro y hy
  rw [he]
  split
  · exact gauge_eq_of_near_hole hm hR h hp (hg p hp) (by assumption) hy
  rfl

end CoreLean.WilsonLoop.Label.AreSmallOld

module

public import CoreLean.CovariantDifferenceBounds
public import CoreLean.WilsonLoop.Core.ChainFarFinalFrame
public import CoreLean.WilsonLoop.Core.ChainFarFramesBonds
public import CoreLean.WilsonLoop.Core.ChainFarFramesOuter
public import CoreLean.WilsonLoop.Core.FrameBaseCurrent

/-!
# The plain frame at the last link of the chain

## Main statements

* `ChainFar.fine_frame` treats the sites of layer zero, including the boundary.
* `Label.AreSmallOld.IsLinkChain.plain_patches` obtains the patch estimates
  from the last plain link and the collar flow.
* `Label.AreSmallOld.chainFar_plain_frame` proves the identity on internal
  bonds and the decay estimate at every site of the component-free domain.
* `IsLinkChain.chainFar_supported` applies it with the three supported
  comparisons and the transformation `plainGauge`.

## Implementation notes

The plain frame is specified on the domain. Use the identity off that domain
to continue its gauge for differences of the globally defined form. Only layer
zero needs the continuation. At positive scales the collar contains the
whole reading cube.

## References

Core `lem:chain-far`, `eq:chain-far`, `eq:chain-far-bound`, `lem:plain-chain`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ChainFar DomainSeq SequenceIndex RetainedVariational Blocks Transports
  LatticePaths LatticeKappa RetainedSmallField.SignedPerm SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
  {β : ℝ} {x : Site S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ChainFar

/-- Continue the frame gauge by the identity for differences crossing
the boundary, Core `eq:chain-far-bound`. -/
def frameGaugeOn {n : ℕ} (Y : Finset (Site n)) (k : Site n → GLN) (x : Site n) : GLN :=
  if x ∈ Y then k x else 1

/-- At spacing `a₀` the two differences in the Hölder norm cost at most
four times the maximum of the values, Core `eq:chain-far-bound`. -/
private theorem fine_norm {U : Config N S.size} {B : Form1 N S.size} {m : ℝ}
    (hU : IsGField G U) (hx : 𝔖.D.toDomSeq.sc x = 0) (hm : 0 ≤ m)
    (h : ∀ y, dinf x y ≤ 2 → ∀ μ, S.spacing 0 * ‖B μ y‖ ≤ m) :
    unitNorm U B (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U B x ≤ 7 * m := by
  have ha := S.spacing_pos 0
  have he : 𝔖.D.spacingAt x = S.spacing 0 := by rw [spacingAt, hx]
  have grad y (hy : dinf x y ≤ 1) (q : Fin 4 × Fin 4) :
      S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U B q y‖ ≤ 2 * m := by
    have h₁ := norm_mul_norm_Dfw_le_of_norm_Ad_le (a := (S.spacing 0 : ℂ))
      (by exact_mod_cast ha.ne') (U := U) (μ := q.1) (x := y) (C := 1)
      (fun Z ↦ by rw [G.opNorm_Ad (hU _ _), one_mul]) (B q.2)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, one_mul] at h₁
    rw [sq, mul_assoc]
    apply (mul_le_mul_of_nonneg_left h₁ ha.le).trans
    rw [mul_add, two_mul]
    exact add_le_add (h _ ((dinf_triangle _ y _).trans
      (add_le_add hy (dinf_self_add_unit y q.1))) _) (h _ (hy.trans one_le_two) _)
  have hxx : dinf x x ≤ 1 := by simp
  have hn : unitNorm U B (𝔖.D.spacingAt x) x ≤ m + 2 * m := by
    rw [unitNorm, he]
    refine add_le_add ?_ ?_
    · rw [← le_div_iff₀' ha, pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun μ ↦ (le_div_iff₀' ha).2 (h _ (hxx.trans one_le_two) μ)
    · rw [← le_div_iff₀' (pow_pos ha 2), pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun q ↦ (le_div_iff₀' (pow_pos ha 2)).2 (grad _ hxx q)
  have hh : 𝔖.unitHolder β U B x ≤ 4 * m := by
    refine (LocalisedSetting.unitHolder_le_iff (by positivity)).2 ?_
    intro z hz γ hne hd hγ
    rw [hx, pow_zero] at hd
    have hd' := (dinf_le_d1 x z).trans hd
    have h1 : d1 x z = 1 := le_antisymm hd ((dinf_pos.2 hne).trans_le (dinf_le_d1 x z))
    rw [he, hx, pow_zero, h1, Nat.cast_one, div_one, Real.one_rpow, mul_one,
      ← le_div_iff₀' (pow_pos ha 2), gradIncrement, pi_norm_le_iff_of_nonneg (by positivity)]
    intro q
    rw [le_div_iff₀' (pow_pos ha 2)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
    rw [G.opNorm_Ad (hU.hol_mem γ), mul_add]
    exact (add_le_add (grad _ hd' q) (grad _ hxx q)).trans_eq (by ring)
  linarith

variable [NeZero N] [NeZero R] {a : Comparison G S} {Q : Numbers} {u : ℝ}
  {s : Source S} {U : GField G S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Dc" => 𝔖.D.linkDifferenceForm a.base.toConfig a.K a.P
local notation "ω" => 𝔖.D.linkGauge a.base.toConfig a.K a.P

/-- **Layer zero of Core `eq:chain-far-bound`**. At these sites the reading
cube may cross the boundary. Use the pointwise estimate out to two fine
steps, shifting the distance by at most `8L`. -/
theorem fine_frame (ha : a.Bounds 𝔖.D Q u) (hu : 2 * u ≤ 1 / 256)
    (hd : Decays s (Q.rate / 16) (Q.K₁ S.L) (a.error 𝔖.D))
    (hdist : ∀ p z, s.d p z ≤ 𝔖.D.siteDist p z) (hRM : 3 * S.L ≤ R * S.L ^ e)
    (hx : 𝔖.D.toDomSeq.sc x = 0) (hk : ∀ p, AdBound (k p) 16)
    {t : ℝ} (ht : 0 ≤ t) (hz : s.Far x t) :
    unitNorm U.toConfig (AdF1 k⁻¹ Dc) (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β U.toConfig (AdF1 k⁻¹ Dc) x + gaugeError (ω x) ≤
        (113 * (32 * Q.K₁ S.L) * Real.exp (Q.rate / 16 * (8 * S.L))) *
          Real.exp (-(Q.rate / 16) * t) := by
  let M := 32 * Q.K₁ S.L * Real.exp (Q.rate / 16 * (8 * S.L)) * Real.exp (-(Q.rate / 16) * t)
  have hδ : 0 ≤ Q.rate / 16 := by have := Q.rate_pos; positivity
  have hb y t' (ht' : 0 ≤ t') (hy : s.Far y t') :=
    𝔖.D.unitNorm_linkDifferenceForm_add_le (G := G) (fun μ z ↦ (a.base μ z).property)
      (S.spacing_monotone (Nat.zero_le _)) ((ha.unit y).trans hu) ((ha.unitp y).trans hu)
      (ha.gauge y) (ha.gaugep y) (hd y t' ht' hy)
  have h₀ := hb x t ht hz
  have hg : 0 ≤ gaugeError (ω x) := (norm_nonneg _).trans (le_max_left _ _)
  have hK : 0 ≤ Q.K₁ S.L := by
    have := (add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le) hg).trans h₀
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right this (by norm_num))
      (Real.exp_pos _)
  have hM : 0 ≤ M := by unfold M; positivity
  have hnear y (hy : dinf x y ≤ 2) :
      unitNorm (𝔖.D.gaugedMove a.P a.base.toConfig) Dc (𝔖.D.spacingAt y) y +
        gaugeError (ω y) ≤ M := by
    have dist : s.d x y ≤ 8 * S.L := by
      exact ((hdist _ _).trans (𝔖.D.siteDist_le_of_dinf_le (c := 2) hRM
        (by simpa [hx] using hy))).trans_eq (by norm_num)
    refine (hb y _ (le_max_left _ _) (hz.shift dist)).trans ?_
    unfold M
    rw [← mul_assoc, mul_assoc (32 * _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (t - 8 * S.L)) hδ]))
      (by positivity)
  have hm := hnear x (by simp)
  have he : gaugeError (ω x) ≤ M :=
    (le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le)).trans hm
  have hform y (hy : dinf x y ≤ 2) μ : S.spacing 0 * ‖AdF1 k⁻¹ Dc μ y‖ ≤ 16 * M := by
    have h' := (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos y).le μ).trans
      ((le_add_of_nonneg_right (show 0 ≤ gaugeError (ω y) from
        (norm_nonneg _).trans (le_max_left _ _))).trans (hnear y hy))
    refine (mul_le_mul_of_nonneg_left (hk y _).2 (S.spacing_pos 0).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (S.spacing_monotone (Nat.zero_le (𝔖.D.toDomSeq.sc y))) (norm_nonneg _)).trans h')
      (by norm_num)
  have hf := fine_norm (𝔖 := 𝔖) (β := β) (G := G) (fun μ z ↦ (U μ z).property) hx
    (by positivity : 0 ≤ 16 * M) hform
  exact (add_le_add hf he).trans_eq (by unfold M; ring)

end ChainFar

namespace LocalisedSetting

/-- Read a collar-flow bound in the units of the localised sequence.
Every path needed for the smaller modulus still lies in the original
reading patch (Core `eq:chain-far-bound`). -/
theorem IsFormBoundAt.localised {U V : Config N S.size} {A : Form1 N S.size} {τ βd : ℝ}
    (h : 𝔖.IsFormBoundAt βd U A x x τ) (hx : x ∈ 𝔖.Y) (he : EqOnBondsIn 𝔖.X U V)
    (hβ : 0 ≤ β) (hβ' : β ≤ (1 + βd) / 2) :
    unitNorm V A (𝔖.D'.spacingAt x) x ≤ τ ∧
    (ofSeqOn 𝔖.D' univ).unitHolder β V A x ≤ τ := by
  have ht := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans h.1
  constructor
  · rw [← unitNorm_congr he (𝔖.Y_subset_X hx) (𝔖.add_unit_mem_X hx)]
    exact (unitNorm_mono_unit (𝔖.D'.spacingAt_pos x).le (𝔖.spacingAt_le x)).trans h.1
  refine (unitHolder_le_iff ht).2 ?_
  intro z _ γ _ hd hγ
  have hd' := hd.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x))
  have hh := h.2 z (𝔖.mem_X_of_d1_le hx hd') γ hγ hd
  rw [gradIncrement_congr he (𝔖.unitCube_subset x hx) hγ hd'] at hh
  exact (mul_le_mul_of_nonneg_right (show 𝔖.D'.spacingAt x ^ 2 ≤
    𝔖.D.spacingAt x * 𝔖.D'.spacingAt x by
      rw [sq]; exact mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (𝔖.D'.spacingAt_pos x).le)
    gradIncrement_nonneg).trans (hh.trans
      (mul_le_mul_of_nonneg_left (Scales.div_L_pow_rpow_le le_rfl hβ hβ' hd) ht))

private theorem IsCollarFlow.localised_base [NeZero N] [NeZero R] [NeZero R']
    {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg t τ s : ℝ} {Cβ : ℝ → ℝ}
    {Z : MinimiserCentre G S} {U : GField G S.size} {I : FlowArgument N S}
    {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ (SupportField.restrict 𝔖.X U) Z t τ I y g)
    (hs : 𝔖.IsFlowSource ν.rate s (SupportField.restrict 𝔖.X U) I.move I.exponent)
    (ht : (1 + Cfl * s) * τ + Cfl * s ≤ 1 / 160)
    (hβ : 0 ≤ β) (hβ' : β ≤ (1 + ν.βd) / 2) :
    ∃ A, EqOnBondsIn 𝔖.Y (expMul (S.spacing 0 : ℂ) y I.config)
      (expMul (S.spacing 0 : ℂ) A U.toConfig) ∧
      ∀ x ∈ 𝔖.Y, unitNorm U.toConfig A (𝔖.D'.spacingAt x) x ≤ 1 / 160 ∧
        (ofSeqOn 𝔖.D' univ).unitHolder β U.toConfig A x ≤ 1 / 160 := by
  obtain ⟨A, _, he, hb, _⟩ := h.exists_form
  have hu := SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖.X U 1
  refine ⟨A, (he.trans (hu.expMul _ _)).mono 𝔖.Y_subset_X, ?_⟩
  intro x hx
  have hh := (hb s hs.norm_le x hx).localised hx hu hβ hβ'
  exact ⟨hh.1.trans ht, hh.2.trans ht⟩

end LocalisedSetting

namespace ChainFar

/-- Data for the plain frame obtained before comparing the two third
minimisers, Core `lem:chain-far`. No equality of outgoing bonds is required. -/
structure PlainPatches (G : GaugeGroup N) (D : DomainSeq S e he R) (Y : Finset (Site S.size))
    (β : ℝ) (U : GField G S.size) (W₀ cp W : Config N S.size) (k : Site S.size → GLN) : Prop where
  frame : IsFrame G (S.spacing 0 : ℂ) Y W₀ cp W k
  rotation : ∀ p ∈ Y, AdBound (k p) 16
  base : ∃ A, EqOnBondsIn Y W (expMul (S.spacing 0 : ℂ) A U.toConfig) ∧
    ∀ x ∈ Y, unitNorm U.toConfig A (D.spacingAt x) x ≤ 1 / 160 ∧
      (LocalisedSetting.ofSeqOn D univ).unitHolder β U.toConfig A x ≤ 1 / 160

end ChainFar

namespace Label.AreSmallOld

open CubeGrid

variable [NeZero N] [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Zp : PlainCentre G C.toScales} {Wp : Finset (Site C.size)}
  {M₁ M₂ M₃ : LinkMaps N C.toScales G} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {τ₃ τ₂ τ₁ s₃ s₂ s₁ η₂ m : ℝ} {U : Config N C.size} {ν : FlowNumbers}
  {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL D₂
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL D₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "c₂" => plainSecond h𝒳 𝔟 hL Wp D₂ D₃ Zp U
local notation "c₁" => plainThird h𝒳 𝔟 hL Wp D₁ D₂ D₃ Zp U
local notation "k₃" => LocalisedSetting.linkGauge 𝔖₃
  (LinkMaps.move M₃) (LinkMaps.exponent M₃) (LinkMaps.factor M₃) (LinkMaps.gauge M₃) J₃ 1
local notation "k₂" => LocalisedSetting.linkGauge 𝔖₂
  (LinkMaps.move M₂) (LinkMaps.exponent M₂) (LinkMaps.factor M₂) (LinkMaps.gauge M₂) J₂ k₃
local notation "k₁" => plainGauge h𝒳 hL 𝔫 Y₁ Y₂ Y₃ M₁ M₂ M₃ J₁ J₂ J₃
local notation "W₂" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₂ τ₂ s₂ J₂)) (FlowBase.config (LinkArgument.toFlowBase J₂))
local notation "W₁" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₁ τ₁ s₁ J₁)) (FlowBase.config (LinkArgument.toFlowBase J₁))

/-- **The plain patches in Core `lem:chain-far`**. The preceding gauge and
the small factor each cost at most two in the adjoint representation, the
flow costs four. The small form is supplied by the final collar flow. -/
theorem IsLinkChain.plain_patches
    (H : h𝒳.IsLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁) (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃))
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hp : J₁.IsPlain)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ 1 (ℓ.plainLink₁ 𝔟 Zp))
    (hconfig : J₁.config = J₂.config)
    (h₂ : IsFrame G (C.spacing 0 : ℂ) (𝔖₂).Y J₂.config c₂ W₂ k₂)
    (hs : s₁ + η₂ ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, ‖((k₂) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ η₂)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : ℓ.toDomainSeq.AgreeOnInner (𝔖₁).D' (𝔖₁).Y U c₂)
    (hη : η₂ ≤ 1 / 4) (hm : Cl * m ≤ 1 / 4)
    (hform : ∀ z ∈ (𝔖₁).X,
      unitNorm ((U₁).extend 1).toConfig J₁.fluctuation ((𝔖₁).D.spacingAt z) z +
      unitNorm ((U₁).extend 1).toConfig J₁.form ((𝔖₁).D.spacingAt z) z ≤ m)
    (ht : (1 + Cfl * ϑcol) * τ₁ + Cfl * ϑcol ≤ 1 / 160)
    (hβ : 0 ≤ β) (hβ' : β ≤ (1 + ν.βd) / 2) :
    PlainPatches G (ℓ.labelSeqOn 𝔟 D₁) D₁ β Z.base J₁.config c₁ W₁ k₁ := by
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites hY h₀
  have hy : (𝔖₁).Y = D₁ :=
    sdiff_eq_self_of_disjoint (hd.symm.mono_left ((C.pi n ℓ.ord_le).subset_enlargeSites 1 D₁))
  refine ⟨H.isFrame_plainThird_of_componentsIn_eq_empty hY h₀ hWp hp hc hconfig h₂ hs hk
    hcol ha, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (𝔖₁).Y := hy.symm ▸ hx
    have small (w : GLN) (hw : ‖(w : Mat) - 1‖ ≤ 1 / 4) : AdBound w 2 := by
      intro E
      simpa only [mul_one] using norm_Ad_mul_le_two hw G.carrier.one_mem E
    have hf := H.link₁.norm_factor_sub_one_le x hx' m (fun z hz _ ↦ by
      simp only [LinkMaps.eval, hp.outer_eq, unitNorm_zero, zero_add]
      exact hform z hz)
    have hg : AdBound ((M₁.eval τ₁ s₁ J₁).gauge x)⁻¹ 4 := fun E ↦ by
      rw [inv_inv]
      exact (H.flow₁.norm_Ad_le x hx' E).symm
    have hk' := AdBound.mul (by norm_num) (by norm_num) (small _ ((hk x hx').trans hη))
      (small _ (hf.trans hm))
    exact AdBound.mono (by norm_num) (AdBound.mul (by norm_num) (by norm_num) hk' hg)
  · have hh := H.flow₁.localised_base H.link₁.isFlowArgument.isFlowSource ht hβ hβ'
    rw [hy, thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd] at hh
    exact hh

end Label.AreSmallOld

namespace ChainFar

/-- The constant of Core `eq:chain-far-bound`, including the two fine
steps needed on the boundary. -/
def Numbers.frameConst (Q : Numbers) (L : ℕ) (B₆' : ℝ) : ℝ :=
  max (Q.Kf L B₆') (113 * (32 * Q.K₁ L) * Real.exp (Q.rate / 16 * (8 * L)))

variable {D : DomainSeq S e he R} {Y : Finset (Site S.size)} {U : GField G S.size}
  {W₀ cp W : Config N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The continuation is still the same frame on all internal bonds,
Core `eq:chain-far`. -/
theorem PlainPatches.on_domain (h : PlainPatches G D Y β U W₀ cp W k) :
    IsFrame G (S.spacing 0 : ℂ) Y W₀ cp W (frameGaugeOn Y k) ∧
      ∀ p, AdBound (frameGaugeOn Y k p) 16 := by
  have he p (hp : p ∈ Y) : frameGaugeOn Y k p = k p := ite_eq_left hp
  refine ⟨⟨h.frame.exists_form, fun p hp ↦ by rw [he p hp]; exact h.frame.mem_complexified _ hp,
    h.frame.eq_gauge.trans ((EqOnBondsIn.refl _ _).gauge fun p hp ↦ (he p hp).symm)⟩, ?_⟩
  intro p
  by_cases hp : p ∈ Y
  · rw [he p hp]
    exact h.rotation _ hp
  intro E
  simp only [frameGaugeOn, ite_eq_right hp, inv_one, Ad_one, and_self]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

end ChainFar

variable [NeZero N] {r a₀ βb : ℝ} {Q : Numbers} {Kd : BackgroundFieldNumbers}

namespace Label

open CubeGrid Cubes

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {O : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

local notation "Y₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y

namespace AreSmallOld

variable [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld O 𝒳} {𝔟 : BoundaryParams C G}
  {hL : 28 ≤ C.L} {Wp Y₂ Y₃ W₁ : Finset (Site C.size)}
  {a₃ a₂ a₁ : Comparison G C.toScales} {H₃ H₂ H₁ : Site C.size → ℝ}
  {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {Zp : PlainCentre G C.toScales}
  {u : ℝ} {V₁ : Data G C.toScales}
  {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W₀ Wp₁ : Config N C.size}

local notation "D₃" => h𝒳.newSeqOn 𝔟 hL Y₃
local notation "D₂" => h𝒳.outerSeqOn 𝔟 hL Y₂
local notation "D₁" => ℓ.labelSeqOn 𝔟 Y₁
local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "𝓈" => Source.ofSeq (h𝒳.chainNewSeq hL) (↑𝒵)
local notation "c₁" => h𝒳.thirdConfig 𝔟 hL Wp Y₁ Y₂ Y₃ Z A
local notation "cp" => h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Zp A.config
local notation "Dc" => DomainSeq.linkDifferenceForm D₁ a₁.base.toConfig a₁.K a₁.P
local notation "ω" => DomainSeq.linkGauge D₁ a₁.base.toConfig a₁.K a₁.P
local notation "𝔖" => LocalisedSetting.ofSeqOn D₁ Finset.univ
local notation "𝓚" => DomainSeq.backgroundForm D₁ 𝔟.hG W₁ V₁ a₁.base r Kd.B₆

local notation "k₁" => frameGaugeOn Y₁ k

/-- **The identity and bound in the plain frame**, Core `eq:chain-far` and
`eq:chain-far-bound`. Use `IsLinkChain.plain_patches` for the plain link.
The identity holds on every internal bond, with the estimate at every
site including the boundary. No outgoing equality across it is used. -/
theorem chainFar_plain_frame (hY : ℓ.IsConfigDomain 𝒳 Y) (he : ℓ.componentsIn 𝒳 Y₁ = ∅)
    (h₃ : IsStep Q 𝓈 D₃ (a₃.rows D₃) 0 (a₃.error D₃) H₃)
    (h₂ : IsStep Q 𝓈 D₂ (a₂.rows D₂) (a₃.error D₃) (a₂.error D₂) H₂)
    (h₁ : IsStep Q 𝓈 D₁ (a₁.rows D₁) (a₂.error D₂) (a₁.error D₁) H₁)
    (ha : a₁.Bounds D₁ Q u) (hu : 2 * u ≤ 1 / 1280)
    (hc : EqOnBondsIn Y₁ c₁ ((D₁).gaugedMove a₁.K a₁.base.toConfig))
    (hp : EqOnBondsIn Y₁ cp ((D₁).gaugedMove a₁.P a₁.base.toConfig))
    (hf : PlainPatches G D₁ Y₁ β Z.base W₀ cp Wp₁ k) (hcol : (D₁).HasCollar Y₁)
    {F F₀} {r₀ a₅ : ℝ} {B Bp : LBond (D₁).toSeqDom → Mat}
    (h : (D₁).IsSupportBackgroundBase 𝔟.hG W₁ a₀ V₁ a₁.base r Kd.B₆)
    (hchart : IsInnerLandauChart 𝔟.hG a₅ (D₁).toSeqDom (C.toTorus W₁)
      (a₁.base.toConfig.cast (D₁).size_eq_N0) (V₁.toLayer D₁) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (D₁).toSeqDom) 𝔟.hG (C.toTorus W₁)
      (a₁.base.toConfig.cast (D₁).size_eq_N0) (V₁.toLayer D₁) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G _ r) (hBp : Bp ∈ rowPolydiscC G _ r)
    (hK : a₁.K = 𝓚 B) (hKp : a₁.P = 𝓚 Bp) (hrow : a₁.rows D₁ = B - Bp)
    (hβ : 0 ≤ β) (hβb : β ≤ βb) (hβ' : β ≤ 1)
    (hRM : 3 * C.L ≤ 27 * C.L ^ 𝔟.eMc) (hδ : Q.δ₂ = Kd.δ₂)
    (hm : backgroundHolder C.L Kd (Q.rate / 8) r ≤ 1 / 1280) :
    EqOnBondsIn Y₁ c₁ ((expMul (C.spacing 0 : ℂ) Dc cp).gauge ω) ∧
    EqOnBondsIn Y₁ c₁ ((expMul (C.spacing 0 : ℂ) (AdF1 (k₁)⁻¹ Dc) Wp₁).gauge (ω * k₁)) ∧
    ∀ x ∈ Y₁, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm Z.base.toConfig (AdF1 (k₁)⁻¹ Dc) ((D₁).spacingAt x) x +
        (𝔖).unitHolder β Z.base.toConfig (AdF1 (k₁)⁻¹ Dc) x + gaugeError (ω x) ≤
        Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) := by
  have hconf := chainFarConfiguration_internal («Y₁» := Y₁) (Wp := Wp) (Z := Z) (A := A)
    (Zp := Zp) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (u := u) (H₁ := H₁) h₃ h₂
  rw [chainFarCut_of_empty he, hY.sdiff_treatedRegion he] at hconf
  have hcfg := (hconf h₁ ha (hu.trans (by norm_num)) hc hp).1
  obtain ⟨hframe, hrot⟩ := hf.on_domain
  refine ⟨hcfg, frame hcfg hframe, ?_⟩
  intro x hx t ht hz
  have hd := three_links h₃ h₂ h₁
  by_cases hpos : x ∈ (D₁).Ω 1
  · obtain ⟨A', heq, hA⟩ := hf.base
    have hs' : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc := by omega
    have hpatch := ((heq.symm.gauge (u := k₁) (v := k₁) (fun _ _ ↦ rfl)).trans
      (hframe.eq_gauge.symm.trans hp)).mono (hcol.unitCube_subset hs' hpos)
    have hx' : x ∈ (𝔖).Y := mem_filter.2 ⟨mem_univ _, subset_univ _⟩
    exact (frame_estimate («𝔖» := 𝔖) (Kd := Kd) ha hu h hchart hi hr hs hB hBp hK hKp hrow
      hβ hβb hβ' hs' hδ hm hd.2.1 h₁ hx' hpatch (fun p _ ↦ hrot p)
      (hA x hx).1 (hA x hx).2 ht hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hx' : (D₁).toDomSeq.sc x = 0 := Nat.eq_zero_of_le_zero (sc_le_of_notMem hpos)
    exact (fine_frame («𝔖» := 𝔖) (U := Z.base) (β := β) ha (hu.trans (by norm_num))
      hd.2.2.1 h₁.distance hRM hx' hrot ht hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end AreSmallOld

end Label

namespace Label.AreSmallOld

open CubeGrid

variable [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {Z : ℓ.ChainCentre G} {Zp : PlainCentre G C.toScales} {Wp : Finset (Site C.size)}
  {M₁ M₂ M₃ : LinkMaps N C.toScales G} {J₁ J₂ J₃ : LinkArgument N C.toScales}
  {τ₃ τ₂ τ₁ s₃ s₂ s₁ η₂ m : ℝ} {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
  {A : ℓ.ChainArguments N} {a₁ a₂ a₃ : Comparison G C.toScales} {u ρ : ℝ}
  {V₁ : Data G C.toScales} {X : Finset (Site C.size)}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "𝔖₁" => thirdSetting h𝒳 𝔟 hL D₁
local notation "𝔖₂" => secondSetting h𝒳 𝔟 hL D₂
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL D₃
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "k₃" => LocalisedSetting.linkGauge 𝔖₃
  (LinkMaps.move M₃) (LinkMaps.exponent M₃) (LinkMaps.factor M₃) (LinkMaps.gauge M₃) J₃ 1
local notation "k₂" => LocalisedSetting.linkGauge 𝔖₂
  (LinkMaps.move M₂) (LinkMaps.exponent M₂) (LinkMaps.factor M₂) (LinkMaps.gauge M₂) J₂ k₃
local notation "k₁" => plainGauge h𝒳 hL 𝔫 Y₁ Y₂ Y₃ M₁ M₂ M₃ J₁ J₂ J₃
local notation "W₂" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₂ τ₂ s₂ J₂)) (FlowBase.config (LinkArgument.toFlowBase J₂))
local notation "W₁" => expMul (C.spacing 0 : ℂ)
  (LinkObjects.field (LinkMaps.eval M₁ τ₁ s₁ J₁)) (FlowBase.config (LinkArgument.toFlowBase J₁))

local notation "𝒵" => ℓ.treatedRegion 𝒳
local notation "𝒟" => chainNewSeq h𝒳 hL
local notation "𝓈" => Source.ofSeq 𝒟 (↑𝒵)
local notation "E₃" => newSeqOn h𝒳 𝔟 hL D₃
local notation "E₂" => outerSeqOn h𝒳 𝔟 hL D₂
local notation "E₁" => ℓ.labelSeqOn 𝔟 D₁
local notation "c₃" => firstConfig h𝒳 𝔟 hL Wp D₃ Z A
local notation "p₃" => plainFirst h𝒳 𝔟 hL Wp D₃ Zp A.config
local notation "c₂" => secondConfig h𝒳 𝔟 hL Wp D₂ D₃ Z A
local notation "p₂" => plainSecond h𝒳 𝔟 hL Wp D₂ D₃ Zp A.config
local notation "c₁" => thirdConfig h𝒳 𝔟 hL Wp D₁ D₂ D₃ Z A
local notation "p₁" => plainThird h𝒳 𝔟 hL Wp D₁ D₂ D₃ Zp A.config
local notation "Dc" => DomainSeq.linkDifferenceForm E₁ a₁.base.toConfig a₁.K a₁.P
local notation "ω" => DomainSeq.linkGauge E₁ a₁.base.toConfig a₁.K a₁.P
local notation "𝔖" => LocalisedSetting.ofSeqOn E₁ Finset.univ
local notation "𝓚" => DomainSeq.backgroundForm E₁ 𝔫.cubeTest.hG X V₁ a₁.base r Kd.B₆
local notation "κ" => frameGaugeOn D₁ k₁

/-- **The supported comparison at the plain chain**, Core `lem:chain-far`.
The frame uses the actual `plainGauge` on the entire domain. The supported
steps supply both representatives and no frame patches are assumed. -/
theorem IsLinkChain.chainFar_supported
    (H : h𝒳.IsLinkChain hL 𝔫 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
      Y₁ Y₂ Y₃ Z (M₁.eval τ₁ s₁ J₁) (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃))
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (h₀ : ℓ.componentsIn 𝒳 D₁ = ∅)
    (hWp : D₁ ⊆ Wp ∪ ℓ.treatedRegion 𝒳) (hp : J₁.IsPlain)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ 1 (ℓ.plainLink₁ 𝔟 Zp))
    (hconfig : J₁.config = J₂.config)
    (h₂ : IsFrame G (C.spacing 0 : ℂ) (𝔖₂).Y J₂.config p₂ W₂ k₂)
    (hs : s₁ + η₂ ≤ ϑ)
    (hk : ∀ x ∈ (𝔖₁).Y, ‖((k₂) (bc (𝔖₁).D'.toDomSeq x) : Mat) - 1‖ ≤ η₂)
    (hcol : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (ha : ℓ.toDomainSeq.AgreeOnInner (𝔖₁).D' (𝔖₁).Y A.config p₂)
    (hη : η₂ ≤ 1 / 4) (hm : Cl * m ≤ 1 / 4)
    (hform : ∀ z ∈ (𝔖₁).X,
      unitNorm ((U₁).extend 1).toConfig J₁.fluctuation ((𝔖₁).D.spacingAt z) z +
      unitNorm ((U₁).extend 1).toConfig J₁.form ((𝔖₁).D.spacingAt z) z ≤ m)
    (ht : (1 + Cfl * ϑcol) * τ₁ + Cfl * ϑcol ≤ 1 / 160)
    {K : MinimiserConstants G (𝔟).r C.L} (hmin : (𝔟).IsOfMinimiser K)
    (horbit : K.IsMinimalOrbit (𝔟).hr (𝔟).hG)
    (hρ : 0 < ρ) (hav : HasOuterAverageChart G C.L ρ)
    (hC : outerDataConst ρ * 1 ≤ Q.Cav) (hw : 12 * (C.L : ℝ) ≤ Q.width)
    (hsep : summationR1 C.L (1 / 2) (Q.rate / 8) ≤ ((27 * C.L ^ (𝔟).eMc : ℕ) : ℝ))
    (hl₃ : a₃.Supported Q h𝒳 hL 𝔟 𝒟 E₃ 𝔖₃ (D₃ ∩ (Wp ∪ 𝒵))
      ((𝒟).linkData (ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config) A.form₃ A.config)
      ((𝒟).linkData (C.complexAverages A.config) 0 A.config) c₃ p₃ 0 ν.βd ρ 1)
    (hl₂ : a₂.Supported Q h𝒳 hL 𝔟 outerSeq[h𝒳, hL, 𝔟] E₂ 𝔖₂
      (D₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ Wp))
      (outerSeq[h𝒳, hL, 𝔟].linkData
        (ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config) A.form₂ c₃)
      (outerSeq[h𝒳, hL, 𝔟].linkData (C.complexAverages A.config) 0 p₃)
      c₂ p₂ (a₃.error E₃) ν.βd ρ 1)
    (hl₁ : a₁.Supported Q h𝒳 hL 𝔟 ℓ.toDomainSeq E₁ 𝔖₁ (D₁ ∩ (Wp ∪ 𝒵))
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A D₁) A.form₁ c₂)
      (ℓ.toDomainSeq.linkData (C.complexAverages A.config) 0 p₂)
      c₁ p₁ (a₂.error E₂) ν.βd ρ 1)
    (hb : a₁.Bounds E₁ Q u) (hu : 2 * u ≤ 1 / 1280)
    {F F₀} {r₀ a₅ : ℝ} {B Bp : LBond (E₁).toSeqDom → Mat}
    (h : (E₁).IsSupportBackgroundBase (𝔟).hG X a₀ V₁ a₁.base r Kd.B₆)
    (hchart : IsInnerLandauChart (𝔟).hG a₅ (E₁).toSeqDom (C.toTorus X)
      (a₁.base.toConfig.cast (E₁).size_eq_N0) (V₁.toLayer E₁) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := (E₁).toSeqDom) (𝔟).hG (C.toTorus X)
      (a₁.base.toConfig.cast (E₁).size_eq_N0) (V₁.toLayer E₁) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs' : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G _ r) (hBp : Bp ∈ rowPolydiscC G _ r)
    (hK : a₁.K = 𝓚 B) (hKp : a₁.P = 𝓚 Bp) (hrow : a₁.rows E₁ = B - Bp)
    (hβ : 0 ≤ ν.βd) (hβb : ν.βd ≤ βb) (hβ' : ν.βd ≤ 1) (hδ : Q.δ₂ = Kd.δ₂)
    (hsmall : backgroundHolder C.L Kd (Q.rate / 8) r ≤ 1 / 1280) :
    EqOnBondsIn D₁ c₁ ((expMul (C.spacing 0 : ℂ) Dc p₁).gauge ω) ∧
    EqOnBondsIn D₁ c₁ ((expMul (C.spacing 0 : ℂ) (AdF1 (κ)⁻¹ Dc) W₁).gauge (ω * κ)) ∧
    ∀ x ∈ D₁, ∀ t, 0 ≤ t → (𝓈).Far x t →
      unitNorm Z.base.toConfig (AdF1 (κ)⁻¹ Dc) ((E₁).spacingAt x) x +
        (𝔖).unitHolder ν.βd Z.base.toConfig (AdF1 (κ)⁻¹ Dc) x + gaugeError (ω x) ≤
        Q.frameConst C.L Kd.B₆' * Real.exp (-(Q.rate / 16) * t) := by
  have hRM : 3 * C.L ≤ 27 * C.L ^ (𝔟).eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hW : D₁ ∩ Wp = D₁ ∩ (Wp ∪ 𝒵) := by
    rw [inter_eq_left.2 hWp]
    exact inter_eq_left.2 fun x hx ↦ (mem_union.1 (hWp hx)).resolve_right
      (mem_sdiff.1 (show x ∈ D₁ \ 𝒵 by rwa [hY.sdiff_treatedRegion h₀])).2
  have h₁' := hl₁
  rw [← hW] at h₁'
  obtain ⟨h₃, h₂', h₁⟩ := isStep_chain_supported h₀ hρ hav le_rfl hC hw (by omega) hsep
    hl₃ hl₂ h₁'
  have hpatch := H.plain_patches hY h₀ hWp hp hc hconfig h₂ hs hk hcol ha hη hm hform ht
    hβ (by linarith)
  have hcollar : (E₁).HasCollar D₁ :=
    (hmin.minimiserHyp_labelSeqOn (ℓ := ℓ) horbit
      ((𝔟).isUnion_grid_of_isUnion_pi (hn := ℓ.ord_le) (isUnion_unionSites Y₁))).hasCollar.mono
        inter_subset_left
  have hoff x (hx : x ∈ D₁) : bc (E₁).toDomSeq x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := by
    have hn : (E₁).toDomSeq.sc x ≤ n := sc_le_of_notMem (by
      rw [labelSeqOn, localisedSeq_Ω_of_lt n.lt_succ_self]
      exact notMem_empty _)
    rw [bc_toDomSeq_mem_iff ℓ.ord_le h𝒳.isUnion_treatedBoxRegion hn]
    exact fun h ↦ notMem_treatedRegion_of_componentsIn_eq_empty hY h₀ hx
      (h𝒳.treatedBoxRegion_subset_treatedRegion h)
  obtain ⟨hc', hp'⟩ := hl₁.moves (subset_inter Subset.rfl hWp) hoff
  exact chainFar_plain_frame (Kd := Kd) hY h₀ h₃ h₂' h₁ hb hu hc' hp' hpatch hcollar
    h hchart hi hr hs' hB hBp hK hKp hrow hβ hβb hβ' hRM hδ hsmall

end Label.AreSmallOld

end CoreLean.WilsonLoop

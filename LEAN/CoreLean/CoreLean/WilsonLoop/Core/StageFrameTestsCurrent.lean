module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyBase
public import CoreLean.WilsonLoop.Core.StageFrameFamilyCost
public import CoreLean.WilsonLoop.Core.ChainFarFramesPlain
public import CoreLean.WilsonLoop.Core.BoundaryTransport

/-!
# The form of the next stage on the parent support

## Main statements

* `IsFormBoundAt.movedForm` transfers both form tests to the product logarithm.
* `stageChildBase_form` supplies the parent tests in `stageChildBase_current`.

## Implementation notes

The flow gives one small representative of the product. Its logarithm identifies
the form on the outgoing bonds at both starts of each forward difference.
The smaller spacing suffices for this identification. The conclusion retains
the larger spacing in the first estimate and both spacings in the third.

## References

Core `lem:stage-frame` (a), `lem:collar-flow` (i), `eq:base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField SequenceIndex DomainSeq Blocks Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {U : GField G S.size}
  {A B y : Form1 N S.size} {W V : Config N S.size} {x : Site S.size} {β τ : ℝ}

omit [NeZero N] [NeZero R'] in
private theorem product_log {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn 𝔖.X) (heq : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) B V))
    (hm : EqOnBondsIn 𝔖.X (expMul (S.spacing 0 : ℂ) y W) (expMul (S.spacing 0 : ℂ) A V))
    (ha : S.spacing 0 * ‖A b.1 b.2‖ < Real.log 2) :
    A b.1 b.2 = movedForm (S.spacing 0) y B b.1 b.2 := by
  have h := hm b hb
  rw [expMul, heq b hb, expMul, expMul, ← mul_assoc] at h
  have he := mul_right_cancel h
  rw [mul_smul, mul_smul, mul_smul] at he
  rw [movedForm_apply, psi_eq_Log, Complex.inv_I, ← expU_val, ← expU_val,
    ← Units.val_mul, he, neg_I_smul_LogM_expU, inv_smul_smul₀
      (Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne')]
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]

omit [NeZero N] [NeZero R'] [CompactSpace G.carrier] in
/-- The two form tests of `eq:base` for the logarithm of the product.
Only bonds in the two-step enlargement of the modulus stencil enter. -/
theorem IsFormBoundAt.movedForm (h : 𝔖.IsFormBoundAt β V A x x τ) (hx : x ∈ 𝔖.Y)
    (hu : EqOnBondsIn 𝔖.X V U.toConfig) (hβ : 0 ≤ β) (ht : τ ≤ 1 / 160)
    (heq : EqOnBondsIn 𝔖.X W (expMul (S.spacing 0 : ℂ) B V))
    (hm : EqOnBondsIn 𝔖.X (expMul (S.spacing 0 : ℂ) y W) (expMul (S.spacing 0 : ℂ) A V))
    (hX : ∀ w, dinf w x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 → w ∈ 𝔖.X) :
    𝔖.IsFormBoundAt β U.toConfig (WilsonLoop.movedForm (S.spacing 0) y B) x x τ := by
  obtain ⟨h₁, h₂⟩ := h.localised hx hu (β := 0) le_rfl (by positivity)
  have hs := S.spacing_monotone (Nat.zero_le (𝔖.D'.toDomSeq.sc x))
  have he (z) (hd : d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) (μ : Fin 4) :
      A μ z = WilsonLoop.movedForm (S.spacing 0) y B μ z ∧
      ∀ ν, A μ (z + unit _ ν) = WilsonLoop.movedForm (S.spacing 0) y B μ (z + unit _ ν) := by
    have hn := (ofSeqOn 𝔖.D' univ).unitNorm_le_of_unitHolder_le U.isGField_toConfig
      le_rfl (mem_filter.2 ⟨mem_univ x, subset_univ _⟩) h₁ h₂ hd
    have hz := (dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hd)
    have hb (w) (hw : dinf w x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 1) :
        (μ, w) ∈ bondsIn 𝔖.X := by
      refine mem_bondsIn.2 ⟨hX w (by omega), hX _ ?_⟩
      exact (dinf_triangle _ w x).trans ((add_le_add (dinf_add_unit w μ) hw).trans (by omega))
    have hsmall : 5 * τ < Real.log 2 := by linarith [Real.log_two_gt_d9]
    constructor
    · exact product_log (hb z (by omega)) heq hm (((mul_le_mul_of_nonneg_right hs
        (norm_nonneg _)).trans (mul_norm_le_unitNorm (𝔖.D'.spacingAt_pos x).le μ)).trans_lt
          (hn.trans_lt hsmall))
    intro ν
    have hd' := (dinf_triangle _ z x).trans (add_le_add (dinf_add_unit z ν) hz)
    exact product_log (hb _ (hd'.trans (by omega))) heq hm (((mul_le_mul_of_nonneg_right hs
      (norm_nonneg _)).trans (mul_norm_add_unit_le U.isGField_toConfig hs ν μ)).trans_lt
        (hn.trans_lt hsmall))
  have hg (z) (hd : d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U.toConfig A i z =
        gradU (S.spacing 0 : ℂ) U.toConfig (WilsonLoop.movedForm (S.spacing 0) y B) i z := by
    simp only [gradU, Dfw]
    rw [(he z hd i.2).1, (he z hd i.2).2]
  have hd₀ : d1 x x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x := by simp [d1_self]
  constructor
  · have H := h.1
    rw [unitNorm_congr hu (𝔖.Y_subset_X hx) (𝔖.add_unit_mem_X hx)] at H
    simpa only [unitNorm, hg x hd₀, fun μ ↦ (he x hd₀ μ).1] using H
  intro z hz γ hγ hd
  have H := h.2 z hz γ hγ hd
  rw [gradIncrement_congr hu (𝔖.unitCube_subset x hx) hγ
    (hd.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)))] at H
  simpa only [gradIncrement, hg x hd₀, hg z hd] using H

end LocalisedSetting

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {U : GField G C.size} {ν : FlowNumbers} {m : ℕ}
  {D : StageFrameData G C.toScales E} {V : E → Config N C.size}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}

local notation "R₊" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "Y₊" => Label.stageFrameDomain ℓ P.toOperationParams X (m + 1)
local notation "A" => stageChildBase h𝒳 hX hL 𝔫 m D

/-- On every surviving parent site, the first and third estimates for the
child form have exactly the affine constant of `lem:collar-flow` (i). -/
theorem stageChildBase_form
    (h : D.Ready R₊ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n Y₊ Q Qℝ Cl Cfl cg Cβ V)
    (hβ : 0 ≤ ν.βd) (hs : D.nextForm Cl Cfl ≤ 1 / 160) :
    ∀ p ∈ Q, ∀ x ∈ (R₊).Y, (R₊).IsFormBoundAt ν.βd U.toConfig (A p).form x x
      (D.nextForm Cl Cfl) := by
  intro p hp x hx
  obtain ⟨a, _, he, hb⟩ := h.state.base p hp
  have hform := (hb x hx).isFormBoundAt
  rw [max_self] at hform
  refine hform.movedForm hx
    (eqOnBondsIn_toConfig_extend_restrict (R₊).X U 1) hβ hs
    (h.inputs.base p hp).isBaseRep.eq he ?_
  intro w hw
  have hΩ : (R₊).D'.Ω (n + 1) = ∅ :=
    subset_empty.1 (((R₊).Ω_subset _).trans
      ((h𝒳.stageΩ_subset_chainOldΩ hX (m + 1) _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
  have hsc : (R₊).D'.toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun a ↦ notMem_empty _ (hΩ ▸ a)
  have hn : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) (h𝒳 X hX).isActive.depth_lt
  have hl : 2 ≤ C.L ^ n :=
    le_trans (by omega : 2 ≤ C.L) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hn) _)
  have hd := Nat.pow_le_pow_right C.L_pos hsc
  refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
    (mem_siteNbhd.2 ⟨x, (mem_sdiff.1 hx).1, ?_⟩)
  rw [mul_one]
  exact le_trans (by omega : dinf w x ≤ 2 * C.L ^ n)
    (𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le)

variable {hGc : G.carrier ≤ G.complexified} {B : MinimiserCentre G C.toScales}
  {B₃ t τ : ℝ} {s : ℕ → ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "rad" => 𝔫.cubeTest
local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ P.toOperationParams X
local notation "u" => stageBudget P.depth s τ (m + 1)
local notation "limits" => exists_stageFrameBase_current h𝒳 hX hL 𝔫 hGc
local notation "small" => Exists.choose limits
local notation "K" => Exists.choose (Exists.choose_spec limits)
local notation "cost" => Real.exp (ν.rate * (4 * C.L)) *
  stageFlowSize Cl (StageFrameData.a D + StageFrameData.b D)
local notation "prior" => max (StageFrameData.nextForm D Cl Cfl)
  (StageFrameData.nextCurrent D Cl Cfl)
local notation "jBound" => min prior (K * (1 + B₃ + MinimiserCentre.bound B) * (t + u))

/-- The child base and the current in the child units, using the charge
of `stageFrameFamily_pay` at the parent. The form fits into the same
`stageBudget` as in `eventually_stageFamilyCharge`. -/
theorem stageChildBase_current_of_charge (hm : m < P.depth)
    (h : D.Ready R₊ (rad).hr (rad).hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ V)
    (hν : ν.IsFrameNumbers B₃ small) (hβ : 0 ≤ ν.βd)
    (hM : (R₊).D'.MinimiserUniquenessHyp (rad).hr (R₊).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hM' : (Rₘ m).D'.MinimiserUniquenessHyp (rad).hr (Rₘ m).Y (rad).hG ν.a₀v ν.a₁v B₃)
    (hc₀ : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (hU : IsReferenceField (Rₘ m) (rad).hG t (restrict (Rₘ m).X U))
    (ht : 0 ≤ t) (ht' : t ≤ small) (hBt : B₃ * (2 * ((C.L : ℝ) ^ 2 * t)) ≤ small)
    (hta : 2 * ((C.L : ℝ) ^ 2 * t) ≤ ν.a₁v)
    (hax : ∀ x ∈ (Rₘ m).X, ∀ i < (Rₘ m).D.toDomSeq.sc x,
      (TransportRule.mean C.toScales (rad).hr (rad).hG).chainStep (rad).hr
        ((restrict (Rₘ m).X U).extend 1) i x = 1)
    (hZ : (R₊).D'.IsRegularCentre (rad).hr (rad).hG (R₊).Y ν.a₀v ν.a₁v D.maps.centre)
    (hB : (Rₘ m).IsReferenceCentre (rad).hr (rad).hG ν (restrict (Rₘ m).X U) B)
    (hρ : B.bound * B.radius ≤ small)
    (hγ : 2 * (|cg| * stageFlowSize Cl (D.a + D.b)) + D.γ ≤ 1 / 32)
    (hε : 0 ≤ D.nextRegularity Cl Cfl) (hεa : D.nextRegularity Cl Cfl ≤ ν.a₁v)
    (hBε : B₃ * D.nextRegularity Cl Cfl ≤ small)
    (hBa : 2 * ((C.L : ℝ) ^ 2 * (B₃ * D.nextRegularity Cl Cfl)) ≤ ν.a₁v)
    (htau : D.τ = stageBudget P.depth s τ (m + 2))
    (hu' : u ≤ min small (1 / 192)) (hKu : K * u ≤ ν.radius)
    (hpay : Cfl * stageFlowSize Cl (D.a + D.b) ≤ s (m + 1))
    (hpay' : 192 * cost ≤ s (m + 1))
    (hsmall : ∀ p ∈ Q, ∀ b ∈ bondsIn (Rₘ m).X,
      C.spacing 0 * ‖D.field p b.1 b.2‖ < 1 / 4 ∧
      C.spacing 0 * ‖(D.base p).form b.1 b.2‖ < 1 / 4) :
    (∀ p ∈ Q, (Rₘ m).IsFlowBase (rad).hG ν (restrict (Rₘ m).X U) B
        (max u jBound) (A p) ∧
      ∀ x ∈ (Rₘ m).Y, ‖((A p).gauge x : Mat) - 1‖ ≤ K * u ∧
        (Rₘ m).D'.spacingAt x ^ 3 * ‖fun μ ↦ current (C.spacing 0 : ℂ) (rad).hG
          (D.config p) μ x‖ ≤ jBound) ∧
    (∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ ((A p).gauge x : Mat)) Q) ∧
    ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, (A p).gauge x ∈ G.carrier := by
  have hτ := h.base_nonneg
  have hc : 0 ≤ cost := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (by have := h.link_nonneg; positivity) h.size_nonneg)
  have hcs := (le_mul_of_one_le_left hc (show (1 : ℝ) ≤ 192 by norm_num)).trans hpay'
  have hs := hc.trans hcs
  have hu : u = (1 + s (m + 1)) * D.τ + s (m + 1) := by
    rw [stageBudget_step hm s τ, htau]
  have hs' : s (m + 1) ≤ u := by
    rw [hu]
    exact le_add_of_nonneg_left (by positivity)
  have htau' : D.τ ≤ u := by
    rw [hu]
    exact (le_mul_of_one_le_left hτ (le_add_of_nonneg_right hs)).trans
      (le_add_of_nonneg_right hs)
  obtain ⟨hd, hb⟩ := le_min_iff.1 hu'
  have hin : D.nextForm Cl Cfl ≤ u := by
    rw [hu]
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hpay _) hτ) hpay
  have hout : (1 + 192 * cost) * D.τ + cost ≤ u := by
    rw [hu]
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hpay' _) hτ)
      hcs
  exact stageChildBase_current (hGc := hGc) hm h hν hM hM' hc₀ hU ht ht' hBt hta hax hZ hB hρ
    hγ hε hεa hBε hBa (hτ.trans htau') hd hKu (htau'.trans (hb.trans (by norm_num)))
    (hcs.trans (hs'.trans (hb.trans (by norm_num)))) hin hout hsmall
    (stageChildBase_form h hβ (hin.trans (hb.trans (by norm_num))))

end Label.AreSmallOld
end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Core.StageFrameReadyRows
public import CoreLean.WilsonLoop.Core.ThirdLinkData
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary

/-!
# Following the gauge of the frame at an observation site

## Main statements

`StageRowEstimates.stageBlockEstimates` controls the sources on every
determining block and identifies successive factors of the gauge.

## Implementation notes

Keep the site fixed as the blocks grow. The centre of the smaller block is
in the larger block. Recentring the flow gauge therefore gives exactly the
right multiplier for the next transformation. The loss in moving a source
estimate inside a block is at most `exp (4 δ)`.

## References

Core `lem:stage-frame` (ii), `eq:link-bounds`, `eq:flow`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks LocalisedSetting SupportField

variable {N : ℕ} {G : GaugeGroup N} {E : Type}

namespace StageFrameData

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {𝔖 𝔗 : LocalisedSetting he R he' R'}

/-- The parent transformation at the child centre, before applying the flow
of the child in Core `lem:stage-frame` (a),(d). -/
theorem gauge_at_child_centre (T : StageFrameData G S E) (hn : 𝔗.IsNested 𝔖)
    (p : E) (x : Site S.size) :
    T.gauge 𝔖 p (bc 𝔗.D'.toDomSeq x) = T.gauge 𝔖 p x *
      𝔗.D'.centreGauge (T.maps.eval T.τ (T.a + T.b) (T.argument p)).gauge⁻¹ x := by
  have hbc : bc 𝔖.D'.toDomSeq (bc 𝔗.D'.toDomSeq x) = bc 𝔖.D'.toDomSeq x := by
    rw [𝔗.D'.bc_toDomSeq_eq_centre_cubeOf]
    exact 𝔖.D'.bc_centre_cubeOf (hn.sc_le x)
  simp only [gauge, linkGauge, hbc, DomainSeq.centreGauge, Pi.inv_apply, inv_inv, LinkMaps.eval]
  group

end StageFrameData

namespace LocalisedSetting

variable {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
  {𝔖 : LocalisedSetting he R he' R'} {x w : Site S.size} {δ : ℝ}

/-- A bound on the two source norms at a site gives one on its whole block
in the third estimate of `eq:flow`. -/
theorem stageSource_le_on_block (hδ : 0 ≤ δ)
    (hw : bc 𝔖.D'.toDomSeq w = bc 𝔖.D'.toDomSeq x) (U : Config N S.size)
    (A : Form1 N S.size) (F : LayerValues (Matrix (Fin N) (Fin N) ℂ) S) :
    𝔖.weightedUnitNorm δ U A w + 𝔖.dataNorm δ F w ≤
      Real.exp (4 * δ) * (𝔖.weightedUnitNorm δ U A x + 𝔖.dataNorm δ F x) := by
  have hd : 𝔖.D'.siteDist x w ≤ 4 := by
    have h := 𝔖.D'.siteDist_bc_le w
    rw [hw, DomainSeq.siteDist_comm] at h
    exact (𝔖.D'.siteDist_triangle x (bc 𝔖.D'.toDomSeq x) w).trans
      ((add_le_add (𝔖.D'.siteDist_bc_le x) h).trans (by norm_num))
  rw [← div_le_iff₀' (Real.exp_pos _), div_eq_inv_mul, ← Real.exp_neg]
  have he : -(4 * δ) ≤ -δ * 𝔖.D'.siteDist x w := by
    linarith [mul_le_mul_of_nonneg_left hd hδ]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 he)
    (add_nonneg weightedUnitNorm_nonneg dataNorm_nonneg)).trans ?_
  rw [mul_add, ← unitNormOn_plusSites, ← unitNormOn_plusSites]
  exact add_le_add (exp_mul_unitNormOn_le hδ x w) (𝔖.exp_mul_dataNorm_le hδ F x w)

end LocalisedSetting

namespace Label.AreSmallOld

variable [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {hX : X ∈ 𝒳} {ν : FlowNumbers}
  {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : GField G C.size} {Q Qℝ : Set E}
  {c : ℕ → E → Config N C.size} {D : ℕ → StageFrameData G C.toScales E}
  {p : E} {x : Site C.size} {B η ϑ δn δmax d₀ : ℝ} {δ' d : ℕ → ℝ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "σ" => C.M * C.R (ord + 1) * C.L ^ (ord + 1)
local notation "old" => chainOldSeq h𝒳 hL
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "top" => δn + DomainSeq.spacingAt (old) x /
  Scales.spacing (CubeSystem.toScales C) n *
  Real.exp (-(1 / 2) * ν.rate * d₀) * ϑ

omit [NeZero N] [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- Uniform bound for the ordinary rows and the box bound with the spacing
of the old sequence at the observation site, Core `lem:stage-frame` (ii). -/
theorem StageRowEstimates.dataNorm_le
    (h : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B η ϑ δn d₀ δ' d)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hδ : 0 ≤ ν.rate) (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hB : 0 ≤ B) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn) (hmax : 0 ≤ δmax)
    (hs : ∀ m < P.depth, δ' (ord + m) ≤ δmax) (m : ℕ) (hm : m ≤ P.depth) :
    (Rₘ m).dataNorm ν.rate ((D m).exponent p) x ≤
      B * stageScaleLoss C.L ν.rate * (if m < P.depth then δmax else top) := by
  split_ifs with hlt
  · have hK : 1 ≤ stageScaleLoss C.L ν.rate :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.2 C.L_pos))
        (Real.one_le_exp hδ)
    refine (dataNorm_le_iff (by positivity)).2 fun i hi l hl hy ↦ ?_
    by_cases he : (D m).exponent p i l.1 l.2 = 0
    · rw [he, norm_zero, mul_zero]
      positivity
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (DomainSeq.siteDist_nonneg _ _ _)))).trans ?_
    exact (h.ordinary m hlt i hi l hl hy he).2.2.trans
      ((mul_le_mul_of_nonneg_left (hs m hlt) hB).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hK) hmax))
  obtain rfl : m = P.depth := by omega
  have h' := dataNorm_box_le (𝔖 := Rₘ P.depth) hδ (by simpa using hlog)
    𝔫.two_mul_L_le_mul_pow_eMc hB hn ht h.box
  rw [stageFrameSetting_D, spacingAt_stageSeq_depth h𝒳 hL hX hx] at h'
  exact h'

local notation "loss" => Real.exp (4 * ν.rate)
local notation "coef" => B * stageScaleLoss C.L ν.rate

/-- Gauge estimates of `lem:stage-frame` (ii). The only gauge identifications
needed are the inherited transformation at each new centre and the terminal
comparison with the second link. The source test covers all sites of each block. -/
theorem StageRowEstimates.stageBlockEstimates
    (h : h𝒳.StageRowEstimates hL 𝔫 hX ν Cl Cfl U D p x B η ϑ δn d₀ δ' d)
    (hp : p ∈ Q) (hm : P.depth + 2 ≤ C.R n)
    (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hr : ∀ m ≤ P.depth, (D m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m))
    (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hB : 0 ≤ B) (ht : 0 ≤ ϑ) (hn : 0 ≤ δn) (hmax : 0 ≤ δmax)
    (hs : ∀ m < P.depth, δ' (ord + m) ≤ δmax) (hg : 0 ≤ cg) (hf : 1 ≤ 2 * Cfl)
    (hη : 0 ≤ η)
    (hsmall : cg * (loss * (2 * (η + coef * (δmax + top)))) ≤ 1 / 2)
    (hnext : ∀ m < P.depth, (D m).transform p (bc (Rₘ m).D'.toDomSeq x) =
      (D (m + 1)).gauge (Rₘ (m + 1)) p (bc (Rₘ m).D'.toDomSeq x))
    (hbase : ∀ m < P.depth, ((D m).base p).gauge x = (Rₘ m).D'.centreGauge
      ((D (m + 1)).maps.eval (D (m + 1)).τ ((D (m + 1)).a + (D (m + 1)).b)
        ((D (m + 1)).argument p)).gauge⁻¹ x)
    {v : GLN} (hlast : (D P.depth).transform p (bc (Rₘ P.depth).D'.toDomSeq x) =
      v * ((D P.depth).base p).gauge x) :
    h𝒳.StageBlockEstimates hL 𝔫 hX ν cg U D p (4 * cg * loss * η) δmax
      (4 * cg * loss * coef) ((D 0).gauge (Rₘ 0) p x) v top := by
  let κ : ℕ → GLN := fun m ↦ if m ≤ P.depth then (D m).gauge (Rₘ m) p x else v
  refine ⟨fun _ ↦ x, κ, ite_eq_left (Nat.zero_le _), ite_eq_right (by omega), fun m hm' ↦ ?_⟩
  have hx' : x ∈ (Rₘ m).Y := mem_stageFrameSupport_of_far (hL := hL) hm hx hfar m
  have hδ := (hr m hm').rate
  have hcl := (hr m hm').link_nonneg
  obtain ⟨_, _, _, hM, hτ, hs', -⟩ := (hr m hm').link
  have H := (hM.eval hτ hs' (((hr m hm').inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)).1
  refine ⟨hx', ite_eq_left hm', ?_, ?_⟩
  · have hυ := H.factor_eq_one x hx' (fun i hi l hl ↦ centre_ne_of_mem_boundaryBonds
      (stageFrameSetting_Ω_succ m) (stageObservation_outer hm hx m).2 hl)
    change (D m).transform p _ * (D m).maps.factor ((D m).argument p) _ = _
    rw [show (D m).maps.factor ((D m).argument p) (bc (Rₘ m).D'.toDomSeq x) = 1 from hυ, mul_one]
    rcases hm'.lt_or_eq with hm'' | rfl
    · have hnest := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm'
        (fun he ↦ (hm''.ne he).elim)
      rw [stageFrameParent_of_lt _ _ _ _ _ hm''] at hnest
      rw [hnext m hm'', hbase m hm'', StageFrameData.gauge_at_child_centre _ hnest]
      exact congrArg (· * _) (ite_eq_left hm'').symm
    simpa [κ] using hlast
  have hcoef : 0 ≤ coef := by unfold stageScaleLoss; positivity
  have htop : 0 ≤ top := by
    have := (old).spacingAt_pos x
    have := C.spacing_pos n
    positivity
  let t := if m < P.depth then δmax else top
  have ht₀ : 0 ≤ t := by unfold t; split <;> assumption
  have ht' : t ≤ δmax + top := by unfold t; split <;> linarith
  refine ⟨loss * (2 * (η + coef * t)), by positivity, le_trans ?_ hsmall, ?_, ?_⟩
  · gcongr
  · unfold t
    exact le_of_eq (by ring)
  intro w _ hw
  refine (stageSource_le_on_block hδ hw _ _ _).trans (mul_le_mul_of_nonneg_left ?_
    (Real.exp_pos _).le)
  obtain ⟨u, v', hu, hv, huv, h₁, h₂⟩ := h.strips m hm'
  have huv' := (le_mul_of_one_le_left (by positivity) hf).trans huv
  have h₃ := (weightedUnitNorm_le_iff hu).2 h₁
  have h₄ := (unitNormOn_le_iff hv).2 h₂
  have h₅ := h.dataNorm_le hx hδ hlog hB ht hn hmax hs m hm'
  have h₆ := H.weightedUnitNorm_le x hx'
  have h₇ := H.dataNorm_le x hx'
  simp only [stageLinkArgument, ← unitNormOn_plusSites, unitNormOn_zero, zero_add] at h₆ h₇
  rw [← unitNormOn_plusSites] at h₃ ⊢
  refine (add_le_add h₆ h₇).trans ?_
  unfold t
  linarith only [h₃, mul_le_mul_of_nonneg_left h₄ hcl, huv', h₅]

variable {W₂ : E → Config N C.size}
  {Y : Finset (C.pi n ℓ.ord_le).Idx → ℕ → Form1 N C.size}
  {V : ComplexData N C.toScales} {C₃₁ rh H K δ₂ a b : ℝ}

local notation "q₀" => C₃₁ * (rh + P.δ' n)
local notation "err" => stageStripError C P n δ₂ (FlowNumbers.rate ν) a b q₀
local notation "ω" => stageFrameOmega C P n K δ₂ (FlowNumbers.rate ν) a b q₀
local notation "η₀" => 2 * Cfl * (1 + Cl) * H * err
local notation "box" => P.δ' n + DomainSeq.spacingAt (old) x /
  Scales.spacing (CubeSystem.toScales C) n * Real.exp (-(1 / 2) * ν.rate * d₀) * ϑ

/-- The two estimates of Core `lem:stage-frame` (ii) at an observation site,
with the printed remainder. The field estimate retains the terms below
the observation layer and uses the distance loss of `stageSourceWeight`. -/
theorem IsStageFrameRun.observation
    (h : h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ c W₂ D)
    (hp : p ∈ Q) (hY : ∀ m ≤ P.depth, Y X m = (D m).field p)
    (hm : P.depth + 2 ≤ C.R n) (hx : x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n))
    (hfar : ∀ z ∈ hole, σ ≤ 2 * dinf x z)
    (hbox : ∀ z ∈ ℓ.treatedBox P.toOperationParams X, d₀ * (C.L : ℝ) ^ n ≤ dinf x z)
    (hr : ∀ m ≤ P.depth, (D m).Ready (Rₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ m)
      Q Qℝ Cl Cfl cg Cβ (c m))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q₀) (hH : 1 ≤ H) (hB : 2 ≤ B) (ht : 0 ≤ ϑ)
    (hi : ∀ m < P.depth, ∀ y ∈ (Rₘ m).plusSites,
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).inner p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a))
    (ho : ∀ m ≤ P.depth, ∀ y ∈ (Rₘ m).boundarySites n (Yₘ m),
      unitNorm ((restrict (Rₘ m).X U).extend 1).toConfig ((D m).outer p)
        ((Rₘ m).D.spacingAt y) y ≤ H * (Real.exp (-(δ₂ * (C.M * C.R (ord + 1) : ℝ)) / 4) * a + b))
    (hh : h𝒳.ThirdStageHole hX hL 𝔫 U V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).transform p) C₃₁ rh)
    (hs : ∀ m < P.depth, (D m).b ≤ B * P.δ' (ord + m))
    (hsupp : ∀ m < P.depth, ∀ i hi, ∀ l ∈ (Rₘ m).D'.layerBonds i hi,
      l ∈ C.bondsWithin i hi (Rₘ m).Y → (D m).exponent p i l.1 l.2 ≠ 0 →
      ∃ hi' : i < n, i = ord + m ∧ l ∈ ℓ.stageFineBonds P.toOperationParams X i hi')
    (hlast : h𝒳.IsLastStageRows hX hL 𝔫 ϑ V ((D P.depth).base p) ((D P.depth).inner p)
      ((D P.depth).outer p) ((D P.depth).transform p) ((D P.depth).exponent p))
    (hlog : 8 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc))
    (hmax : 0 ≤ δmax) (hs' : ∀ m < P.depth, P.δ' (ord + m) ≤ δmax)
    (hg : 0 ≤ cg) (hf : 1 ≤ 2 * Cfl)
    (hsmall : cg * (loss * (2 * (η₀ + coef * (δmax + box)))) ≤ 1 / 2)
    (hnext : ∀ m < P.depth, (D m).transform p (bc (Rₘ m).D'.toDomSeq x) =
      (D (m + 1)).gauge (Rₘ (m + 1)) p (bc (Rₘ m).D'.toDomSeq x))
    (hbase : ∀ m < P.depth, ((D m).base p).gauge x = (Rₘ m).D'.centreGauge
      ((D (m + 1)).maps.eval (D (m + 1)).τ ((D (m + 1)).a + (D (m + 1)).b)
        ((D (m + 1)).argument p)).gauge⁻¹ x)
    {v : GLN} (hv : (D P.depth).transform p (bc (Rₘ P.depth).D'.toDomSeq x) =
      v * ((D P.depth).base p).gauge x)
    (hw : 4 * Cfl * (1 + Cl) * H ≤ K)
    (hw' : 4 * Cfl * (1 + Cl) * H * (4 * cg * loss) ≤ K)
    (hK : 2 * (2 * Cfl) * coef ≤ K) (hK' : 2 * (4 * cg * loss * coef) ≤ K)
    (hc : stageFieldSum C ord n K ν.rate ϑ (P.δ' n) P.δ' (ℓ.toDomainSeq.toDomSeq.sc x)
      ((old).spacingAt x) d₀ (h𝒳.stageFineDistance hX hL 𝔫 x) ω ≤ 1 / 10000)
    (hc' : K * (box + P.depth * δmax) + ω ≤ 2) :
    unitNorm U.toConfig (stageFrameProduct (ℓ := ℓ) P Y X) (ℓ.toDomainSeq.spacingAt x) x ≤
      stageFieldSum C ord n K ν.rate ϑ (P.δ' n) P.δ' (ℓ.toDomainSeq.toDomSeq.sc x)
        ((old).spacingAt x) d₀ (h𝒳.stageFineDistance hX hL 𝔫 x) ω ∧
    ‖((v⁻¹ * (D 0).gauge (Rₘ 0) p x : GLN) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      K * (box + P.depth * δmax) + ω := by
  have hl := (hr _ le_rfl).link_nonneg
  have hf' := (hr _ le_rfl).flow_nonneg
  have hδ := (hr _ le_rfl).rate
  have hn := (P.δ'_pos n).le
  have hB' : 0 ≤ B := by linarith
  have hη : 0 ≤ η₀ := by unfold stageStripError; positivity
  have hrow := stageRowEstimates hp hm hx hfar hbox hr ha hb hq hH hB ht hi ho hh hs hsupp hlast
  have hblock := hrow.stageBlockEstimates hp hm hx hfar hr hlog hB' ht hn hmax hs' hg hf hη
    hsmall hnext hbase hv
  refine ⟨h.product_le (w := fun _ ↦ ω) hp hY hm hl hf' hx hfar hrow hδ hlog hB' hη ht hn
    (fun j _ ↦ (P.δ'_pos j).le) hK (stageStripError_le_stageFrameOmega ha hb hq hw) hc,
    (h.isStageGaugeSource hp hg hblock).norm_error_le ?_ hmax hK' ?_ hc'⟩
  · have := (old).spacingAt_pos x
    have := C.spacing_pos n
    positivity
  have hE : 0 ≤ err := by unfold stageStripError; positivity
  unfold stageFrameOmega
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw' (by positivity)) hE)
  ring

end Label.AreSmallOld

end CoreLean.WilsonLoop
